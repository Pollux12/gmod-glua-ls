//! Which of a file's top-level statements an edit leaves with the rules they
//! had.

use glua_parser::{
    BinaryOperator, LuaAssignStat, LuaAst, LuaAstNode, LuaAstToken, LuaBinaryExpr, LuaCallExpr,
    LuaClosureExpr, LuaComment, LuaCommentOwner, LuaDocTag, LuaExpr, LuaFuncStat, LuaIndexKey,
    LuaNameExpr, LuaNameToken, LuaStat, LuaSyntaxKind, LuaSyntaxNode, LuaSyntaxTree, LuaTokenKind,
    LuaVarExpr,
};
use rowan::{TextRange, TextSize};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::PositionMap;

/// What of a file about to be rebuilt rests on the code it rested on before.
#[derive(Debug)]
pub enum Standing {
    /// All of it: no edit changes its text.
    Text,
    /// All of it: the edit only moves code.
    Code {
        map: PositionMap,
        old_chunk: TextRange,
        new_chunk: TextRange,
    },
    /// These statements, in order.
    Statements(Vec<StandingStatement>),
}

/// A top-level statement of an edited file whose evaluation rests on the code
/// it rested on before the edit: where it was and where it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StandingStatement {
    pub old: TextRange,
    pub new: TextRange,
    /// Whether it defines no local function that code the edit reaches calls:
    /// the calls that type its parameters are the ones that did before.
    pub uncalled: bool,
    /// Whether it is [`Self::uncalled`] and holds no name that code the edit
    /// reaches binds to a function or another name, or writes a field of, in
    /// whatever scope: what looks a name up across the whole file finds for it
    /// what it found before.
    pub isolated: bool,
}

/// The statements of `new` that `old` held too, where `map` moved them, and
/// that no changed statement reaches. A changed statement reaches those that
/// name what it defines or assigns, or a top-level local it writes to or passes
/// on, and every statement after it unless it only defines or assigns; so does
/// each statement it reaches in turn. One that differs only in the bodies of
/// closures reaches what those bodies do. Whatever else a statement's
/// evaluation reads of its file is a fact it reads. An edit that changes an
/// annotation other than a function's `@param` and `@return` leaves none.
pub(super) fn standing_statements(
    old: &LuaSyntaxTree,
    new: &LuaSyntaxTree,
    map: &PositionMap,
) -> Vec<StandingStatement> {
    let (old, new) = (Code::of(old), Code::of(new));
    if old.jumps || new.jumps || old.annotations != new.annotations {
        return Vec::new();
    }
    let moved = old
        .statements
        .iter()
        .enumerate()
        .filter_map(|(at, statement)| Some((map.map_range(statement.range)?, at)))
        .collect::<FxHashMap<_, _>>();
    let old_of = new
        .statements
        .iter()
        .map(|statement| {
            moved
                .get(&statement.range)
                .copied()
                .filter(|at| old.statements[*at].reads_like(statement))
        })
        .collect::<Vec<_>>();
    if !old_of
        .iter()
        .flatten()
        .is_sorted_by(|left, right| left < right)
    {
        return Vec::new();
    }
    let locals = old.locals.union(&new.locals).copied().collect();
    let mut reach = Reach::new(&new, &old_of, &locals);
    let mut loose = FxHashSet::default();
    let mut called = FxHashSet::default();
    let mut next_old = 0;
    let mut next_new = 0;
    for kept in old_of
        .iter()
        .enumerate()
        .filter_map(|(at, old)| Some((at, (*old)?)))
        .chain([(new.statements.len(), old.statements.len())])
    {
        let gone = &old.statements[next_old..kept.1];
        let added = &new.statements[next_new..kept.0];
        let same_flow = gone.len() == added.len()
            && gone.iter().zip(added).all(|(old, new)| old.flows_like(new));
        if same_flow {
            for (old, new) in gone.iter().zip(added) {
                reach.names.extend(old.effects_of_change(new, &locals));
                let (gone, added) = old
                    .changed_bodies(new)
                    .unwrap_or_else(|| (vec![old.range], vec![new.range]));
                loose.extend(old.loose_names_within(&gone));
                loose.extend(new.loose_names_within(&added));
                called.extend(old.locals_called_within(&gone, &locals));
                called.extend(new.locals_called_within(&added, &locals));
            }
        } else {
            for changed in gone.iter().chain(added) {
                reach.names.extend(changed.effects(&locals));
                loose.extend(changed.loose_names_within(&[changed.range]));
                called.extend(changed.locals_called_within(&[changed.range], &locals));
                if changed.redirects_flow() {
                    reach.fall_from(kept.0);
                }
            }
        }
        (next_old, next_new) = (kept.1 + 1, kept.0 + 1);
    }
    reach.spread();
    for (at, statement) in new.statements.iter().enumerate() {
        if old_of[at].is_some() && !reach.stands[at] {
            loose.extend(statement.loose_names_within(&[statement.range]));
            called.extend(statement.locals_called_within(&[statement.range], &locals));
        }
    }
    let names = StandingNames::of(&new, &reach.stands, &locals);
    let uncalled = names.isolated(FxHashSet::default(), called.clone());
    let isolated = names.isolated(loose, called);
    new.statements
        .iter()
        .zip(&old_of)
        .enumerate()
        .filter(|(at, _)| reach.stands[*at])
        .filter_map(|(at, (statement, old_at))| {
            Some(StandingStatement {
                old: old.statements[(*old_at)?].range,
                new: statement.range,
                uncalled: uncalled[at],
                isolated: isolated[at],
            })
        })
        .collect()
}

/// The names of the statements of a file that stand.
struct StandingNames<'a, 'c> {
    code: &'c Code<'a>,
    stands: &'c [bool],
    locals: &'c FxHashSet<&'a str>,
    /// The statements that hold each name.
    holders: FxHashMap<&'a str, Vec<usize>>,
    /// The statements each name is loose in.
    binders: FxHashMap<&'a str, Vec<usize>>,
}

impl<'a, 'c> StandingNames<'a, 'c> {
    fn of(code: &'c Code<'a>, stands: &'c [bool], locals: &'c FxHashSet<&'a str>) -> Self {
        let mut holders = FxHashMap::<&str, Vec<usize>>::default();
        let mut binders = FxHashMap::<&str, Vec<usize>>::default();
        for (at, statement) in code.statements.iter().enumerate() {
            if stands[at] {
                for (name, _) in statement.names() {
                    holders.entry(name).or_default().push(at);
                }
                for name in statement.loose_names_within(&[statement.range]) {
                    binders.entry(name).or_default().push(at);
                }
            }
        }
        Self {
            code,
            stands,
            locals,
            holders,
            binders,
        }
    }

    /// Which of the statements hold none of the `loose` names and bind none of
    /// the `called` locals, nor one that a standing statement which does makes
    /// loose or calls in turn.
    fn isolated(&self, loose: FxHashSet<&'a str>, called: FxHashSet<&'a str>) -> Vec<bool> {
        let mut isolated = self.stands.to_vec();
        let mut loosened = vec![false; self.stands.len()];
        let mut loose = loose.into_iter().collect::<Vec<_>>();
        let mut called = called.into_iter().collect::<Vec<_>>();
        loop {
            let (reached, is_loose) = if let Some(name) = loose.pop() {
                (self.holders.get(name), true)
            } else if let Some(name) = called.pop() {
                (self.binders.get(name), false)
            } else {
                return isolated;
            };
            for &at in reached.into_iter().flatten() {
                let statement = &self.code.statements[at];
                if std::mem::take(&mut isolated[at]) {
                    called.extend(statement.locals_called_within(&[statement.range], self.locals));
                }
                if is_loose && !std::mem::replace(&mut loosened[at], true) {
                    loose.extend(statement.loose_names_within(&[statement.range]));
                }
            }
        }
    }
}

/// The top-level statements of a file.
struct Code<'a> {
    statements: Vec<Statement<'a>>,
    /// The names of the locals they declare.
    locals: FxHashSet<&'a str>,
    /// The text of each comment with an annotation other than a function's
    /// `@param` and `@return`.
    annotations: Vec<&'a str>,
    /// Whether one is a label or jumps to one.
    jumps: bool,
}

struct Statement<'a> {
    text: &'a str,
    stat: LuaStat,
    range: TextRange,
    /// The text of the annotated comments attached to it, above it and on its
    /// line.
    comments: Vec<(bool, &'a str)>,
    /// The bodies of its outermost closures, in order. One without a block is
    /// empty, at the closure's end.
    bodies: Vec<TextRange>,
}

impl<'a> Code<'a> {
    fn of(tree: &'a LuaSyntaxTree) -> Self {
        let text = tree.text().as_str();
        let chunk = tree.get_chunk_node();
        let annotations = chunk
            .descendants::<LuaComment>()
            .filter(|comment| {
                comment
                    .get_doc_tags()
                    .any(|tag| !matches!(tag, LuaDocTag::Param(_) | LuaDocTag::Return(_)))
            })
            .map(|comment| &text[comment.get_range()])
            .collect();
        let statements = chunk
            .get_block()
            .into_iter()
            .flat_map(|block| block.get_stats())
            .map(|stat| Statement::of(text, stat))
            .collect::<Vec<_>>();
        let locals = statements
            .iter()
            .flat_map(|statement| statement.declared_locals())
            .collect();
        let jumps = statements.iter().any(|statement| {
            statement.stat.descendants::<LuaStat>().any(|stat| {
                matches!(stat, LuaStat::GotoStat(_) | LuaStat::LabelStat(_))
                    && statement.is_outside_closures(stat.get_position())
            })
        });
        Self {
            statements,
            locals,
            annotations,
            jumps,
        }
    }
}

impl<'a> Statement<'a> {
    fn of(text: &'a str, stat: LuaStat) -> Self {
        let range = stat.get_range();
        let comments = stat
            .get_comments()
            .iter()
            .filter(|comment| is_annotated(comment))
            .map(|comment| {
                let range = comment.get_range();
                (range.start() < stat.get_position(), &text[range])
            })
            .collect();
        let mut bodies = Vec::<TextRange>::new();
        for closure in stat.descendants::<LuaClosureExpr>() {
            let body = closure.get_block().map_or_else(
                || TextRange::empty(closure.get_range().end()),
                |block| block.get_range(),
            );
            if !bodies.last().is_some_and(|last| last.contains_range(body)) {
                bodies.push(body);
            }
        }
        Self {
            text,
            stat,
            range,
            comments,
            bodies,
        }
    }

    fn reads_like(&self, other: &Self) -> bool {
        self.stat.syntax().kind() == other.stat.syntax().kind()
            && self.text[self.range] == other.text[other.range]
            && self.comments == other.comments
    }

    fn is_outside_closures(&self, position: TextSize) -> bool {
        !any_contains(&self.bodies, position)
    }

    /// Whether the two differ at most in the bodies of closures neither calls
    /// where it writes them.
    fn flows_like(&self, other: &Self) -> bool {
        let calls_own_closure = |statement: &Self| {
            statement.outer_calls().any(|call| {
                call.get_prefix_expr()
                    .is_some_and(|callee| callee.descendants::<LuaClosureExpr>().next().is_some())
            })
        };
        self.stat.syntax().kind() == other.stat.syntax().kind()
            && self
                .words()
                .filter(|(_, position)| self.is_outside_closures(*position))
                .map(|(word, _)| word)
                .eq(other
                    .words()
                    .filter(|(_, position)| other.is_outside_closures(*position))
                    .map(|(word, _)| word))
            && !calls_own_closure(self)
            && !calls_own_closure(other)
    }

    /// Its tokens but for trivia, with where each starts.
    fn words(&self) -> impl Iterator<Item = (&'a str, TextSize)> + '_ {
        let text = self.text;
        self.stat
            .syntax()
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .filter(|token| {
                !matches!(
                    token.kind().into(),
                    LuaTokenKind::TkWhitespace
                        | LuaTokenKind::TkEndOfLine
                        | LuaTokenKind::TkShortComment
                        | LuaTokenKind::TkLongComment
                )
            })
            .map(move |token| (&text[token.text_range()], token.text_range().start()))
    }

    /// The names it holds, those in strings included: a string can key what a
    /// name does.
    fn names(&self) -> impl Iterator<Item = (&'a str, TextSize)> + '_ {
        self.words()
            .map(|(word, position)| (unquoted(word), position))
            .filter(|(word, _)| is_name(word))
    }

    fn outer_calls(&self) -> impl Iterator<Item = LuaCallExpr> + '_ {
        self.stat
            .descendants::<LuaCallExpr>()
            .filter(|call| self.is_outside_closures(call.get_position()))
    }

    /// Whether what follows it can hold because of it: it returns, branches or
    /// calls. One that only defines or assigns lets everything through but
    /// what it defines or assigns.
    fn redirects_flow(&self) -> bool {
        match &self.stat {
            LuaStat::FuncStat(_) | LuaStat::LocalFuncStat(_) | LuaStat::EmptyStat(_) => false,
            LuaStat::LocalStat(_) | LuaStat::AssignStat(_) => self.outer_calls().next().is_some(),
            _ => true,
        }
    }

    /// The names of the top-level locals it declares.
    fn declared_locals(&self) -> Vec<&'a str> {
        let names = match &self.stat {
            LuaStat::LocalStat(stat) => stat.get_local_name_list().collect(),
            LuaStat::LocalFuncStat(stat) => stat.get_local_name().into_iter().collect(),
            _ => Vec::new(),
        };
        names
            .iter()
            .filter_map(|name| name.get_name_token())
            .map(|name| &self.text[name.get_range()])
            .collect()
    }

    /// The names through which it can change what another statement holds: what
    /// it declares or defines, the variables it assigns that it does not
    /// declare, and those of `locals` it writes to or passes on.
    fn effects(&self, locals: &FxHashSet<&str>) -> Vec<&'a str> {
        let mut names = self.declared_locals();
        names.extend(self.effects_within(&[self.range], locals));
        names
    }

    /// The [`Self::effects`] of what differs between it and `other`, which
    /// [`Self::flows_like`] it.
    fn effects_of_change(&self, other: &Self, locals: &FxHashSet<&str>) -> Vec<&'a str> {
        let Some((gone, added)) = self.changed_bodies(other) else {
            let mut names = self.effects(locals);
            names.extend(other.effects(locals));
            return names;
        };
        let mut names = self.effects_within(&gone, locals);
        names.extend(other.effects_within(&added, locals));
        names
    }

    /// The closure bodies it and `other`, which [`Self::flows_like`] it, hold
    /// differently, if they differ in those alone.
    fn changed_bodies(&self, other: &Self) -> Option<(Vec<TextRange>, Vec<TextRange>)> {
        (self.bodies.len() == other.bodies.len() && self.comments == other.comments).then(|| {
            self.bodies
                .iter()
                .zip(&other.bodies)
                .filter(|(old, new)| self.text[**old] != other.text[**new])
                .unzip()
        })
    }

    /// The names the code in `ranges`, which are in order and apart, binds to a
    /// function or to a value it names, in whatever scope, and those of the
    /// variables from outside the statement it writes a field of.
    fn loose_names_within(&self, ranges: &[TextRange]) -> Vec<&'a str> {
        if ranges.is_empty() {
            return Vec::new();
        }
        let text = self.text;
        let bound = self.bindings();
        let is_within = |position: TextSize| any_contains(ranges, position);
        let is_named = |value: Option<&LuaExpr>| {
            matches!(
                value,
                Some(LuaExpr::ClosureExpr(_) | LuaExpr::NameExpr(_) | LuaExpr::IndexExpr(_))
            )
        };
        let mut names = Vec::new();
        for stat in self
            .stat
            .descendants::<LuaStat>()
            .filter(|stat| is_within(stat.get_position()))
        {
            let mut written = Vec::new();
            match stat {
                LuaStat::AssignStat(stat) => {
                    let (targets, values) = stat.get_var_and_expr_list();
                    let named = |(at, target)| (target, is_named(values.get(at)));
                    written.extend(targets.into_iter().enumerate().map(named));
                }
                LuaStat::FuncStat(stat) => {
                    written.extend(stat.get_func_name().map(|target| (target, true)));
                }
                LuaStat::LocalStat(stat) => {
                    let values = stat.get_value_exprs().collect::<Vec<_>>();
                    let named = stat
                        .get_local_name_list()
                        .enumerate()
                        .filter(|(at, _)| is_named(values.get(*at)));
                    names.extend(named.filter_map(|(_, name)| name.get_name_token()));
                }
                LuaStat::LocalFuncStat(stat) => {
                    let name = stat.get_local_name();
                    names.extend(name.and_then(|name| name.get_name_token()));
                }
                _ => {}
            }
            for (target, named) in written {
                match target {
                    LuaVarExpr::NameExpr(name) => {
                        names.extend(name.get_name_token().filter(|_| named));
                    }
                    LuaVarExpr::IndexExpr(index) => {
                        let prefix = index.get_prefix_expr();
                        let roots = prefix
                            .iter()
                            .flat_map(|prefix| prefix.descendants::<LuaNameExpr>())
                            .filter_map(|name| name.get_name_token())
                            .filter(|name| {
                                let range = name.get_range();
                                is_free(&bound, &text[range], range.start())
                            });
                        names.extend(roots);
                    }
                }
            }
        }
        names.iter().map(|name| &text[name.get_range()]).collect()
    }

    /// Those of `locals` the code in `ranges`, which are in order and apart,
    /// calls by name.
    fn locals_called_within(&self, ranges: &[TextRange], locals: &FxHashSet<&str>) -> Vec<&'a str> {
        self.stat
            .descendants::<LuaCallExpr>()
            .filter(|call| any_contains(ranges, call.get_position()))
            .filter_map(|call| match call.get_prefix_expr()? {
                LuaExpr::NameExpr(name) => Some(&self.text[name.get_name_token()?.get_range()]),
                _ => None,
            })
            .filter(|name| locals.contains(name))
            .collect()
    }

    /// The [`Self::effects`] of the code in `ranges`, which are in order and
    /// apart, but for the locals it declares.
    fn effects_within(&self, ranges: &[TextRange], locals: &FxHashSet<&str>) -> Vec<&'a str> {
        if ranges.is_empty() {
            return Vec::new();
        }
        let text = self.text;
        let bound = self.bindings();
        let word_of = |name: Option<LuaNameToken>| Some(&text[name?.get_range()]);
        let is_free = |name: &str, position: TextSize| is_free(&bound, name, position);
        let mut names = Vec::new();
        let mut assign = |target: LuaVarExpr| match target {
            LuaVarExpr::NameExpr(name) => {
                if let Some(word) = word_of(name.get_name_token())
                    && is_free(word, name.get_position())
                {
                    names.push(word);
                }
            }
            LuaVarExpr::IndexExpr(index) => {
                if !self.is_outside_closures(index.get_position()) {
                    return;
                }
                match index.get_index_key() {
                    Some(LuaIndexKey::Name(name)) => names.push(&text[name.get_range()]),
                    Some(LuaIndexKey::String(key)) if is_name(unquoted(&text[key.get_range()])) => {
                        names.push(unquoted(&text[key.get_range()]));
                    }
                    _ => {
                        let range = index.get_range();
                        names.extend(
                            self.names()
                                .filter(|(_, position)| range.contains(*position))
                                .map(|(name, _)| name),
                        );
                    }
                }
            }
        };
        let is_within = |position: TextSize| any_contains(ranges, position);
        for stat in self
            .stat
            .descendants::<LuaAssignStat>()
            .filter(|stat| is_within(stat.get_position()))
        {
            stat.get_var_and_expr_list()
                .0
                .into_iter()
                .for_each(&mut assign);
        }
        for stat in self
            .stat
            .descendants::<LuaFuncStat>()
            .filter(|stat| is_within(stat.get_position()))
        {
            stat.get_func_name().into_iter().for_each(&mut assign);
        }
        for name in self.stat.descendants::<LuaNameExpr>() {
            if let Some(word) = word_of(name.get_name_token())
                && locals.contains(word)
                && is_within(name.get_position())
                && is_free(word, name.get_position())
                && writes_or_passes_on(&name)
            {
                names.push(word);
            }
        }
        names
    }

    /// Where each name it declares inside itself is that declaration.
    fn bindings(&self) -> FxHashMap<&'a str, Vec<TextRange>> {
        let text = self.text;
        let mut bound = FxHashMap::<&str, Vec<TextRange>>::default();
        let mut bind = |name: Option<LuaNameToken>, scope: Option<TextRange>| {
            if let Some(name) = name {
                bound
                    .entry(&text[name.get_range()])
                    .or_default()
                    .extend(scope);
            }
        };
        let mut methods = Vec::new();
        let rest_of_block = |stat: &LuaStat, from: TextSize| {
            let block = stat.get_parent_block()?.get_range();
            (*stat != self.stat && from <= block.end()).then(|| TextRange::new(from, block.end()))
        };
        for node in self.stat.descendants::<LuaAst>() {
            match node {
                LuaAst::LuaLocalStat(local) => {
                    let scope =
                        rest_of_block(&LuaStat::LocalStat(local.clone()), local.get_range().end());
                    for name in local.get_local_name_list() {
                        bind(name.get_name_token(), scope);
                    }
                }
                LuaAst::LuaLocalFuncStat(local) => {
                    let scope =
                        rest_of_block(&LuaStat::LocalFuncStat(local.clone()), local.get_position());
                    let name = local.get_local_name();
                    bind(name.and_then(|name| name.get_name_token()), scope);
                }
                LuaAst::LuaForStat(stat) => {
                    let scope = stat.get_block().map(|block| block.get_range());
                    bind(stat.get_var_name(), scope);
                }
                LuaAst::LuaForRangeStat(stat) => {
                    let scope = stat.get_block().map(|block| block.get_range());
                    for name in stat.get_var_name_list() {
                        bind(Some(name), scope);
                    }
                }
                LuaAst::LuaClosureExpr(closure) => {
                    let scope = closure.get_block().map(|block| block.get_range());
                    for param in closure
                        .get_params_list()
                        .into_iter()
                        .flat_map(|params| params.get_params())
                    {
                        bind(param.get_name_token(), scope);
                    }
                    let is_method = closure.get_parent::<LuaFuncStat>().is_some_and(|stat| {
                        matches!(
                            stat.get_func_name(),
                            Some(LuaVarExpr::IndexExpr(index))
                                if index.get_index_token().is_some_and(|token| token.is_colon())
                        )
                    });
                    if is_method {
                        methods.extend(scope);
                    }
                }
                _ => {}
            }
        }
        bound.entry("self").or_default().extend(methods);
        bound
    }
}

/// Whether the name at `position` is none of those `bound` inside its
/// statement.
fn is_free(bound: &FxHashMap<&str, Vec<TextRange>>, name: &str, position: TextSize) -> bool {
    !bound
        .get(name)
        .is_some_and(|scopes| scopes.iter().any(|scope| scope.contains(position)))
}

fn is_annotated(comment: &LuaComment) -> bool {
    comment.get_doc_tags().next().is_some()
}

/// Whether one of `ranges`, which are in order and apart, holds `position`.
fn any_contains(ranges: &[TextRange], position: TextSize) -> bool {
    let after = ranges.partition_point(|range| range.end() <= position);
    ranges
        .get(after)
        .is_some_and(|range| range.contains(position))
}

/// Whether this use of `name` can change what it holds: it assigns it or a
/// field reached through it, or hands its value on to where that can happen.
/// Calling it, reading a field and testing it do not.
fn writes_or_passes_on(name: &LuaNameExpr) -> bool {
    let mut node = name.syntax().clone();
    let mut is_index = false;
    while let Some(parent) = node.parent() {
        match parent.kind().into() {
            LuaSyntaxKind::ParenExpr => {}
            LuaSyntaxKind::IndexExpr => is_index = true,
            LuaSyntaxKind::BinaryExpr if evaluates_to(&parent, &node) => {}
            LuaSyntaxKind::FuncStat => return true,
            LuaSyntaxKind::AssignStat => return !is_index || is_assigned(&parent, &node),
            LuaSyntaxKind::UnaryExpr
            | LuaSyntaxKind::BinaryExpr
            | LuaSyntaxKind::IfStat
            | LuaSyntaxKind::ElseIfClauseStat
            | LuaSyntaxKind::WhileStat
            | LuaSyntaxKind::RepeatStat
            | LuaSyntaxKind::ForStat => return false,
            kind => return !is_index && !LuaCallExpr::can_cast(kind),
        }
        node = parent;
    }
    true
}

/// Whether the binary expression `binary` can be the very value of its
/// `operand`. An `and` is its left one only when that is `nil` or `false`.
fn evaluates_to(binary: &LuaSyntaxNode, operand: &LuaSyntaxNode) -> bool {
    let Some(binary) = LuaBinaryExpr::cast(binary.clone()) else {
        return false;
    };
    match binary.get_op_token().map(|token| token.get_op()) {
        Some(BinaryOperator::OpOr) => true,
        Some(BinaryOperator::OpAnd) => binary
            .get_left_expr()
            .is_none_or(|left| left.syntax() != operand),
        _ => false,
    }
}

fn is_assigned(assignment: &LuaSyntaxNode, node: &LuaSyntaxNode) -> bool {
    LuaAssignStat::cast(assignment.clone()).is_some_and(|stat| {
        let (targets, _) = stat.get_var_and_expr_list();
        targets.iter().any(|target| target.syntax() == node)
    })
}

fn unquoted(word: &str) -> &str {
    word.trim_matches(['"', '\'', '[', '=', ']'])
}

fn is_name(word: &str) -> bool {
    word.starts_with(|c: char| c == '_' || c.is_alphabetic())
}

/// How far a change reaches through the statements that held before it.
struct Reach<'a, 'c> {
    code: &'c Code<'a>,
    locals: &'c FxHashSet<&'a str>,
    /// The statements that hold each name, each with whether it may redirect
    /// the flow by it.
    holders: FxHashMap<&'a str, Vec<(usize, bool)>>,
    /// Whether each statement still holds what it did as far as was found.
    stands: Vec<bool>,
    /// The names yet to follow.
    names: Vec<&'a str>,
}

impl<'a, 'c> Reach<'a, 'c> {
    fn new(code: &'c Code<'a>, old_of: &[Option<usize>], locals: &'c FxHashSet<&'a str>) -> Self {
        let mut holders = FxHashMap::<&str, Vec<(usize, bool)>>::default();
        for (at, statement) in code.statements.iter().enumerate() {
            if old_of[at].is_none() {
                continue;
            }
            let redirects_flow = statement.redirects_flow();
            for (name, position) in statement.names() {
                let holders = holders.entry(name).or_default();
                if holders.last().is_none_or(|(last, _)| *last != at) {
                    holders.push((at, false));
                }
                if let Some((_, redirects)) = holders.last_mut()
                    && redirects_flow
                    && !*redirects
                {
                    *redirects = statement.is_outside_closures(position);
                }
            }
        }
        Self {
            code,
            locals,
            holders,
            stands: old_of.iter().map(Option::is_some).collect(),
            names: Vec::new(),
        }
    }

    fn fall(&mut self, at: usize) {
        if std::mem::take(&mut self.stands[at]) {
            let effects = self.code.statements[at].effects(self.locals);
            self.names.extend(effects);
        }
    }

    fn fall_from(&mut self, first: usize) {
        for at in first..self.stands.len() {
            self.fall(at);
        }
    }

    fn spread(&mut self) {
        while let Some(name) = self.names.pop() {
            for (at, redirects) in self.holders.remove(name).unwrap_or_default() {
                self.fall(at);
                if redirects {
                    self.fall_from(at + 1);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use glua_parser::{LuaParser, ParserConfig};

    use super::{StandingStatement, standing_statements};
    use crate::PositionMap;

    /// The text of each statement that stands once `old` reads `new`.
    fn standing<'a>(old: &str, new: &'a str) -> Vec<&'a str> {
        let parse = |text: &str| LuaParser::parse(text, ParserConfig::default());
        let (old_tree, new_tree) = (parse(old), parse(new));
        let map = PositionMap::new(old, new);
        standing_statements(&old_tree, &new_tree, &map)
            .into_iter()
            .map(|statement| {
                assert_eq!(&old[statement.old], &new[statement.new]);
                &new[statement.new]
            })
            .collect()
    }

    /// The text of each statement that stands once `old` reads `new` and that
    /// `keeps` accepts.
    fn standing_where<'a>(
        old: &str,
        new: &'a str,
        keeps: impl Fn(&StandingStatement) -> bool,
    ) -> Vec<&'a str> {
        let parse = |text: &str| LuaParser::parse(text, ParserConfig::default());
        let map = PositionMap::new(old, new);
        standing_statements(&parse(old), &parse(new), &map)
            .into_iter()
            .filter(keeps)
            .map(|statement| &new[statement.new])
            .collect()
    }

    fn isolated<'a>(old: &str, new: &'a str) -> Vec<&'a str> {
        standing_where(old, new, |statement| statement.isolated)
    }

    fn uncalled<'a>(old: &str, new: &'a str) -> Vec<&'a str> {
        standing_where(old, new, |statement| statement.uncalled)
    }

    /// Only the changed body of a block counts, and of what it binds only what
    /// it calls reaches a statement that shares its names.
    #[test]
    fn a_name_shared_with_a_changed_body_leaves_a_statement_uncalled() {
        let text = |size: u32| {
            format!(
                "local function helper(p) print(p) end\n\
                 local function other(p) print(p) end\n\
                 function T.g() local pnl = self local v = pnl end\n\
                 do\nfunction T.f() local self = make() local pnl = self local v = pnl helper({size}) end\n\
                 function T.h() other(1) end\nend\n"
            )
        };
        let (old, new) = (text(400), text(401));

        assert_eq!(
            uncalled(&old, &new),
            [
                "local function other(p) print(p) end",
                "function T.g() local pnl = self local v = pnl end"
            ]
        );
        assert_eq!(
            isolated(&old, &new),
            ["local function other(p) print(p) end"]
        );
    }

    #[test]
    fn a_name_bound_or_written_in_a_changed_body_is_loose_across_the_file() {
        let edited = |body: &str| {
            format!(
                "function T.f() {body} end\nfunction T.g() send() end\nfunction T.h() alias() end\nfunction T.i() local alias = send end\nU.a = 1\nV.a = 1\n"
            )
        };
        assert_eq!(
            isolated(&edited(""), &edited("local function send() end")),
            ["U.a = 1", "V.a = 1"]
        );
        assert_eq!(
            isolated(&edited("local x"), &edited("local x U.b = 1")),
            [
                "function T.g() send() end",
                "function T.h() alias() end",
                "function T.i() local alias = send end",
                "V.a = 1"
            ]
        );
        assert_eq!(
            isolated(&edited("local x"), &edited("local U U.b = 1")),
            [
                "function T.g() send() end",
                "function T.h() alias() end",
                "function T.i() local alias = send end",
                "U.a = 1",
                "V.a = 1"
            ]
        );
    }

    /// What a parameter holds comes of every call of its function, so a
    /// changed call reaches the function, and those it calls in turn, but no
    /// other caller.
    #[test]
    fn a_changed_call_leaves_the_local_functions_it_reaches_unisolated() {
        let text = |argument: &str| {
            format!(
                "local function inner(p) print(p) end\nlocal function outer(p) inner(p) end\n\
                 function T.other() outer(1) end\nfunction T.changed() outer({argument}) end\n"
            )
        };

        assert_eq!(
            isolated(&text("2"), &text("\"x\"")),
            ["function T.other() outer(1) end"]
        );
    }

    #[test]
    fn a_definition_added_among_others_leaves_those_that_do_not_name_it() {
        assert_eq!(
            standing(
                "T.a = 1\nT.b = T.a\n",
                "T.a = 1\nfunction T.new() end\nT.b = T.a\n"
            ),
            ["T.a = 1", "T.b = T.a"]
        );
        assert_eq!(
            standing(
                "T.a = 1\nT.b = T.a\nT.c = 2\n",
                "T.a = \"x\"\nT.b = T.a\nT.c = 2\n"
            ),
            ["T.c = 2"]
        );
    }

    #[test]
    fn a_key_that_is_no_name_reaches_what_names_its_table() {
        assert_eq!(
            standing(
                "T[\"1\"] = 1\nT.b = T[\"1\"]\nU.c = 2\n",
                "T[\"1\"] = \"x\"\nT.b = T[\"1\"]\nU.c = 2\n"
            ),
            ["U.c = 2"]
        );
    }

    #[test]
    fn a_change_reaches_through_what_it_reaches() {
        assert_eq!(
            standing(
                "local a = 1\nlocal b = a\nT.c = b\nT.d = T.c\nT.e = 1\n",
                "local a = \"x\"\nlocal b = a\nT.c = b\nT.d = T.c\nT.e = 1\n"
            ),
            ["T.e = 1"]
        );
        assert_eq!(
            standing(
                "local a\nfunction T.set(p) a = p end\nT.b = a\nT.c = 1\n",
                "local a\nfunction T.set(p) a = 1 end\nT.b = a\nT.c = 1\n"
            ),
            ["T.c = 1"]
        );
    }

    #[test]
    fn what_follows_a_changed_branch_or_call_falls_with_it() {
        let after = "T.a = 1\nif x then return end\nT.b = 2\n";
        assert_eq!(standing("T.a = 1\nT.b = 2\n", after), ["T.a = 1"]);
        assert_eq!(
            standing("T.a = 1\nrun(1)\nT.b = 2\n", "T.a = 1\nrun(2)\nT.b = 2\n"),
            ["T.a = 1"]
        );
        assert_eq!(
            standing(
                "local x = 1\nif x then return end\nT.b = 2\n",
                "local x\nif x then return end\nT.b = 2\n"
            ),
            [""; 0]
        );
    }

    #[test]
    fn a_callback_body_changes_nothing_after_the_call_it_is_passed_to() {
        assert_eq!(
            standing(
                "hook.Add(\"a\", function() T.x = 1 end)\nT.b = 2\n",
                "hook.Add(\"a\", function() T.x = 2 end)\nT.b = 2\n"
            ),
            ["T.b = 2"]
        );
        assert_eq!(
            standing(
                "(function() T.x = 1 end)()\nT.b = 2\n",
                "(function() T.x = 2 end)()\nT.b = 2\n"
            ),
            [""; 0]
        );
    }

    #[test]
    fn a_name_bound_inside_the_changed_statement_reaches_nothing() {
        assert_eq!(
            standing(
                "local v = 1\nfunction T.f() local v v = 1 end\nT.b = v\n",
                "local v = 1\nfunction T.f() local v v = 2 end\nT.b = v\n"
            ),
            ["local v = 1", "T.b = v"]
        );
    }

    #[test]
    fn a_changed_annotation_or_jump_leaves_nothing() {
        assert_eq!(
            standing(
                "---@class A\nT.a = 1\nT.b = 2\n",
                "---@class B\nT.a = 1\nT.b = 2\n"
            ),
            [""; 0]
        );
        assert_eq!(
            standing(
                "---@param a number\nfunction T.a(a) end\nT.b = 2\n",
                "---@param a string\nfunction T.a(a) end\nT.b = 2\n"
            ),
            ["T.b = 2"]
        );
        assert_eq!(standing("T.a = 1\n", "::top::\nT.a = 1\n"), [""; 0]);
    }

    #[test]
    fn a_plain_comment_moving_onto_another_statement_changes_none() {
        assert_eq!(
            standing(
                "-- parts\ninclude(\"a.lua\")\nT.b = 2\n",
                "function T.new() end\n-- parts\ninclude(\"a.lua\")\nT.b = 2\n"
            ),
            ["include(\"a.lua\")", "T.b = 2"]
        );
        assert_eq!(
            standing(
                "local a = 1\nT.b = 2\n---@type number\nlocal c = f()\n",
                "local a = 1\n---@type number\nT.b = 2\nlocal c = f()\n"
            ),
            ["local a = 1"]
        );
    }

    #[test]
    fn a_changed_closure_reaches_only_what_its_own_body_does() {
        let source = |value: u32| {
            format!(
                "local a = make()\nlocal b = 1\nT.x = b\nT.y = 1\n\
                 do\nT.y = 2\nfunction T.first() a = 1 end\n\
                 function T.second() b = {value} end\nend\nT.z = 1\n"
            )
        };
        assert_eq!(
            standing(&source(1), &source(2)),
            ["local a = make()", "T.y = 1", "T.z = 1"]
        );
    }

    #[test]
    fn code_moving_from_one_closure_to_another_is_a_change_of_both() {
        assert_eq!(
            standing(
                "local a = 1\nT.b = a\nrun(function() a = 2 end, function() end)\n",
                "local a = 1\nT.b = a\nrun(function() end, function() a = 2 end)\n"
            ),
            [""; 0]
        );
    }

    #[test]
    fn a_changed_parameter_annotation_reaches_what_names_its_function() {
        assert_eq!(
            standing(
                "---@param p number\nfunction T.a(p) end\nT.b = T.a\nT.c = 2\n",
                "---@param p string\nfunction T.a(p) end\nT.b = T.a\nT.c = 2\n"
            ),
            ["T.c = 2"]
        );
    }

    /// Whether a function's body going from empty to `body` reaches the local
    /// `t` declared above it.
    fn is_local_reached_by(body: &str) -> bool {
        let source =
            |body: &str| format!("local t = make()\nT.a = 1\nfunction T.f() {body} end\nT.b = 2\n");
        let (old, new) = (source(""), source(body));
        let stands = standing(&old, &new);
        if stands.is_empty() {
            return true;
        }
        assert_eq!(stands, ["local t = make()", "T.a = 1", "T.b = 2"], "{body}");
        false
    }

    #[test]
    fn a_body_that_only_reads_a_local_does_not_reach_it() {
        for body in [
            "return t:GetBool()",
            "return t(\"str\")",
            "return t.x.y",
            "T.x = t.x",
            "return T[t]",
            "f(t.x or 1)",
            "if t and not t then end",
            "return t == 1, t + 1, t and 1",
            "for i = 1, t do end",
            "while t do end",
            "repeat until t",
        ] {
            assert!(!is_local_reached_by(body), "{body}");
        }
    }

    #[test]
    fn a_body_that_writes_to_a_local_or_passes_it_on_reaches_it() {
        for body in [
            "t = 1",
            "t.x = 1",
            "t.x.y = 1",
            "t[1] = 1",
            "t[1].x = 1",
            "(t or T).x = 1",
            "function t.x() end",
            "function t.x:y() end",
            "f(t)",
            "T:f(t)",
            "return t",
            "return { t }",
            "return { k = t }",
            "T.x = t",
            "local y = t",
            "local y = (t)",
            "local y = t or {}",
            "local y = T and t",
            "for _ in next, t do end",
        ] {
            assert!(is_local_reached_by(body), "{body}");
        }
    }
}
