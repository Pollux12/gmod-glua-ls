use glua_parser::{
    BinaryOperator, LuaAstNode, LuaAstToken, LuaBinaryExpr, LuaBlock, LuaCallArgList, LuaCallExpr,
    LuaElseClauseStat, LuaElseIfClauseStat, LuaExpr, LuaForRangeStat, LuaIfStat, LuaLiteralToken,
    LuaRepeatStat, LuaSyntaxNode, LuaWhileStat, UnaryOperator,
};
use rowan::{TextRange, TextSize};

use crate::{
    FileId, InFiled, LuaDeclId, LuaMemberId, LuaTypeCache, LuaTypeOwner, LuaUnionType,
    compilation::analyzer::lua::iterates_table_member_map,
    db_index::{
        DbIndex, LuaMemberOwner, LuaType, LuaTypeDeclId, derivation, is_informative_type,
        is_undetermined_type,
    },
};

pub(super) fn gmod_global_provider(db: &DbIndex, caller: FileId, provider: FileId) -> Option<()> {
    let modules = db.get_module_index();
    let workspace = modules.get_workspace_id(provider)?;
    // GMod redeclares the real builtin in its active annotation library. A
    // same-named workspace function or an arbitrary library is not that builtin.
    let annotations = db
        .get_file_emmyrc(caller)
        .gmod
        .annotations_path
        .as_deref()?;
    let root = crate::normalize_workspace_root(std::path::PathBuf::from(annotations));
    if !workspace.is_library()
        || !modules.is_meta_file(&provider)
        || modules.get_workspace_id_for_root(&root) != Some(workspace)
        || db.get_vfs().get_file_path(&provider)? != &root.join("global.lua")
    {
        return None;
    }
    Some(())
}

/// Cheap upper-bound estimate of one file's member/reference index writes from
/// its syntax text length, without walking the tree.
///
/// Dense field writes can exceed one entry per 16 bytes and
/// sparse files use far fewer, so callers treat the result as a reservation
/// hint only: under-estimating merely leaves some rehashing in place, and
/// over-estimating leaves bounded slack. Never changes indexed facts.
pub fn estimate_file_index_entries(text_len: usize) -> usize {
    const BYTES_PER_ENTRY: usize = 16;
    const MIN_ENTRIES: usize = 8;
    const MAX_ENTRIES: usize = 4096;
    (text_len / BYTES_PER_ENTRY + MIN_ENTRIES).min(MAX_ENTRIES)
}

/// Whether `expr` is a `nil` literal, possibly parenthesized. A `nil` write is
/// a delete: it removes an entry, it never adds a member typed `nil`.
pub fn is_nil_literal_expr(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::LiteralExpr(literal_expr) => {
            matches!(literal_expr.get_literal(), Some(LuaLiteralToken::Nil(_)))
        }
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .is_some_and(|expr| is_nil_literal_expr(&expr)),
        _ => false,
    }
}

/// Whether `node`'s value is only tested for presence; the left of an untested `or` is a
/// fallback. `guard_call_arg` decides whether the call tests this argument.
pub fn is_presence_tested(
    node: &LuaSyntaxNode,
    guard_call_arg: &mut dyn FnMut(&LuaCallExpr) -> bool,
) -> bool {
    let Some(parent) = node.parent() else {
        return false;
    };
    if let Some(LuaExpr::ParenExpr(paren)) = LuaExpr::cast(parent.clone()) {
        return is_presence_tested(paren.syntax(), guard_call_arg);
    }
    if let Some(LuaExpr::UnaryExpr(unary)) = LuaExpr::cast(parent.clone()) {
        return unary
            .get_op_token()
            .is_some_and(|op| op.get_op() == UnaryOperator::OpNot)
            && (is_short_circuit_left(unary.syntax())
                || is_presence_tested(unary.syntax(), guard_call_arg));
    }
    if let Some(LuaExpr::BinaryExpr(binary)) = LuaExpr::cast(parent.clone()) {
        let (Some(op), Some((left, right))) = (
            binary.get_op_token().map(|op| op.get_op()),
            binary.get_exprs(),
        ) else {
            return false;
        };
        let is_left = left.syntax() == node;
        return match op {
            BinaryOperator::OpAnd => is_left || is_presence_tested(binary.syntax(), guard_call_arg),
            BinaryOperator::OpOr => is_presence_tested(binary.syntax(), guard_call_arg),
            BinaryOperator::OpEq | BinaryOperator::OpNe => {
                is_nil_literal_expr(if is_left { &right } else { &left })
            }
            _ => false,
        };
    }
    if let Some(args) = LuaCallArgList::cast(parent.clone()) {
        return args
            .get_parent::<LuaCallExpr>()
            .is_some_and(|call| guard_call_arg(&call));
    }
    let is_condition_of =
        |condition: Option<LuaExpr>| condition.is_some_and(|condition| condition.syntax() == node);
    LuaIfStat::cast(parent.clone()).is_some_and(|stat| is_condition_of(stat.get_condition_expr()))
        || LuaElseIfClauseStat::cast(parent.clone())
            .is_some_and(|clause| is_condition_of(clause.get_condition_expr()))
        || LuaWhileStat::cast(parent.clone())
            .is_some_and(|stat| is_condition_of(stat.get_condition_expr()))
        || LuaRepeatStat::cast(parent)
            .is_some_and(|stat| is_condition_of(stat.get_condition_expr()))
}

/// Whether `node` is the left operand of an `and` or `or`, whose truthiness picks the result.
fn is_short_circuit_left(node: &LuaSyntaxNode) -> bool {
    let Some(LuaExpr::BinaryExpr(binary)) = node.parent().and_then(LuaExpr::cast) else {
        return false;
    };
    binary
        .get_op_token()
        .is_some_and(|op| matches!(op.get_op(), BinaryOperator::OpAnd | BinaryOperator::OpOr))
        && binary
            .get_exprs()
            .is_some_and(|(left, _)| left.syntax() == node)
}

/// Whether `expr` is a `nil` or `false` literal, possibly parenthesized: a value
/// `x or default` replaces with its default.
pub fn is_falsy_literal_expr(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::LiteralExpr(literal_expr) => match literal_expr.get_literal() {
            Some(LuaLiteralToken::Nil(_)) => true,
            Some(LuaLiteralToken::Bool(value)) => !value.is_true(),
            _ => false,
        },
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .is_some_and(|expr| is_falsy_literal_expr(&expr)),
        _ => false,
    }
}

/// Lua truthiness known without type inference.
pub(super) fn static_truthiness(expr: &LuaExpr) -> Option<bool> {
    match expr {
        LuaExpr::ParenExpr(paren_expr) => static_truthiness(&paren_expr.get_expr()?),
        LuaExpr::TableExpr(_) | LuaExpr::ClosureExpr(_) => Some(true),
        LuaExpr::LiteralExpr(literal_expr) => match literal_expr.get_literal()? {
            LuaLiteralToken::Bool(bool_token) => Some(bool_token.is_true()),
            LuaLiteralToken::Nil(_) => Some(false),
            LuaLiteralToken::Number(_) | LuaLiteralToken::String(_) => Some(true),
            LuaLiteralToken::Dots(_) | LuaLiteralToken::Question(_) => None,
        },
        _ => None,
    }
}

/// Whether a condition written as a constant keeps `node` from ever running.
pub(crate) fn in_dead_code(node: &LuaSyntaxNode) -> bool {
    let truth = |cond: Option<LuaExpr>| cond.as_ref().and_then(static_truthiness);
    std::iter::successors(Some(node.clone()), |node| node.parent()).any(|node| {
        let Some(parent) = node.parent() else {
            return false;
        };
        if let Some(binary) = LuaBinaryExpr::cast(parent.clone()) {
            let skipping = match binary.get_op_token().map(|token| token.get_op()) {
                Some(BinaryOperator::OpAnd) => false,
                Some(BinaryOperator::OpOr) => true,
                _ => return false,
            };
            return binary.get_exprs().is_some_and(|(left, right)| {
                right.syntax() == &node && static_truthiness(&left) == Some(skipping)
            });
        }
        if !LuaBlock::can_cast(node.kind().into()) {
            return false;
        }
        if let Some(stat) = LuaIfStat::cast(parent.clone()) {
            return truth(stat.get_condition_expr()) == Some(false);
        }
        if let Some(stat) = LuaWhileStat::cast(parent.clone()) {
            return truth(stat.get_condition_expr()) == Some(false);
        }
        if !LuaElseIfClauseStat::can_cast(parent.kind().into())
            && !LuaElseClauseStat::can_cast(parent.kind().into())
        {
            return false;
        }
        LuaElseIfClauseStat::cast(parent.clone())
            .is_some_and(|clause| truth(clause.get_condition_expr()) == Some(false))
            || parent
                .parent()
                .and_then(LuaIfStat::cast)
                .is_some_and(|stat| {
                    truth(stat.get_condition_expr()) == Some(true)
                        || stat
                            .get_else_if_clause_list()
                            .take_while(|branch| {
                                branch.get_position() < parent.text_range().start()
                            })
                            .any(|branch| truth(branch.get_condition_expr()) == Some(true))
                })
    })
}

/// Whether `expr` in tail position can expand to fill extra assignment slots:
/// a call returns all its values, and `...` spreads.
pub fn expr_expands_to_fill_slots(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::CallExpr(_) => true,
        LuaExpr::LiteralExpr(literal_expr) => {
            matches!(literal_expr.get_literal(), Some(LuaLiteralToken::Dots(_)))
        }
        _ => false,
    }
}

/// Whether `typ` is a raw template placeholder inherited from a generic-for
/// variable that nothing has bound yet.
pub fn holds_unbound_iter_template(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
    typ: &LuaType,
) -> bool {
    if !typ.contain_tpl() {
        return false;
    }

    expr.ancestors::<LuaForRangeStat>().any(|for_range_stat| {
        for_range_stat.get_var_name_list().any(|var_name| {
            let decl_id = LuaDeclId::new(file_id, var_name.get_position());
            db.get_type_index()
                .get_type_cache(&decl_id.into())
                .is_some_and(|cache| cache.as_type().contain_tpl())
        })
    })
}

/// Whether `expr` is a plain read of a variable of an enclosing `pairs` loop.
///
/// Those loops take their variable types from the iterated table's member map,
/// so [`analyze_for_range_stat`] queues a retry that re-derives them once the
/// map settles. A fact that copies the variable holds the same pre-settlement
/// snapshot, but nothing retries it, so committing one here would freeze
/// whichever members happened to be indexed first. Queue it behind the retry
/// instead.
///
/// Only a direct read qualifies. An expression that merely mentions the variable
/// — a concatenation, a call argument — has a type its own operator decides, so
/// deferring it buys nothing and costs a retry.
///
/// [`analyze_for_range_stat`]: super::lua::analyze_for_range_stat
pub fn reads_settling_iter_var(db: &DbIndex, file_id: FileId, expr: &LuaExpr) -> bool {
    let LuaExpr::NameExpr(name_expr) = expr else {
        return false;
    };
    let Some(name) = name_expr.get_name_text() else {
        return false;
    };
    let Some(decl) = db
        .get_decl_index()
        .get_decl_tree(&file_id)
        .and_then(|decl_tree| decl_tree.find_local_decl(&name, name_expr.get_position()))
    else {
        return false;
    };

    expr.ancestors::<LuaForRangeStat>()
        .filter(|for_range_stat| iterates_table_member_map(db, file_id, for_range_stat))
        .flat_map(|for_range_stat| for_range_stat.get_var_name_list())
        .any(|var_name| LuaDeclId::new(file_id, var_name.get_position()) == decl.get_id())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeCacheWriteMode {
    /// Preserve an existing cache and only write when the owner is currently
    /// uncached. This is the default for doc/discovery surfaces that should not
    /// overwrite an earlier authority decision.
    InsertOnly,
    /// Replace the cache unconditionally. This is reserved for policy decisions
    /// that have already computed the final widened or synthesized type.
    ForceOverwrite,
}

/// Writes a type cache using the requested low-level write mode.
///
/// Call sites fall into doc-annotation, assignment-inferred, and
/// resolved-synthesized families.
pub fn write_type_cache(
    db: &mut DbIndex,
    owner: LuaTypeOwner,
    cache: LuaTypeCache,
    mode: TypeCacheWriteMode,
) {
    match mode {
        TypeCacheWriteMode::InsertOnly => db.get_type_index_mut().bind_type(owner.clone(), cache),
        TypeCacheWriteMode::ForceOverwrite => db
            .get_type_index_mut()
            .force_bind_type(owner.clone(), cache),
    }
    bind_global_path_class(db, &owner);
}

/// Binds an inferred/declared type and preserves the legacy declaration merge
/// behavior.
///
/// This is intentionally broader than `write_type_cache`: when a cache already
/// exists it may merge table members into a resolved definition, or replace only
/// the narrow uninformative inferred cases documented by
/// `should_replace_uninformative_inferred_cache`.
pub fn bind_type(
    db: &mut DbIndex,
    type_owner: LuaTypeOwner,
    type_cache: LuaTypeCache,
) -> Option<()> {
    let decl_type_cache = db.get_type_index().get_type_cache(&type_owner);

    if decl_type_cache.is_none() {
        seed_type_slot(db, type_owner, type_cache);
    } else {
        // A write that leaves the slot as it is still produces it, so a reset
        // of the statement's outputs reaches what it seeded on an earlier run.
        derivation::note_write(|| derivation::FactKey::type_cache(&type_owner));
        let decl_type_cache = decl_type_cache?;
        let decl_type = decl_type_cache.as_type();
        if should_replace_uninformative_inferred_cache(&type_owner, decl_type_cache, &type_cache) {
            db.get_type_index_mut()
                .force_bind_type(type_owner.clone(), type_cache);
            bind_global_path_class(db, &type_owner);
        } else {
            // A guarded `X.k = X.k or {}` bootstrap of a path whose
            // declaration carries a `---@class` assigns that class's own
            // table: the literal canonicalises to the class owner. Merging it
            // into the class type states nothing new, and widens `C` to
            // `C|table`.
            if !incoming_is_the_declared_class_table(db, decl_type, type_cache.as_type()) {
                merge_def_type(db, decl_type.clone(), type_cache.as_type().clone(), 0);
            }
        }
    }

    Some(())
}

/// Seeds a type owner that holds nothing yet, widening a mutable declaration's
/// literal to its base type on the way in.
fn seed_type_slot(db: &mut DbIndex, type_owner: LuaTypeOwner, type_cache: LuaTypeCache) {
    let type_cache = widen_mutable_decl_literal(db, &type_owner, type_cache);
    let type_cache = match class_table_seed_type(db, type_cache.as_type()) {
        Some(class_type) => LuaTypeCache::InferType(class_type),
        None => type_cache,
    };
    db.get_type_index_mut()
        .force_bind_type(type_owner.clone(), type_cache);
    bind_global_path_class(db, &type_owner);
}

/// The class a table literal belongs to, when it is the table a
/// class-annotated global path was declared with.
///
/// `X.k = X.k or {}` in a second file assigns the very table the first file
/// annotated, and a reader of `X.k` holds that same table. Seeding the literal
/// instead of the class hands both an empty table where the class stands.
fn class_table_seed_type(db: &DbIndex, typ: &LuaType) -> Option<LuaType> {
    let LuaType::TableConst(range) = typ else {
        return None;
    };
    let class = db
        .get_member_index()
        .canonical_owner(LuaMemberOwner::Element(range.clone()))
        .get_type_id()?
        .clone();
    Some(LuaType::Ref(class))
}

fn incoming_is_the_declared_class_table(
    db: &DbIndex,
    declared: &LuaType,
    incoming: &LuaType,
) -> bool {
    let (LuaType::Def(class) | LuaType::Ref(class)) = declared else {
        return false;
    };
    let LuaType::TableConst(range) = incoming else {
        return false;
    };
    db.get_member_index()
        .canonical_owner(LuaMemberOwner::Element(range.clone()))
        .get_type_id()
        == Some(class)
}

/// Files a global path's members under the class its declaration is annotated
/// with.
///
/// `---@class oslib` on `os = {}` gives one table two names, and every reader
/// of the annotated type looks its members up on the class. Without this the
/// path's members and the class's are two disjoint sets, and the workspace
/// precedence between two files writing the same key (annotations over the std
/// stub) never gets to apply.
fn bind_global_path_class(db: &mut DbIndex, type_owner: &LuaTypeOwner) -> Option<()> {
    // Only a `Def` names the class's own table: `Glide.Fuel = Fuel` assigns
    // the `---@class Fuel` table itself, so the path and the class are two
    // names for one table and the members must follow the class. A `Ref`
    // (`wep = ply:GetActiveWeapon()` holding `Weapon`) names an *instance*
    // the variable happens to hold — treating it as a class path would pin
    // every `wep.k` write to whichever class the inference order picked.
    let class = match db.get_type_index().get_type_cache(type_owner)?.as_type() {
        LuaType::Def(id) => id.clone(),
        _ => return None,
    };
    let (path, file_id) = match type_owner {
        LuaTypeOwner::Decl(decl_id) => {
            let decl = db.get_decl_index().get_decl(decl_id)?;
            if !decl.is_global() {
                return None;
            }
            (crate::GlobalId::new(decl.get_name()), decl_id.file_id)
        }
        LuaTypeOwner::Member(member_id) => {
            let member = db.get_member_index().get_member(member_id)?;
            (member.get_global_id()?.clone(), member_id.file_id)
        }
        _ => return None,
    };
    db.get_member_index_mut()
        .set_global_path_class(path, class, file_id);
    Some(())
}

/// A declaration written more than once holds a primitive over its lifetime,
/// not whichever literal one write happened to carry.
pub(crate) fn widen_mutable_decl_literal(
    db: &DbIndex,
    type_owner: &LuaTypeOwner,
    type_cache: LuaTypeCache,
) -> LuaTypeCache {
    if !type_cache.is_infer() {
        return type_cache;
    }
    let LuaTypeOwner::Decl(decl_id) = type_owner else {
        return type_cache;
    };
    if !db
        .get_reference_index()
        .get_decl_references(&decl_id.file_id, decl_id)
        .is_some_and(|decl_ref| decl_ref.mutable)
    {
        return type_cache;
    }
    match type_cache.as_type() {
        LuaType::IntegerConst(_) => LuaTypeCache::InferType(LuaType::Integer),
        LuaType::StringConst(_) => LuaTypeCache::InferType(LuaType::String),
        LuaType::BooleanConst(_) => LuaTypeCache::InferType(LuaType::Boolean),
        LuaType::FloatConst(_) => LuaTypeCache::InferType(LuaType::Number),
        _ => type_cache,
    }
}

pub(crate) fn mutable_local_name_read_decl(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
) -> Option<LuaDeclId> {
    let LuaExpr::NameExpr(name_expr) = expr else {
        return None;
    };
    let name = name_expr.get_name_text()?;
    let decl_id = db
        .get_decl_index()
        .get_decl_tree(&file_id)?
        .find_local_decl(&name, name_expr.get_position())?
        .get_id();
    db.get_reference_index()
        .get_decl_references(&file_id, &decl_id)
        .is_some_and(|references| references.mutable)
        .then_some(decl_id)
}

pub(crate) fn widen_mutable_local_name_copy(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
    typ: LuaType,
) -> LuaType {
    let Some(decl_id) = mutable_local_name_read_decl(db, file_id, expr) else {
        return typ;
    };
    widen_mutable_decl_literal(
        db,
        &LuaTypeOwner::Decl(decl_id),
        LuaTypeCache::InferType(typ),
    )
    .as_type()
    .clone()
}

/// Where a write to a declaration came from, for [`bind_decl_write`].
#[derive(Debug, Clone, Copy)]
pub struct DeclWrite {
    /// Source position of the writing statement.
    pub position: TextSize,
    /// Whether the right-hand side is one whose answer can still improve — a
    /// call or index read, or an operator over one. Only those may fill in a
    /// declaration that nothing has determined yet.
    pub may_improve_after_resolve: bool,
    /// Whether the right-hand side reads out of the declaration it writes to
    /// (`width = bit.bor(width:byte(1), ...)`). Such a write derives its type
    /// from the slot it is about to fill, so it must not fill it.
    pub reads_out_of_decl: bool,
    /// Whether the right-hand side is `<this decl> or <default>`, the one body
    /// write that refines a parameter instead of replacing it.
    pub fills_own_default: bool,
    /// Whether this write is one the file walk would let replace an
    /// uninformative cache: an initializer whose answer can still improve, or
    /// an assignment that reads through a call or index — the boundary
    /// `should_retry_narrowing_decl_assignment` enforces. Used to replay the
    /// acceptance rule a competing write would have faced, not to route this
    /// one.
    pub may_narrow_uninformative: bool,
    /// Whether this write is the declaration's own initializer arriving from
    /// the unresolve pass, which is the only route allowed to displace an
    /// uninformative cache through [`bind_resolved_type`].
    pub resolved_initializer: bool,
}

/// Binds a decl type written by the statement at `write.position`.
///
/// An empty decl slot otherwise goes to whichever write reaches it first, and a
/// write whose right-hand side could not be inferred during the file walk
/// reaches it late — so the decl's type depended on which callees the batch had
/// already resolved rather than on the source. Ordering the claim by source
/// position makes both arrival orders agree on the same answer: the earliest
/// writer owns the decl, except that a write which determined nothing never
/// takes the slot back from a later one that did.
pub fn bind_decl_write(
    db: &mut DbIndex,
    decl_id: LuaDeclId,
    type_cache: LuaTypeCache,
    write: DeclWrite,
    read_fallback: bool,
) -> Option<()> {
    let DeclWrite {
        position,
        may_improve_after_resolve,
        reads_out_of_decl,
        may_narrow_uninformative,
        resolved_initializer,
        fills_own_default,
    } = write;
    let type_owner = LuaTypeOwner::Decl(decl_id);
    if read_fallback
        && is_informative_type(type_cache.as_type())
        && db
            .get_type_index_mut()
            .preserve_contextual_fallback(type_owner.clone(), type_cache.clone())
    {
        return Some(());
    }
    let fallback = |db: &mut DbIndex, type_cache| {
        if resolved_initializer {
            bind_resolved_type(db, type_owner.clone(), type_cache)
        } else {
            bind_type(db, type_owner.clone(), type_cache)
        }
    };
    // A parameter's type is its declared or call-site-inferred type; the writes
    // in the body narrow it for flow analysis, they do not own it. Only a local
    // has a "first writer" to order.
    if db
        .get_decl_index()
        .get_decl(&decl_id)
        .is_none_or(|decl| decl.is_param())
    {
        // A default fill goes through the resolved path, so
        // `gender = gender or GENDER_MALE` gives the same answer whether it was
        // inferred during the walk — seeding the slot outright — or deferred
        // until after the unresolve pass parked `unknown` there. Which of those
        // happens depends on whether the file defining `GENDER_MALE` had been
        // walked yet, which is a property of the batch, not of the source.
        //
        // Only a default fill: a reassignment to something else — splitting a
        // string parameter into a list, say — states what the parameter becomes
        // further down one branch, not what it was passed.
        //
        // Anything else is not the parameter's type: binding it would make a
        // read before the write (`local copy = arg; arg = { copy }`) see the
        // write's value, and through it its own.
        if fills_own_default {
            let widened = widen_mutable_decl_literal(db, &type_owner, type_cache);
            return bind_resolved_type(db, type_owner, widened);
        }
        return Some(());
    }
    // Every write of a local produces its slot, whether its value lands or
    // not, so the local's writers run as one group on every run rather than
    // only those whose value the slot took last time.
    derivation::note_write(|| derivation::FactKey::type_cache(&type_owner));
    // Only a local's own initializer claims its empty slot: a later write that
    // reached it first would hold it just until the initializer answered.
    if db.get_type_index().get_type_cache(&type_owner).is_none()
        && db
            .get_decl_index()
            .get_decl(&decl_id)
            .and_then(|decl| decl.get_value_syntax_id())
            .is_some_and(|initializer| initializer.get_range().start() < position)
    {
        return Some(());
    }
    // A local assigned after its declaration holds whatever it is assigned, so
    // no single write's literal is its type, whichever route the write takes.
    let type_cache = widen_mutable_decl_literal(db, &type_owner, type_cache);
    let seeded = type_cache.clone();
    // A contextual fallback holds the slot only until something is assigned:
    // the pass that published it derives it again from what the slot holds.
    let contextual = db.get_type_index().holds_contextual_fallback(&type_owner);
    let seeds = match db.get_type_index().get_type_cache(&type_owner) {
        None => true,
        Some(_) if contextual => true,
        Some(existing) => {
            let both_inferred = existing.is_infer() && type_cache.is_infer();
            let comparable = both_inferred && !reads_out_of_decl;
            // `any` is the one answer neither `bind_type` nor
            // `bind_resolved_type` will trade in either direction, so between
            // two ordered writes it is ranked rather than positioned: whichever
            // determined something takes the slot, and the winner is then a
            // function of the write set instead of which one resolved first. A
            // union with an `any` arm ranks as `any`: it determines no more, and
            // a loop over a table holding an `any` element binds one. The
            // other bottoms are left alone — `unknown` on a declaration is what
            // lets a use narrow it, not a give-up to be overwritten.
            let outranks_any = comparable
                && is_informative_type(seeded.as_type())
                && has_any_arm(existing.as_type());
            let outranked_by_any = comparable
                && has_any_arm(seeded.as_type())
                && is_informative_type(existing.as_type());
            if outranks_any {
                true
            } else if outranked_by_any {
                false
            } else if comparable
                && may_improve_after_resolve
                && is_informative_type(seeded.as_type())
                && is_undetermined_type(existing.as_type())
            {
                // The slot holds an inferred give-up answer and this write
                // determined something from a right-hand side the walk already
                // treats as improvable (`should_retry_uninformative_initializer`).
                // Applying that here too keeps the answer the same whether the
                // write was committed during the walk or deferred to this pass.
                true
            } else {
                match db.get_type_index().decl_write_claim(&decl_id) {
                    // Nothing else has taken the slot by source position, so
                    // whatever is in it was not put there by an ordered write.
                    None => false,
                    Some((claimed, claim_may_narrow)) => {
                        position < claimed
                            && !claiming_write_would_have_won(
                                &type_owner,
                                &seeded,
                                existing,
                                claim_may_narrow,
                            )
                    }
                }
            }
        }
    };
    if !seeds {
        // A later write that holds everything the slot holds and more widens
        // the local to every value it is assigned.
        if let Some(existing) = db.get_type_index().get_type_cache(&type_owner)
            && existing.is_infer()
            && type_cache.is_infer()
            && is_informative_type(type_cache.as_type())
            && (union_widens_cached_type(type_cache.as_type(), existing.as_type())
                || settled_covers_cached_type(type_cache.as_type(), existing.as_type())
                || settled_extends_cached_classes(db, type_cache.as_type(), existing.as_type()))
            && type_cache.as_type() != existing.as_type()
        {
            db.get_type_index_mut()
                .force_bind_type(type_owner, type_cache);
            return Some(());
        }
        return fallback(db, type_cache);
    }
    db.get_type_index_mut()
        .record_decl_write_claim(decl_id, position, may_narrow_uninformative);
    seed_type_slot(db, type_owner, type_cache);
    Some(())
}

/// Whether `typ` is `any` or a union with an `any` arm.
fn has_any_arm(typ: &LuaType) -> bool {
    match typ {
        LuaType::Any => true,
        LuaType::Union(union) => union.types().any(has_any_arm),
        LuaType::MultiLineUnion(union) => {
            union.get_unions().iter().any(|(typ, _)| has_any_arm(typ))
        }
        _ => false,
    }
}

/// Replays the acceptance rule the slot's current holder would have faced had
/// this write reached the slot first, and reports whether it would still have
/// taken it.
///
/// The rule depends on how that write was committed: a call or index read whose
/// target is uninformative goes through the unresolve pass and
/// [`bind_resolved_type`], which displaces it; anything else goes through
/// [`bind_type`], which keeps a decl's whole-lifetime type unless the incoming
/// one supersedes it.
fn claiming_write_would_have_won(
    type_owner: &LuaTypeOwner,
    seeded: &LuaTypeCache,
    existing: &LuaTypeCache,
    claim_may_narrow: bool,
) -> bool {
    if claim_may_narrow && should_replace_uninformative_resolved_cache(seeded, existing) {
        return true;
    }
    should_replace_uninformative_inferred_cache(type_owner, seeded, existing)
}

/// Binds a type produced by the unresolve/resolution pass.
///
/// Resolved caches share the same uninformative inferred-type replacement test
/// as member inference, but do not inherit member-only or signature-specific
/// inferred write policy. If no resolved replacement applies, this falls back to
/// `bind_type` for the normal declaration merge behavior.
pub fn bind_resolved_type(
    db: &mut DbIndex,
    type_owner: LuaTypeOwner,
    type_cache: LuaTypeCache,
) -> Option<()> {
    if let Some(current_cache) = db.get_type_index().get_type_cache(&type_owner)
        && should_replace_uninformative_resolved_cache(current_cache, &type_cache)
    {
        db.get_type_index_mut()
            .force_bind_type(type_owner.clone(), type_cache);
        bind_global_path_class(db, &type_owner);
        return Some(());
    }

    bind_type(db, type_owner, type_cache)
}

fn should_replace_uninformative_resolved_cache(
    current_cache: &LuaTypeCache,
    new_cache: &LuaTypeCache,
) -> bool {
    should_replace_uninformative_infer_type_cache(current_cache, new_cache)
}

/// Whether a freshly inferred cache should displace what is already stored.
fn should_replace_uninformative_inferred_cache(
    type_owner: &LuaTypeOwner,
    current_cache: &LuaTypeCache,
    new_cache: &LuaTypeCache,
) -> bool {
    if should_inferred_signature_replace_uninformative_cache(current_cache, new_cache) {
        return true;
    }

    // `nil` and `never` sit at the bottom of the type lattice: they record
    // that no value was found, not that any value is allowed. A concrete
    // inferred type is strictly more precise, so it has to win regardless of
    // which round produced it — a local that an early round saw only as `nil`
    // must not stay `nil` once the assignment that gives it a table has been
    // analysed.
    if new_cache.supersedes(current_cache) {
        return true;
    }

    match type_owner {
        LuaTypeOwner::Member(_) => {}
        // A decl's cache is its whole-lifetime type; narrowing it to one
        // assignment's type is flow analysis' job, not the cache's. So only
        // a *placeholder* may be displaced here, and a bare `any`/`unknown`
        // is not treated as one: several inference paths deliberately park
        // a decl at `any`/`unknown` and expect it to survive a later,
        // narrower assignment (pinned by
        // `test_flow_merge_keeps_inferred_any_over_specific_non_table_assignment`,
        // `stabilized_local_respects_assignment_regions` and
        // `bind_type_keeps_uninformative_decl_cache_for_non_signature_inference`).
        LuaTypeOwner::Decl(_) => {
            if matches!(current_cache.as_type(), LuaType::Any | LuaType::Unknown) {
                return false;
            }
        }
        LuaTypeOwner::SyntaxId(_) => return false,
    }

    should_replace_uninformative_infer_type_cache(current_cache, new_cache)
}

fn should_replace_uninformative_infer_type_cache(
    current_cache: &LuaTypeCache,
    new_cache: &LuaTypeCache,
) -> bool {
    let LuaTypeCache::InferType(current_type) = current_cache else {
        return false;
    };
    let LuaTypeCache::InferType(new_type) = new_cache else {
        return false;
    };

    !is_informative_type(current_type) && is_informative_type(new_type)
}

fn should_inferred_signature_replace_uninformative_cache(
    current_cache: &LuaTypeCache,
    new_cache: &LuaTypeCache,
) -> bool {
    matches!(new_cache, LuaTypeCache::InferType(LuaType::Signature(_)))
        && match current_cache {
            LuaTypeCache::DocType(LuaType::DocFunction(func)) => {
                matches!(func.get_ret(), LuaType::Any | LuaType::Unknown)
            }
            LuaTypeCache::InferType(typ) => typ.is_any() || typ.is_unknown(),
            _ => false,
        }
}

fn merge_def_type(db: &mut DbIndex, decl_type: LuaType, expr_type: LuaType, merge_level: i32) {
    if merge_level > 1 {
        return;
    }

    if let LuaType::Def(def) = &decl_type {
        match &expr_type {
            LuaType::TableConst(in_filed_range) => {
                merge_def_type_with_table(db, def.clone(), in_filed_range.clone());
            }
            LuaType::Instance(instance) => {
                let base_ref = instance.get_base();
                merge_def_type(db, base_ref.clone(), expr_type, merge_level + 1);
            }
            _ => {}
        }
    }
}

fn merge_def_type_with_table(
    db: &mut DbIndex,
    def_id: LuaTypeDeclId,
    table_range: InFiled<TextRange>,
) -> Option<()> {
    let expr_member_owner = LuaMemberOwner::Element(table_range.clone());
    let member_index = db.get_member_index();
    let expr_member_ids = member_index
        .get_members(&expr_member_owner)?
        .iter()
        .map(|member| member.get_id())
        .collect::<Vec<_>>();
    let def_owner = LuaMemberOwner::Type(def_id);
    for table_member_id in expr_member_ids.clone() {
        add_member(db, def_owner.clone(), table_member_id);
    }
    // A literal that initialises a global path keeps its members following the
    // path's `---@class` flips even though they now also live on the def. The
    // homing note may have dropped that evidence when the def is not the
    // path's current canonical owner, so re-stamp here.
    if let Some(path) = db.get_member_index().definition_site_path(&table_range) {
        db.get_member_index_mut()
            .stamp_path_provenance_if_absent(expr_member_ids, &path);
    }

    Some(())
}

pub fn add_member(db: &mut DbIndex, owner: LuaMemberOwner, member_id: LuaMemberId) -> Option<()> {
    db.get_member_index_mut()
        .set_member_owner(owner.clone(), member_id.file_id, member_id);
    db.get_member_index_mut()
        .add_member_to_owner(owner.clone(), member_id);

    Some(())
}

/// Whether the re-derived type is a union that already contains everything the
/// cached one holds, plus more.
///
/// The cache then holds a subset snapshot taken before the other arms were
/// visible, so replacing it widens to the settled answer instead of guessing a
/// different one. A cached union is as much a subset snapshot as a cached single
/// arm is: both are decided by which contributors happened to be indexed first.
pub(crate) fn union_widens_cached_type(inferred: &LuaType, current: &LuaType) -> bool {
    let LuaType::Union(inferred_union) = inferred else {
        return false;
    };
    let inferred_arms = known_arms(inferred_union);
    // A cached arm is covered when the settled union holds it verbatim or holds
    // the primitive it widens to — `number` covers a cached `integer` the same
    // way it covers a cached `5`.
    let covered = |cached: &LuaType| {
        inferred_arms
            .iter()
            .any(|arm| arm == cached || crate::db_index::widens_primitive(arm, cached))
    };
    match current {
        LuaType::Union(current_union) => {
            let current_arms = known_arms(current_union);
            (current_arms.len() < inferred_arms.len()
                || (current_arms.len() == inferred_arms.len()
                    && current_union.types().count() < inferred_union.types().count()))
                && current_arms.iter().all(covered)
        }
        current => covered(current),
    }
}

/// Whether the settled answer is the cached one with more of the writer set
/// folded in: every arm the cache holds is either an arm of the settled answer
/// or a literal that one of its arms widens to.
///
/// [`union_widens_cached_type`] and [`settled_widens_cached_literals`] each
/// cover one shape of this; a sibling merge produces both at once, `"a"|"b"`
/// against `string|number` when a computed-key writer joins widened literal
/// entries. A `nil` arm is covered only by a `nil` arm, so the collapse never
/// drops one.
pub(crate) fn settled_covers_cached_type(inferred: &LuaType, current: &LuaType) -> bool {
    fn arms(typ: &LuaType) -> Vec<LuaType> {
        match typ {
            LuaType::Union(union) => known_arms(union),
            other => vec![other.clone()],
        }
    }
    let inferred_arms = arms(inferred);
    let current_arms = arms(current);
    !current_arms.is_empty()
        && current_arms.iter().all(|cached| {
            inferred_arms.iter().any(|settled| {
                settled == cached || crate::db_index::widens_primitive(settled, cached)
            })
        })
}

/// Whether the settled answer holds everything the cache holds once a class
/// instance arm counts as held by a class it extends: `NULL` against
/// `Entity|Foo`. A
/// cache of subclasses is as much a subset snapshot as a cache of fewer arms,
/// and a rule that took the answer for one and not the other would accept
/// whichever the writers produced first.
pub(crate) fn settled_extends_cached_classes(
    db: &DbIndex,
    inferred: &LuaType,
    current: &LuaType,
) -> bool {
    fn arms(typ: &LuaType) -> Vec<LuaType> {
        match typ {
            LuaType::Union(union) => known_arms(union),
            other => vec![other.clone()],
        }
    }
    fn instance_class(typ: &LuaType) -> Option<&LuaTypeDeclId> {
        match typ {
            LuaType::Ref(id) => Some(id),
            _ => None,
        }
    }
    let inferred_arms = arms(inferred);
    let current_arms = arms(current);
    !current_arms.is_empty()
        && current_arms.iter().all(|cached| {
            inferred_arms.iter().any(|settled| {
                settled == cached
                    || crate::db_index::widens_primitive(settled, cached)
                    || instance_class(settled)
                        .zip(instance_class(cached))
                        .is_some_and(|(settled, cached)| {
                            crate::semantic::is_sub_type_of(db, cached, settled)
                        })
            })
        })
}

/// The union arms that carry information. An `unknown` arm stands for a type
/// that has not settled yet, so it can neither widen a cache nor block one.
pub(crate) fn known_arms(union: &LuaUnionType) -> Vec<LuaType> {
    union
        .types()
        .filter(|arm| !matches!(arm, LuaType::Unknown))
        .cloned()
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FileId, LuaDecl, LuaDeclExtra, LuaMemberId, LuaSignatureId, VirtualWorkspace};
    use glua_parser::{LuaAstNode, LuaClosureExpr, LuaSyntaxId, LuaSyntaxKind};

    fn owner() -> LuaTypeOwner {
        let decl = LuaDecl::new(
            "cache_owner",
            FileId::new(1),
            TextRange::new(0.into(), 11.into()),
            LuaDeclExtra::Global {
                kind: LuaSyntaxKind::NameExpr.into(),
            },
            None,
        );
        LuaTypeOwner::Decl(decl.get_id())
    }

    fn member_owner() -> LuaTypeOwner {
        let range = TextRange::new(0.into(), 1.into());
        LuaTypeOwner::Member(LuaMemberId::new(
            LuaSyntaxId::new(LuaSyntaxKind::IndexExpr.into(), range),
            FileId::new(1),
        ))
    }

    fn signature_type() -> LuaType {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def("local function f() end");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let closure = semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .next()
            .expect("expected closure");

        LuaType::Signature(LuaSignatureId::from_closure(file_id, &closure))
    }

    #[test]
    fn write_type_cache_respects_insert_only_and_force_overwrite_modes() {
        let mut db = DbIndex::new();
        let owner = owner();

        write_type_cache(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::String),
            TypeCacheWriteMode::InsertOnly,
        );
        write_type_cache(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Integer),
            TypeCacheWriteMode::InsertOnly,
        );
        assert!(matches!(
            db.get_type_index().get_type_cache(&owner),
            Some(LuaTypeCache::InferType(LuaType::String))
        ));

        write_type_cache(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Integer),
            TypeCacheWriteMode::ForceOverwrite,
        );
        assert!(matches!(
            db.get_type_index().get_type_cache(&owner),
            Some(LuaTypeCache::InferType(LuaType::Integer))
        ));
    }

    /// A loop variable over a table with an `any` element, reassigned a string
    /// in the body, holds the string whichever of the two writes reaches the
    /// slot first.
    #[test]
    fn union_with_an_any_arm_ranks_as_any_against_a_later_assignment() {
        let loop_element = LuaType::Union(
            crate::LuaUnionType::from_vec(vec![
                LuaType::StringConst(smol_str::SmolStr::new("a.mp3").into()),
                LuaType::Any,
            ])
            .into(),
        );
        for loop_write_first in [true, false] {
            let mut ws = VirtualWorkspace::new();
            let file_id = ws.def(
                "local snd
snd = string.sub('x', 1)
",
            );
            let db = ws.get_db_mut();
            let decl_id = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("decl tree")
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == "snd")
                .map(|decl| decl.get_id())
                .expect("snd decl");
            let owner = LuaTypeOwner::Decl(decl_id);
            db.get_type_index_mut().reset_type_cache(&owner);
            let loop_write = |db: &mut DbIndex| {
                write_type_cache(
                    db,
                    owner.clone(),
                    LuaTypeCache::InferType(loop_element.clone()),
                    TypeCacheWriteMode::InsertOnly,
                );
            };
            let assignment = |db: &mut DbIndex| {
                bind_decl_write(
                    db,
                    decl_id,
                    LuaTypeCache::InferType(LuaType::String),
                    DeclWrite {
                        position: 20.into(),
                        may_improve_after_resolve: true,
                        reads_out_of_decl: false,
                        fills_own_default: false,
                        may_narrow_uninformative: true,
                        resolved_initializer: false,
                    },
                    false,
                );
            };
            if loop_write_first {
                loop_write(db);
                assignment(db);
            } else {
                assignment(db);
                loop_write(db);
            }
            assert_eq!(
                db.get_type_index()
                    .get_type_cache(&owner)
                    .map(|cache| cache.as_type().clone()),
                Some(LuaType::String),
                "loop write first: {loop_write_first}"
            );
        }
    }

    #[test]
    fn bind_resolved_type_replaces_uninformative_resolved_cache() {
        let mut db = DbIndex::new();
        let owner = owner();

        write_type_cache(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Unknown),
            TypeCacheWriteMode::InsertOnly,
        );
        bind_resolved_type(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::String),
        );

        assert!(matches!(
            db.get_type_index().get_type_cache(&owner),
            Some(LuaTypeCache::InferType(LuaType::String))
        ));
    }

    #[test]
    fn bind_type_replaces_uninformative_member_cache() {
        let mut db = DbIndex::new();
        let owner = member_owner();

        write_type_cache(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Nil),
            TypeCacheWriteMode::InsertOnly,
        );
        bind_type(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Integer),
        );

        assert!(matches!(
            db.get_type_index().get_type_cache(&owner),
            Some(LuaTypeCache::InferType(LuaType::Integer))
        ));
    }

    #[test]
    fn bind_type_keeps_uninformative_decl_cache_for_non_signature_inference() {
        let mut db = DbIndex::new();
        let owner = owner();

        write_type_cache(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Unknown),
            TypeCacheWriteMode::InsertOnly,
        );
        bind_type(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Integer),
        );

        assert!(matches!(
            db.get_type_index().get_type_cache(&owner),
            Some(LuaTypeCache::InferType(LuaType::Unknown))
        ));
    }

    #[test]
    fn bind_type_replaces_uninformative_decl_cache_for_signature_inference() {
        let mut db = DbIndex::new();
        let owner = owner();
        let signature_type = signature_type();

        write_type_cache(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(LuaType::Unknown),
            TypeCacheWriteMode::InsertOnly,
        );
        bind_type(
            &mut db,
            owner.clone(),
            LuaTypeCache::InferType(signature_type),
        );

        assert!(matches!(
            db.get_type_index().get_type_cache(&owner),
            Some(LuaTypeCache::InferType(LuaType::Signature(_)))
        ));
    }
}
