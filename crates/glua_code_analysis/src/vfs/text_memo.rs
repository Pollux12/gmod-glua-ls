use glua_parser::{
    LuaAssignStat, LuaAstNode, LuaChunk, LuaClosureExpr, LuaFuncStat, LuaIndexExpr, LuaSyntaxTree,
    LuaTableField, LuaVarExpr, PathTrait,
};
use rowan::{TextRange, TextSize};
use rustc_hash::FxHashMap;
use smol_str::SmolStr;
use std::hash::Hash;
use std::sync::Mutex;

use super::{InFiled, statement_around};
use crate::LuaMemberId;
use crate::db_index::derivation::Fingerprint;

/// What was derived from a file's text alone, kept as long as the text and the
/// config it parses under are, so asking again needs no syntax tree.
#[derive(Debug, Default)]
pub(super) struct TextMemo {
    /// [`Vfs::statement_fingerprint`](super::Vfs::statement_fingerprint)s by
    /// the statement's range.
    pub(super) statements: Memo<TextRange, Fingerprint>,
    /// [`Vfs::closure_target`](super::Vfs::closure_target)s by the closure's
    /// position.
    pub(super) closure_targets: Memo<TextSize, Option<ClosureTarget>>,
    /// [`Vfs::field_definition_syntax`](super::Vfs::field_definition_syntax)es
    /// by the definition's range, with the statement each was read from.
    pub(super) field_definitions: Memo<TextRange, (Option<TextRange>, FieldDefinitionSyntax)>,
}

#[derive(Debug)]
pub(super) struct Memo<K, V>(Mutex<FxHashMap<K, V>>);

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Self(Mutex::default())
    }
}

impl<K: Copy + Eq + Hash, V: Clone> Memo<K, V> {
    /// `compute` runs off the lock: two threads may both run it, for the same
    /// value.
    pub(super) fn get_or_insert_with(&self, key: K, compute: impl FnOnce() -> V) -> V {
        if let Some(value) = self.0.lock().expect("text memo").get(&key) {
            return value.clone();
        }
        let value = compute();
        self.0.lock().expect("text memo").insert(key, value.clone());
        value
    }
}

/// What a function statement or an assignment binds a closure to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ClosureTarget {
    Name { name: SmolStr, range: TextRange },
    AccessPath(SmolStr),
}

impl ClosureTarget {
    pub(super) fn of(root: &LuaChunk, position: TextSize) -> Option<Self> {
        let closure = root
            .syntax()
            .token_at_offset(position)
            .right_biased()?
            .parent_ancestors()
            .filter_map(LuaClosureExpr::cast)
            .find(|closure| closure.get_position() == position)?;
        let var = match closure.get_parent::<LuaFuncStat>() {
            Some(func_stat) => func_stat.get_func_name()?,
            None => {
                let (mut vars, values) = closure
                    .get_parent::<LuaAssignStat>()?
                    .get_var_and_expr_list();
                let index = values
                    .iter()
                    .position(|value| value.get_position() == position)?;
                (index < vars.len()).then(|| vars.swap_remove(index))?
            }
        };
        Some(match var {
            LuaVarExpr::NameExpr(name) => Self::Name {
                name: name.get_name_text()?,
                range: name.get_range(),
            },
            LuaVarExpr::IndexExpr(index) => Self::AccessPath(index.get_access_path()?),
        })
    }
}

/// What the syntax around a dynamic field's definition says of it.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct FieldDefinitionSyntax {
    pub member_id: Option<LuaMemberId>,
    pub enclosing_assign_range: Option<TextRange>,
}

impl FieldDefinitionSyntax {
    /// The syntax at `definition`, with the innermost statement around it.
    pub(super) fn of(
        tree: &LuaSyntaxTree,
        definition: &InFiled<TextRange>,
    ) -> (Option<TextRange>, Self) {
        let InFiled {
            file_id,
            value: range,
        } = *definition;
        let statement = statement_around(tree, range).map(|statement| statement.text_range());
        let mut syntax = Self::default();
        let Some(token) = tree
            .get_red_root()
            .token_at_offset(range.start())
            .right_biased()
        else {
            return (statement, syntax);
        };
        for node in token.parent_ancestors() {
            if syntax.member_id.is_none() {
                // The range covers either the whole expression or field, or
                // only the key that names it.
                if let Some(index_expr) = LuaIndexExpr::cast(node.clone()) {
                    if index_expr.get_range() == range
                        || index_expr.get_index_key().and_then(|key| key.get_range()) == Some(range)
                    {
                        syntax.member_id =
                            Some(LuaMemberId::new(index_expr.get_syntax_id(), file_id));
                    }
                } else if let Some(field) = LuaTableField::cast(node.clone())
                    && (field.get_range() == range
                        || field.get_field_key().and_then(|key| key.get_range()) == Some(range))
                {
                    syntax.member_id = Some(LuaMemberId::new(field.get_syntax_id(), file_id));
                }
            }
            if syntax.enclosing_assign_range.is_none()
                && let Some(assign_stat) = LuaAssignStat::cast(node)
            {
                syntax.enclosing_assign_range = Some(assign_stat.get_range());
            }
            if syntax.member_id.is_some() && syntax.enclosing_assign_range.is_some() {
                break;
            }
        }
        (statement, syntax)
    }
}
