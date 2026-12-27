use std::hash::{Hash, Hasher};

use crate::FileId;
use crate::db_index::derivation::FilePosition;
use crate::{LuaMemberId, LuaSignatureId};
use glua_parser::{LuaAstNode, LuaKind, LuaSyntaxId, LuaSyntaxKind, LuaTableExpr};
use internment::ArcIntern;
use rowan::{TextRange, TextSize};
use smol_str::SmolStr;

use super::decl_id::LuaDeclId;

#[derive(Eq, PartialEq, Debug, Clone)]
pub struct LuaDecl {
    name: ArcIntern<SmolStr>,
    file_id: FileId,
    range: TextRange,
    initializer: Option<LuaDeclInitializer>,
    pub extra: LuaDeclExtra,
}

const _: () = assert!(std::mem::size_of::<LuaDecl>() <= 72);

impl Hash for LuaDecl {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.name.as_str().hash(state);
        self.file_id.hash(state);
        self.range.hash_in_file(self.file_id, state);
        let value_syntax_id = self.get_value_syntax_id();
        value_syntax_id.is_some().hash(state);
        if let Some(expr_id) = &value_syntax_id {
            expr_id.hash_in_file(self.file_id, state);
        }
        self.initializer.is_some().hash(state);
        if let Some(initializer) = &self.initializer {
            initializer.expr_id.hash_in_file(self.file_id, state);
            initializer.get_ret_idx().hash(state);
            initializer.is_computed_index_key().hash(state);
        }
        self.extra.hash(state);
    }
}

const RET_IDX_MASK: u32 = (1 << 30) - 1;
const COMPUTED_INDEX_SHIFT: u32 = 30;
const COMPUTED_INDEX_UNKNOWN: u32 = 0;
const COMPUTED_INDEX_FALSE: u32 = 1;
const COMPUTED_INDEX_TRUE: u32 = 2;

#[derive(Eq, PartialEq, Hash, Debug, Clone, Copy)]
pub struct LuaDeclInitializer {
    expr_id: LuaSyntaxId,
    /// Low 30 bits store `ret_idx`; top 2 bits cache whether `expr_id` is a
    /// computed index expression (0 = unknown, 1 = false, 2 = true).
    ret_idx: u32,
}

impl LuaDeclInitializer {
    pub fn new(expr_id: LuaSyntaxId, ret_idx: usize) -> Self {
        Self {
            expr_id,
            ret_idx: (ret_idx as u32) & RET_IDX_MASK,
        }
    }

    pub fn with_computed_index_key(expr_id: LuaSyntaxId, ret_idx: usize, computed: bool) -> Self {
        let tag = if computed {
            COMPUTED_INDEX_TRUE
        } else {
            COMPUTED_INDEX_FALSE
        };
        Self {
            expr_id,
            ret_idx: ((ret_idx as u32) & RET_IDX_MASK) | (tag << COMPUTED_INDEX_SHIFT),
        }
    }

    #[inline]
    pub fn get_expr_syntax_id(&self) -> LuaSyntaxId {
        self.expr_id
    }

    #[inline]
    pub fn get_ret_idx(&self) -> usize {
        (self.ret_idx & RET_IDX_MASK) as usize
    }

    #[inline]
    pub fn is_computed_index_key(&self) -> Option<bool> {
        match self.ret_idx >> COMPUTED_INDEX_SHIFT {
            COMPUTED_INDEX_FALSE => Some(false),
            COMPUTED_INDEX_TRUE => Some(true),
            COMPUTED_INDEX_UNKNOWN => None,
            _ => None,
        }
    }
}

#[derive(Eq, PartialEq, Hash, Debug, Clone)]
pub enum LuaDeclExtra {
    Local {
        kind: LuaKind,
        attrib: Option<LocalAttribute>,
    },
    Param {
        idx: usize,
        signature_id: LuaSignatureId,
        owner_member_id: Option<Box<LuaMemberId>>,
    },
    ImplicitSelf {
        kind: LuaKind,
    },
    Global {
        kind: LuaKind,
    },
    Module {
        kind: LuaKind,
        module_path: ArcIntern<SmolStr>,
    },
}

impl LuaDecl {
    pub fn new(
        name: &str,
        file_id: FileId,
        range: TextRange,
        extra: LuaDeclExtra,
        expr_id: Option<LuaSyntaxId>,
    ) -> Self {
        Self {
            name: crate::db_index::intern_smol_str(name),
            file_id,
            range,
            initializer: expr_id.map(|expr_id| LuaDeclInitializer::new(expr_id, 0)),
            extra,
        }
    }

    pub fn get_file_id(&self) -> FileId {
        self.file_id
    }

    pub fn get_id(&self) -> LuaDeclId {
        LuaDeclId::new(self.file_id, self.range.start())
    }

    pub fn get_name(&self) -> &str {
        self.name.as_str()
    }

    pub(crate) fn interned_name(&self) -> ArcIntern<SmolStr> {
        self.name.clone()
    }

    pub fn get_position(&self) -> TextSize {
        self.range.start()
    }

    pub fn get_range(&self) -> TextRange {
        self.range
    }

    pub fn get_syntax_id(&self) -> LuaSyntaxId {
        match self.extra {
            LuaDeclExtra::Local { kind, .. } => LuaSyntaxId::new(kind, self.range),
            LuaDeclExtra::Param { .. } => {
                LuaSyntaxId::new(LuaSyntaxKind::ParamName.into(), self.range)
            }
            LuaDeclExtra::ImplicitSelf { kind } => LuaSyntaxId::new(kind, self.range),
            LuaDeclExtra::Global { kind, .. } | LuaDeclExtra::Module { kind, .. } => {
                LuaSyntaxId::new(kind, self.range)
            }
        }
    }

    pub fn get_value_syntax_id(&self) -> Option<LuaSyntaxId> {
        self.initializer
            .filter(|init| init.get_ret_idx() == 0)
            .map(|init| init.expr_id)
    }

    pub fn get_initializer(&self) -> Option<LuaDeclInitializer> {
        self.initializer
    }

    pub fn has_initializer(&self) -> bool {
        self.initializer.is_some()
    }

    /// The table literal the declaration takes as its first value, if any.
    pub fn table_literal_initializer(&self) -> Option<LuaSyntaxId> {
        let initializer = self.initializer?;
        (initializer.get_ret_idx() == 0 && LuaTableExpr::can_cast(initializer.expr_id.get_kind()))
            .then_some(initializer.expr_id)
    }

    pub fn set_initializer(&mut self, initializer: Option<LuaDeclInitializer>) {
        self.initializer = initializer;
    }

    pub fn is_local(&self) -> bool {
        matches!(
            &self.extra,
            LuaDeclExtra::Local { .. }
                | LuaDeclExtra::Param { .. }
                | LuaDeclExtra::ImplicitSelf { .. }
        )
    }

    pub fn is_param(&self) -> bool {
        matches!(&self.extra, LuaDeclExtra::Param { .. })
    }

    pub fn is_global(&self) -> bool {
        matches!(&self.extra, LuaDeclExtra::Global { .. })
    }

    pub fn is_module_scoped(&self) -> bool {
        matches!(&self.extra, LuaDeclExtra::Module { .. })
    }

    pub fn get_module_path(&self) -> Option<&str> {
        match &self.extra {
            LuaDeclExtra::Module { module_path, .. } => Some(module_path.as_str()),
            _ => None,
        }
    }

    pub fn is_implicit_self(&self) -> bool {
        matches!(&self.extra, LuaDeclExtra::ImplicitSelf { .. })
    }

    /// Whether a macro call such as `DEFINE_BASECLASS("X")` declares this local at its arguments.
    pub fn is_macro_local(&self) -> bool {
        matches!(&self.extra, LuaDeclExtra::Local { kind, .. } if *kind == LuaSyntaxKind::CallArgList.into())
    }
}

#[derive(Eq, PartialEq, Hash, Debug, Clone)]
pub enum LocalAttribute {
    Const,
    Close,
    IterConst,
}
