use std::hash::{Hash, Hasher};
use std::sync::LazyLock;

use glua_parser::{
    LuaAstNode, LuaExpr, LuaForRangeStat, LuaIndexExpr, LuaIndexKey, LuaLiteralToken, LuaSyntaxId,
    LuaSyntaxKind, LuaTableField, NumberResult,
};
use internment::ArcIntern;
use rowan::{TextRange, TextSize};
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;

use super::lua_member_feature::LuaMemberFeature;
use crate::{
    DbIndex, FileId, FileRemap, GlobalId, InferFailReason, LuaInferCache, LuaType,
    db_index::{intern_smol_str, r#type::carry_type},
    infer_expr,
    semantic::floors_unsettled,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LuaMemberSyntaxFlags(u8);

impl LuaMemberSyntaxFlags {
    const KEY_WRITTEN_LITERALLY: u8 = 1 << 0;
    const IN_FOR_RANGE_INDEX_WRITE: u8 = 1 << 1;
    const LOADER_DEFAULT: u8 = 1 << 2;
    const KEY_UNTYPED: u8 = 1 << 3;

    pub const DEFAULT: Self = Self(Self::KEY_WRITTEN_LITERALLY);

    pub fn from_index_expr(index_expr: &LuaIndexExpr) -> Self {
        let mut bits = 0u8;
        if index_key_is_written_literally(index_expr.get_index_key().as_ref()) {
            bits |= Self::KEY_WRITTEN_LITERALLY;
        }
        if index_expr.ancestors::<LuaForRangeStat>().next().is_some() {
            bits |= Self::IN_FOR_RANGE_INDEX_WRITE;
        }
        Self(bits)
    }

    pub fn from_table_field(field: &LuaTableField) -> Self {
        let mut bits = 0u8;
        if index_key_is_written_literally(field.get_field_key().as_ref()) {
            bits |= Self::KEY_WRITTEN_LITERALLY;
        }
        Self(bits)
    }

    pub fn key_written_literally(self) -> bool {
        self.0 & Self::KEY_WRITTEN_LITERALLY != 0
    }

    pub fn in_for_range_index_write(self) -> bool {
        self.0 & Self::IN_FOR_RANGE_INDEX_WRITE != 0
    }
}

fn index_key_is_written_literally(key: Option<&LuaIndexKey>) -> bool {
    match key {
        Some(LuaIndexKey::Name(_) | LuaIndexKey::String(_)) => true,
        Some(LuaIndexKey::Expr(LuaExpr::LiteralExpr(literal))) => {
            matches!(literal.get_literal(), Some(LuaLiteralToken::String(_)))
        }
        _ => false,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct LuaMember {
    member_id: LuaMemberId,
    key: LuaMemberKey,
    feature: LuaMemberFeature,
    syntax_flags: LuaMemberSyntaxFlags,
    global_id: Option<GlobalId>,
}

const _: () = assert!(std::mem::size_of::<LuaMember>() == 48);

impl LuaMember {
    pub fn new(
        member_id: LuaMemberId,
        key: LuaMemberKey,
        decl_feature: LuaMemberFeature,
        global_path: Option<GlobalId>,
    ) -> Self {
        Self {
            member_id,
            key,
            feature: decl_feature,
            syntax_flags: LuaMemberSyntaxFlags::DEFAULT,
            global_id: global_path,
        }
    }

    pub fn with_syntax_flags(mut self, syntax_flags: LuaMemberSyntaxFlags) -> Self {
        self.syntax_flags = syntax_flags;
        self
    }

    /// Whether this assignment describes a scoped loader prototype's
    /// default, not every initialized instance's value.
    pub fn is_loader_default(&self) -> bool {
        self.syntax_flags.0 & LuaMemberSyntaxFlags::LOADER_DEFAULT != 0
    }

    pub(crate) fn set_loader_default(&mut self, is_default: bool) {
        if is_default {
            self.syntax_flags.0 |= LuaMemberSyntaxFlags::LOADER_DEFAULT;
        } else {
            self.syntax_flags.0 &= !LuaMemberSyntaxFlags::LOADER_DEFAULT;
        }
    }

    /// Whether the key expression has no type yet, so that the member stands
    /// under `unknown` until it has.
    pub(crate) fn is_key_untyped(&self) -> bool {
        self.syntax_flags.0 & LuaMemberSyntaxFlags::KEY_UNTYPED != 0
    }

    pub(crate) fn set_key_untyped(&mut self, is_untyped: bool) {
        if is_untyped {
            self.syntax_flags.0 |= LuaMemberSyntaxFlags::KEY_UNTYPED;
        } else {
            self.syntax_flags.0 &= !LuaMemberSyntaxFlags::KEY_UNTYPED;
        }
    }

    pub fn get_syntax_flags(&self) -> LuaMemberSyntaxFlags {
        self.syntax_flags
    }

    pub fn key_written_literally(&self) -> bool {
        self.syntax_flags.key_written_literally()
    }

    pub fn in_for_range_index_write(&self) -> bool {
        self.syntax_flags.in_for_range_index_write()
    }

    pub fn get_key(&self) -> &LuaMemberKey {
        &self.key
    }

    /// Only [`crate::LuaMemberIndex::rekey_member`] may call this: every key
    /// map has to move with the member, or a later removal reads the new key
    /// back and leaves the old slot behind.
    pub(crate) fn set_key(&mut self, key: LuaMemberKey) {
        self.key = key;
    }

    /// The member with its place and every position its key names moved, if all
    /// of them stand.
    pub(super) fn carried(self, remap: &FileRemap) -> Option<Self> {
        Some(Self {
            member_id: remap.carry_written_member(self.member_id)?,
            key: match self.key {
                LuaMemberKey::ExprType(typ) => {
                    LuaMemberKey::ExprType(Box::new(carry_type(*typ, remap)?))
                }
                key => key,
            },
            ..self
        })
    }

    pub fn get_file_id(&self) -> FileId {
        self.member_id.file_id
    }

    pub fn get_range(&self) -> TextRange {
        self.member_id.get_syntax_id().get_range()
    }

    pub fn get_sort_key(&self) -> u64 {
        let file_id = self.member_id.file_id.id;
        let pos = u32::from(self.member_id.get_position());
        (file_id as u64) << 32 | pos as u64
    }

    pub fn get_syntax_id(&self) -> LuaSyntaxId {
        self.member_id.get_syntax_id()
    }

    pub fn get_id(&self) -> LuaMemberId {
        self.member_id
    }

    pub fn is_field(&self) -> bool {
        LuaSyntaxKind::DocTagField == self.member_id.get_syntax_id().get_kind()
    }

    pub fn get_feature(&self) -> LuaMemberFeature {
        self.feature
    }

    pub fn get_global_id(&self) -> Option<&GlobalId> {
        self.global_id.as_ref()
    }

    /// Whether this member exists because something assigned to it (`v.X = 1`),
    /// rather than because a declaration named it.
    ///
    /// An assignment adds a field to a value; only a declaration states what the
    /// type requires of one. Checkers that ask "must a literal supply this?"
    /// have to tell the two apart.
    pub fn is_assignment_define(&self) -> bool {
        self.feature == LuaMemberFeature::FileDefine
            && self.member_id.get_syntax_id().get_kind() == LuaSyntaxKind::IndexExpr
    }
}

#[derive(Debug, Eq, PartialEq, Clone, Copy, Serialize, Deserialize)]
pub struct LuaMemberId {
    pub file_id: FileId,
    start: u32,
    end: u32,
    kind_raw: u16,
    /// Tells apart the members one node makes, such as the accessors of one generator
    /// call; 0 for the member a node declares.
    slot: u16,
}

const _: () = assert!(std::mem::size_of::<LuaMemberId>() == 16);

impl LuaMemberId {
    pub fn new(id: LuaSyntaxId, file_id: FileId) -> Self {
        Self::new_in_slot(id, file_id, 0)
    }

    pub fn new_in_slot(id: LuaSyntaxId, file_id: FileId, slot: u32) -> Self {
        let range = id.get_range();
        Self {
            file_id,
            start: u32::from(range.start()),
            end: u32::from(range.end()),
            kind_raw: id.raw_kind().get_raw(),
            slot: u16::try_from(slot).expect("member slot fits in u16"),
        }
    }

    #[inline]
    pub fn get_slot(&self) -> u32 {
        u32::from(self.slot)
    }

    #[inline]
    pub fn get_syntax_id(&self) -> LuaSyntaxId {
        LuaSyntaxId::new(
            glua_parser::LuaKind::from_raw(self.kind_raw),
            TextRange::new(TextSize::new(self.start), TextSize::new(self.end)),
        )
    }

    #[inline]
    pub fn get_position(&self) -> TextSize {
        TextSize::new(self.start)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LuaMemberKey {
    None,
    Integer(i64),
    Name(ArcIntern<SmolStr>),
    ExprType(Box<LuaType>),
}

const _: () = assert!(std::mem::size_of::<LuaMemberKey>() == 16);

impl Hash for LuaMemberKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::None => {}
            Self::Integer(value) => value.hash(state),
            Self::Name(name) => name.as_ref().hash(state),
            Self::ExprType(typ) => typ.hash(state),
        }
    }
}

impl LuaMemberKey {
    pub fn name(name: impl AsRef<str>) -> Self {
        Self::Name(intern_smol_str(name.as_ref()))
    }

    /// The hot metatable lookup key is fixed. Clone its interned handle
    /// without reacquiring the intern map's shared write shard for each use.
    pub(crate) fn metatable_index() -> Self {
        static INDEX: LazyLock<LuaMemberKey> = LazyLock::new(|| LuaMemberKey::name("__index"));
        INDEX.clone()
    }

    pub fn from_index_key(
        db: &DbIndex,
        cache: &mut LuaInferCache,
        key: &LuaIndexKey,
    ) -> Result<Self, InferFailReason> {
        match key {
            LuaIndexKey::Name(name) => Ok(LuaMemberKey::name(name.get_name_text())),
            LuaIndexKey::String(str) => Ok(LuaMemberKey::name(str.get_value())),
            LuaIndexKey::Integer(i) => {
                if let NumberResult::Int(idx) = i.get_number_value() {
                    Ok(LuaMemberKey::Integer(idx))
                } else {
                    Err(InferFailReason::FieldNotFound)
                }
            }
            LuaIndexKey::Idx(idx) => Ok(LuaMemberKey::Integer(*idx as i64)),
            LuaIndexKey::Expr(expr) => {
                let expr_type = infer_expr(db, cache, expr.clone())?;
                Ok(Self::from_expr_type(expr_type))
            }
        }
    }

    pub fn from_index_key_or_unknown(
        db: &DbIndex,
        cache: &mut LuaInferCache,
        key: &LuaIndexKey,
    ) -> Result<Self, InferFailReason> {
        match key {
            LuaIndexKey::Expr(expr) => match infer_expr(db, cache, expr.clone()) {
                Ok(expr_type) => Ok(Self::from_expr_type(expr_type)),
                Err(reason) if reason.is_need_resolve() => {
                    Ok(LuaMemberKey::ExprType(Box::new(LuaType::Unknown)))
                }
                Err(reason) => Err(reason),
            },
            _ => Self::from_index_key(db, cache, key),
        }
    }

    /// Whether [`Self::from_index_key_or_unknown`] answers `unknown` for want
    /// of a type `key` may still get.
    pub(crate) fn is_index_key_untyped(
        db: &DbIndex,
        cache: &mut LuaInferCache,
        key: &LuaIndexKey,
    ) -> bool {
        let LuaIndexKey::Expr(expr) = key else {
            return false;
        };
        infer_expr(db, cache, expr.clone()).is_err_and(|reason| reason.is_need_resolve())
            && !floors_unsettled(db, cache)
    }

    pub(crate) fn from_expr_type(expr_type: LuaType) -> Self {
        match expr_type {
            LuaType::StringConst(s) | LuaType::DocStringConst(s) => LuaMemberKey::Name(s),
            LuaType::IntegerConst(i) => LuaMemberKey::Integer(i),
            LuaType::DocIntegerConst(i) => LuaMemberKey::Integer(i),
            _ => {
                // An uninformative key type carries nothing to discriminate
                // writers by -- `t[x] = v` where `x` reads `nil`, `any` or
                // `unknown` is the same dynamic slot whichever of those the
                // read happened to land on. Folding them all to `unknown`
                // keeps the member under one key instead of letting the
                // answer depend on how resolved the key expression was when
                // the write was indexed.
                if expr_type.contain_tpl() || !crate::db_index::is_informative_type(&expr_type) {
                    LuaMemberKey::ExprType(Box::new(LuaType::Unknown))
                } else {
                    LuaMemberKey::ExprType(Box::new(expr_type))
                }
            }
        }
    }

    /// Whether an index key is truly dynamic: a key expression that does not
    /// constant-fold to a `Name`/`Integer` member key and would therefore
    /// produce an `ExprType` key. `ExprType` keys alias *every* other dynamic
    /// access whose key infers to the same type — never a specific member —
    /// so member-identity-sensitive consumers (realm checks, subtype
    /// narrowing) must not draw evidence through them.
    pub fn index_key_is_dynamic(
        db: &DbIndex,
        cache: &mut LuaInferCache,
        key: &LuaIndexKey,
    ) -> bool {
        key.is_expr()
            && !matches!(
                Self::from_index_key(db, cache, key),
                Ok(LuaMemberKey::Name(_) | LuaMemberKey::Integer(_))
            )
    }

    pub fn is_none(&self) -> bool {
        matches!(self, LuaMemberKey::None)
    }

    pub fn is_name(&self) -> bool {
        matches!(self, LuaMemberKey::Name(_))
    }

    pub fn is_integer(&self) -> bool {
        matches!(self, LuaMemberKey::Integer(_))
    }

    pub fn is_expr(&self) -> bool {
        matches!(self, LuaMemberKey::ExprType(_))
    }

    pub fn get_name(&self) -> Option<&str> {
        match self {
            LuaMemberKey::Name(name) => Some(name.as_str()),
            _ => None,
        }
    }

    pub fn get_integer(&self) -> Option<i64> {
        match self {
            LuaMemberKey::Integer(i) => Some(*i),
            _ => None,
        }
    }

    pub fn to_path(&self) -> String {
        match self {
            LuaMemberKey::Name(name) => name.to_string(),
            LuaMemberKey::Integer(i) => {
                format!("[{}]", i)
            }
            LuaMemberKey::None => "".to_string(),
            LuaMemberKey::ExprType(_) => "".to_string(),
        }
    }
}

impl PartialOrd for LuaMemberKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for LuaMemberKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use LuaMemberKey::*;
        match (self, other) {
            (None, None) => std::cmp::Ordering::Equal,
            (None, _) => std::cmp::Ordering::Less,
            (_, None) => std::cmp::Ordering::Greater,
            (Integer(a), Integer(b)) => a.cmp(b),
            (Integer(_), _) => std::cmp::Ordering::Less,
            (_, Integer(_)) => std::cmp::Ordering::Greater,
            (Name(a), Name(b)) => a.as_str().cmp(b.as_str()),
            (Name(_), _) => std::cmp::Ordering::Less,
            (_, Name(_)) => std::cmp::Ordering::Greater,
            // Reporting `Equal` for two different computed keys made this a
            // partial order wearing `Ord`'s clothes: any sorted container keyed
            // on `LuaMemberKey` would collapse distinct entries, and any sort
            // over member keys was left at the mercy of the input order. Order
            // computed keys by the same content-derived key the union types use.
            (ExprType(a), ExprType(b)) => {
                crate::db_index::lua_type_sort_key(a).cmp(&crate::db_index::lua_type_sort_key(b))
            }
        }
    }
}

impl From<String> for LuaMemberKey {
    fn from(name: String) -> Self {
        LuaMemberKey::name(name)
    }
}

impl From<i64> for LuaMemberKey {
    fn from(i: i64) -> Self {
        LuaMemberKey::Integer(i)
    }
}

impl From<&str> for LuaMemberKey {
    fn from(name: &str) -> Self {
        LuaMemberKey::name(name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db_index::derivation::fingerprint_of;

    #[test]
    fn member_key_fingerprints_hash_variant_and_payload() {
        #[derive(Hash)]
        enum UninternedKey<'a> {
            None,
            Integer(i64),
            Name(&'a SmolStr),
            ExprType(&'a LuaType),
        }

        let name = SmolStr::new("a member name longer than an inline string");
        let typ = LuaType::Integer;
        for (key, uninterned) in [
            (LuaMemberKey::None, UninternedKey::None),
            (LuaMemberKey::Integer(42), UninternedKey::Integer(42)),
            (LuaMemberKey::name(name.clone()), UninternedKey::Name(&name)),
            (
                LuaMemberKey::ExprType(Box::new(typ.clone())),
                UninternedKey::ExprType(&typ),
            ),
        ] {
            assert_eq!(fingerprint_of(&key), fingerprint_of(&uninterned), "{key:?}");
        }

        let z = LuaMemberKey::name("z");
        let a = LuaMemberKey::name("a");
        assert!(a < z);
    }
}
