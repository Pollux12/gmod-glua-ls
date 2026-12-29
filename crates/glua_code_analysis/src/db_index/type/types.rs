use internment::ArcIntern;
use rowan::TextRange;
use smol_str::SmolStr;
use std::{
    collections::{BTreeMap, HashSet},
    hash::Hash,
    ops::Deref,
    sync::Arc,
};

use crate::{
    AsyncState, DbIndex, FileId, InFiled, LuaCallArgRole, LuaMember, LuaMemberOwner, SemanticModel,
    db_index::{LuaMemberKey, LuaSignatureId, r#type::type_visit_trait::TypeVisitTrait},
    first_param_may_not_self,
};
use glua_parser::{LuaAstNode, LuaTableExpr};
use rowan::NodeOrToken;

use super::{GenericParam, TypeOps, type_decl::LuaTypeDeclId};

#[derive(Debug, Clone)]
pub enum LuaType {
    Unknown,
    Any,
    Nil,
    Table,
    Userdata,
    Function,
    Thread,
    Boolean,
    String,
    Integer,
    Number,
    Io,
    SelfInfer,
    Global,
    Never,
    BooleanConst(bool),
    StringConst(ArcIntern<SmolStr>),
    IntegerConst(i64),
    FloatConst(f64),
    TableConst(InFiled<TextRange>),
    Ref(LuaTypeDeclId),
    Def(LuaTypeDeclId),
    Array(Arc<LuaArrayType>),
    Tuple(Arc<LuaTupleType>),
    DocFunction(Arc<LuaFunctionType>),
    Object(Arc<LuaObjectType>),
    Union(Arc<LuaUnionType>),
    Intersection(Arc<LuaIntersectionType>),
    MergedTable(Arc<LuaMergedTableType>),
    Generic(Arc<LuaGenericType>),
    TableGeneric(Arc<LuaTableGenericType>),
    TplRef(Arc<GenericTpl>),
    StrTplRef(Arc<LuaStringTplType>),
    Variadic(Arc<VariadicType>),
    Signature(LuaSignatureId),
    Instance(Arc<LuaInstanceType>),
    DocStringConst(ArcIntern<SmolStr>),
    DocIntegerConst(i64),
    DocBooleanConst(bool),
    Namespace(ArcIntern<SmolStr>),
    Call(Arc<LuaAliasCallType>),
    MultiLineUnion(Arc<LuaMultiLineUnion>),
    TypeGuard(Arc<LuaType>),
    ConstTplRef(Arc<GenericTpl>),
    Language(ArcIntern<SmolStr>),
    ModuleRef(FileId),
    DocAttribute(Arc<LuaAttributeType>),
    Conditional(Arc<LuaConditionalType>),
    ConditionalInfer(ArcIntern<SmolStr>),
    Mapped(Arc<LuaMappedType>),
    /// A table projection of a type: has all members (fields AND methods as values)
    /// but colon-call method invocations are disallowed.
    /// Used for `Entity:GetTable()` which returns the entity's field table.
    TableOf(Box<LuaType>),
}

impl PartialEq for LuaType {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (LuaType::Unknown, LuaType::Unknown) => true,
            (LuaType::Any, LuaType::Any) => true,
            (LuaType::Nil, LuaType::Nil) => true,
            (LuaType::Table, LuaType::Table) => true,
            (LuaType::Userdata, LuaType::Userdata) => true,
            (LuaType::Function, LuaType::Function) => true,
            (LuaType::Thread, LuaType::Thread) => true,
            (LuaType::Boolean, LuaType::Boolean) => true,
            (LuaType::String, LuaType::String) => true,
            (LuaType::Integer, LuaType::Integer) => true,
            (LuaType::Number, LuaType::Number) => true,
            (LuaType::Io, LuaType::Io) => true,
            (LuaType::SelfInfer, LuaType::SelfInfer) => true,
            (LuaType::Global, LuaType::Global) => true,
            (LuaType::BooleanConst(a), LuaType::BooleanConst(b)) => a == b,
            (LuaType::StringConst(a), LuaType::StringConst(b)) => a == b,
            (LuaType::IntegerConst(a), LuaType::IntegerConst(b)) => a == b,
            (LuaType::FloatConst(a), LuaType::FloatConst(b)) => a == b,
            (LuaType::TableConst(a), LuaType::TableConst(b)) => a == b,
            (LuaType::Ref(a), LuaType::Ref(b)) => a == b,
            (LuaType::Def(a), LuaType::Def(b)) => a == b,
            (LuaType::Array(a), LuaType::Array(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Call(a), LuaType::Call(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Tuple(a), LuaType::Tuple(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::DocFunction(a), LuaType::DocFunction(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Object(a), LuaType::Object(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Union(a), LuaType::Union(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Intersection(a), LuaType::Intersection(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::MergedTable(a), LuaType::MergedTable(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Generic(a), LuaType::Generic(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::TableGeneric(a), LuaType::TableGeneric(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::TplRef(a), LuaType::TplRef(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::StrTplRef(a), LuaType::StrTplRef(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Variadic(a), LuaType::Variadic(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::DocBooleanConst(a), LuaType::DocBooleanConst(b)) => a == b,
            (LuaType::Signature(a), LuaType::Signature(b)) => a == b,
            (LuaType::Instance(a), LuaType::Instance(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::DocStringConst(a), LuaType::DocStringConst(b)) => a == b,
            (LuaType::DocIntegerConst(a), LuaType::DocIntegerConst(b)) => a == b,
            (LuaType::Namespace(a), LuaType::Namespace(b)) => a == b,
            (LuaType::MultiLineUnion(a), LuaType::MultiLineUnion(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::TypeGuard(a), LuaType::TypeGuard(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Never, LuaType::Never) => true,
            (LuaType::ConstTplRef(a), LuaType::ConstTplRef(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Language(a), LuaType::Language(b)) => a == b,
            (LuaType::ModuleRef(a), LuaType::ModuleRef(b)) => a == b,
            (LuaType::DocAttribute(a), LuaType::DocAttribute(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::Conditional(a), LuaType::Conditional(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::ConditionalInfer(a), LuaType::ConditionalInfer(b)) => a == b,
            (LuaType::Mapped(a), LuaType::Mapped(b)) => Arc::ptr_eq(a, b) || a == b,
            (LuaType::TableOf(a), LuaType::TableOf(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for LuaType {}

/// `PartialEq` compares contents, so `Hash` must be derived from contents
/// too. The `Arc`-wrapped variants used to hash `Arc::as_ptr` instead,
/// which broke the `k1 == k2 => hash(k1) == hash(k2)` contract: two
/// content-equal types allocated separately landed in different buckets, so
/// a lookup hit or missed depending on where the allocator happened to
/// place them — per process, ~1 run in 10 resolved a dynamic member
/// differently and shifted a diagnostic.
impl Hash for LuaType {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        if crate::db_index::derivation::fingerprinting() {
            self.hash_content(state);
        } else {
            self.hash_summary(state);
        }
    }
}

impl LuaType {
    fn hash_summary<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            LuaType::Unknown => 0.hash(state),
            LuaType::Any => 1.hash(state),
            LuaType::Nil => 2.hash(state),
            LuaType::Table => 3.hash(state),
            LuaType::Userdata => 4.hash(state),
            LuaType::Function => 5.hash(state),
            LuaType::Thread => 6.hash(state),
            LuaType::Boolean => 7.hash(state),
            LuaType::String => 8.hash(state),
            LuaType::Integer => 9.hash(state),
            LuaType::Number => 10.hash(state),
            LuaType::Io => 11.hash(state),
            LuaType::SelfInfer => 12.hash(state),
            LuaType::Global => 13.hash(state),
            LuaType::BooleanConst(a) => (14, a).hash(state),
            LuaType::StringConst(a) => (15, a.as_str()).hash(state),
            LuaType::IntegerConst(a) => (16, a).hash(state),
            LuaType::FloatConst(a) => {
                let bits = if *a == 0.0 { 0 } else { a.to_bits() };
                (17, bits).hash(state);
            }
            LuaType::TableConst(a) => (18, a).hash(state),
            LuaType::Ref(a) => (19, a).hash(state),
            LuaType::Def(a) => (20, a).hash(state),
            LuaType::Array(a) => (22, a).hash(state),
            LuaType::Call(a) => (23, a).hash(state),
            LuaType::Tuple(a) => (25, a).hash(state),
            LuaType::DocFunction(a) => (26, a).hash(state),
            LuaType::Object(a) => (27, a.fields.len(), a.index_access.len()).hash(state),
            // The inner variant tag widens the summary at no cost: `T?` is by
            // far the most common union, so arity alone puts every nullable in
            // one bucket.
            LuaType::Union(a) => match a.as_ref() {
                LuaUnionType::Nullable(inner) => {
                    (28, 2usize, std::mem::discriminant(inner)).hash(state)
                }
                LuaUnionType::Multi(types) => (28, types.len()).hash(state),
            },
            LuaType::Intersection(a) => (29, a.types.len()).hash(state),
            LuaType::MergedTable(a) => (54, a).hash(state),
            LuaType::Generic(a) => (30, &a.base, a.params.len()).hash(state),
            LuaType::TableGeneric(a) => (31, a.len()).hash(state),
            LuaType::TplRef(a) => (32, a.tpl_id).hash(state),
            LuaType::StrTplRef(a) => (33, a.tpl_id).hash(state),
            LuaType::Variadic(a) => match a.as_ref() {
                VariadicType::Multi(types) => (34, 0u8, types.len()).hash(state),
                VariadicType::Base(_) => (34, 1u8, 0usize).hash(state),
            },
            LuaType::DocBooleanConst(a) => (35, a).hash(state),
            LuaType::Signature(a) => (36, a).hash(state),
            LuaType::Instance(a) => (37, a).hash(state),
            LuaType::DocStringConst(a) => (38, a.as_str()).hash(state),
            LuaType::DocIntegerConst(a) => (39, a).hash(state),
            LuaType::Namespace(a) => (40, a.as_str()).hash(state),
            LuaType::MultiLineUnion(a) => (43, a.unions.len()).hash(state),
            LuaType::TypeGuard(a) => (44, a.as_ref()).hash(state),
            LuaType::Never => 45.hash(state),
            LuaType::ConstTplRef(a) => (46, a.tpl_id).hash(state),
            LuaType::Language(a) => (47, a.as_str()).hash(state),
            LuaType::ModuleRef(a) => {
                48.hash(state);
                crate::db_index::derivation::hash_file(*a, state);
            }
            LuaType::Conditional(a) => {
                (49, a.has_new, std::mem::discriminant(a.get_condition())).hash(state)
            }
            LuaType::ConditionalInfer(a) => (50, a.as_str()).hash(state),
            LuaType::Mapped(a) => (51, a.param.0, a.is_readonly, a.is_optional).hash(state),
            LuaType::DocAttribute(a) => (52, a).hash(state),
            LuaType::TableOf(a) => (53, a).hash(state),
        }
    }
}

impl LuaType {
    /// Hashes everything the type holds, for fingerprints: the ordinary hash
    /// summarizes composite types (field counts, arities) to stay cheap as a
    /// map key, which would let two different values fingerprint alike.
    fn hash_content<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            LuaType::FloatConst(value) => (17, value.to_bits()).hash(state),
            LuaType::Object(object) => {
                for (key, value) in &object.fields {
                    key.hash(state);
                    value.hash(state);
                }
                object.index_access.hash(state);
                object.holders.hash(state);
            }
            LuaType::Union(union) => match union.as_ref() {
                LuaUnionType::Nullable(inner) => (0u8, inner).hash(state),
                LuaUnionType::Multi(types) => (1u8, types).hash(state),
            },
            LuaType::Intersection(a) => a.hash(state),
            LuaType::Generic(a) => a.hash(state),
            LuaType::TableGeneric(a) => a.hash(state),
            LuaType::TplRef(a) | LuaType::ConstTplRef(a) => {
                (a.tpl_id, a.name.as_str(), &a.constraint).hash(state)
            }
            LuaType::Variadic(a) => a.hash(state),
            LuaType::MultiLineUnion(a) => a.hash(state),
            LuaType::Conditional(a) => a.hash(state),
            LuaType::Mapped(a) => a.hash(state),
            _ => self.hash_summary(state),
        }
    }
}

/// Linear dedup window for `LuaType::from_vec_structural`.
///
/// Not a cap: larger results migrate to a hash set mid-scan. Only the
/// dispatch is heuristic, never the outcome.
const LINEAR_DEDUP_LIMIT: usize = 8;

/// Pushes `typ` unless an equal member is already present, migrating from a
/// linear scan to a hash set once the result outgrows the linear window.
/// Keeps first-occurrence order either way.
fn push_dedup(
    result_types: &mut Vec<LuaType>,
    hash_set: &mut Option<rustc_hash::FxHashSet<LuaType>>,
    typ: LuaType,
) {
    if let Some(set) = hash_set {
        if set.insert(typ.clone()) {
            result_types.push(typ);
        }
        return;
    }
    if result_types.contains(&typ) {
        return;
    }
    if result_types.len() == LINEAR_DEDUP_LIMIT {
        let mut set = rustc_hash::FxHashSet::default();
        for existing in result_types.iter() {
            set.insert(existing.clone());
        }
        if set.insert(typ.clone()) {
            result_types.push(typ);
        }
        *hash_set = Some(set);
    } else {
        result_types.push(typ);
    }
}

#[allow(unused)]
impl LuaType {
    pub fn is_unknown(&self) -> bool {
        matches!(self, LuaType::Unknown)
    }

    pub fn is_nil(&self) -> bool {
        matches!(self, LuaType::Nil)
    }

    pub fn is_never(&self) -> bool {
        matches!(self, LuaType::Never)
    }

    pub fn is_table(&self) -> bool {
        matches!(
            self,
            LuaType::Table
                | LuaType::TableGeneric(_)
                | LuaType::TableConst(_)
                | LuaType::MergedTable(_)
                | LuaType::Global
                | LuaType::Tuple(_)
                | LuaType::Array(_)
                | LuaType::TableOf(_)
        )
    }

    pub fn is_userdata(&self) -> bool {
        matches!(self, LuaType::Userdata)
    }

    pub fn is_thread(&self) -> bool {
        matches!(self, LuaType::Thread)
    }

    pub fn is_boolean(&self) -> bool {
        matches!(
            self,
            LuaType::BooleanConst(_) | LuaType::Boolean | LuaType::DocBooleanConst(_)
        )
    }

    pub fn is_string(&self) -> bool {
        matches!(
            self,
            LuaType::StringConst(_)
                | LuaType::String
                | LuaType::DocStringConst(_)
                | LuaType::Language(_)
        )
    }

    pub fn is_integer(&self) -> bool {
        matches!(
            self,
            LuaType::IntegerConst(_) | LuaType::Integer | LuaType::DocIntegerConst(_)
        )
    }

    pub fn is_number(&self) -> bool {
        matches!(
            self,
            LuaType::Number | LuaType::Integer | LuaType::IntegerConst(_) | LuaType::FloatConst(_)
        )
    }

    pub fn is_io(&self) -> bool {
        matches!(self, LuaType::Io)
    }

    pub fn is_ref(&self) -> bool {
        matches!(self, LuaType::Ref(_))
    }

    pub fn is_def(&self) -> bool {
        matches!(self, LuaType::Def(_))
    }

    pub fn is_custom_type(&self) -> bool {
        matches!(self, LuaType::Ref(_) | LuaType::Def(_))
    }

    pub fn is_array(&self) -> bool {
        matches!(self, LuaType::Array(_))
    }

    pub fn is_nullable(&self) -> bool {
        match self {
            LuaType::Nil => true,
            LuaType::Union(u) => u.is_nullable(),
            _ => false,
        }
    }

    pub fn is_optional(&self) -> bool {
        match self {
            LuaType::Nil | LuaType::Any | LuaType::Unknown => true,
            LuaType::Union(u) => u.is_optional(),
            LuaType::Variadic(_) => true,
            _ => false,
        }
    }

    pub fn is_always_truthy(&self) -> bool {
        match self {
            // `never` has no values to be truthy; it is inference that found
            // nothing, and must not decide a branch or swallow an `or` arm.
            LuaType::Nil | LuaType::Boolean | LuaType::Any | LuaType::Unknown | LuaType::Never => {
                false
            }
            LuaType::BooleanConst(boolean) | LuaType::DocBooleanConst(boolean) => *boolean,
            LuaType::Union(u) => u.is_always_truthy(),
            LuaType::TypeGuard(_) => false,
            _ => true,
        }
    }

    pub fn is_always_falsy(&self) -> bool {
        match self {
            LuaType::Nil | LuaType::BooleanConst(false) | LuaType::DocBooleanConst(false) => true,
            LuaType::Union(u) => u.is_always_falsy(),
            LuaType::TypeGuard(_) => false,
            _ => false,
        }
    }

    pub fn is_tuple(&self) -> bool {
        matches!(self, LuaType::Tuple(_))
    }

    pub fn is_function(&self) -> bool {
        matches!(
            self,
            LuaType::DocFunction(_) | LuaType::Function | LuaType::Signature(_)
        )
    }

    pub fn is_signature(&self) -> bool {
        matches!(self, LuaType::Signature(_))
    }

    pub fn is_object(&self) -> bool {
        matches!(self, LuaType::Object(_))
    }

    pub fn contains_object_type(&self) -> bool {
        match self {
            LuaType::Object(_) => true,
            LuaType::Union(union) => union.types().any(LuaType::contains_object_type),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(typ, _)| typ.contains_object_type()),
            LuaType::TypeGuard(inner) => inner.contains_object_type(),
            _ => false,
        }
    }

    pub fn is_union(&self) -> bool {
        matches!(self, LuaType::Union(_))
    }

    pub fn is_intersection(&self) -> bool {
        matches!(self, LuaType::Intersection(_))
    }

    pub fn is_call(&self) -> bool {
        matches!(self, LuaType::Call(_))
    }

    pub fn is_generic(&self) -> bool {
        matches!(self, LuaType::Generic(_) | LuaType::TableGeneric(_))
    }

    pub fn is_table_generic(&self) -> bool {
        matches!(self, LuaType::TableGeneric(_))
    }

    pub fn is_class_tpl(&self) -> bool {
        matches!(self, LuaType::TplRef(_))
    }

    pub fn is_str_tpl_ref(&self) -> bool {
        matches!(self, LuaType::StrTplRef(_))
    }

    pub fn is_tpl(&self) -> bool {
        matches!(self, LuaType::TplRef(_) | LuaType::StrTplRef(_))
    }

    pub fn is_self_infer(&self) -> bool {
        matches!(self, LuaType::SelfInfer)
    }

    pub fn is_any(&self) -> bool {
        matches!(self, LuaType::Any)
    }

    pub fn is_const(&self) -> bool {
        matches!(
            self,
            LuaType::BooleanConst(_)
                | LuaType::StringConst(_)
                | LuaType::IntegerConst(_)
                | LuaType::FloatConst(_)
                | LuaType::TableConst(_)
                | LuaType::DocStringConst(_)
                | LuaType::DocIntegerConst(_)
        )
    }

    pub fn is_multi_return(&self) -> bool {
        matches!(self, LuaType::Variadic(_))
    }

    pub fn is_global(&self) -> bool {
        matches!(self, LuaType::Global)
    }

    pub fn contain_tpl(&self) -> bool {
        match self {
            LuaType::Array(base) => base.contain_tpl(),
            LuaType::Call(base) => base.contain_tpl(),
            LuaType::Tuple(base) => base.contain_tpl(),
            LuaType::DocFunction(base) => base.contain_tpl(),
            LuaType::Object(base) => base.contain_tpl(),
            LuaType::Union(base) => base.contain_tpl(),
            LuaType::Intersection(base) => base.contain_tpl(),
            LuaType::MergedTable(base) => base.contain_tpl(),
            LuaType::Generic(base) => base.contain_tpl(),
            LuaType::Variadic(multi) => multi.contain_tpl(),
            LuaType::TableGeneric(params) => params.iter().any(|p| p.contain_tpl()),
            LuaType::Variadic(inner) => inner.contain_tpl(),
            LuaType::TplRef(_) => true,
            LuaType::StrTplRef(_) => true,
            LuaType::ConstTplRef(_) => true,
            LuaType::SelfInfer => true,
            LuaType::MultiLineUnion(inner) => inner.contain_tpl(),
            LuaType::TypeGuard(inner) => inner.contain_tpl(),
            LuaType::Conditional(inner) => inner.contain_tpl(),
            LuaType::Mapped(_) => true,
            _ => false,
        }
    }

    pub fn is_namespace(&self) -> bool {
        matches!(self, LuaType::Namespace(_))
    }

    pub fn is_variadic(&self) -> bool {
        matches!(self, LuaType::Variadic(_))
    }

    pub fn is_member_owner(&self) -> bool {
        matches!(self, LuaType::Ref(_) | LuaType::TableConst(_))
    }

    pub fn is_type_guard(&self) -> bool {
        matches!(self, LuaType::TypeGuard(_))
    }

    pub fn is_multi_line_union(&self) -> bool {
        matches!(self, LuaType::MultiLineUnion(_))
    }

    /// Builds the canonical union of `types`.
    pub fn from_vec(types: Vec<LuaType>) -> Self {
        if types.len() < 2 {
            return Self::from_vec_structural(types);
        }

        crate::db_index::r#type::type_ops::union_type::union_type_all(types)
    }

    /// Flatten-and-deduplicate only, with no absorption rules.
    ///
    /// The terminal constructor used *inside* the pairwise union rules, where
    /// routing back through [`from_vec`](Self::from_vec) would recurse forever.
    /// Everywhere else, use `from_vec`.
    pub(crate) fn from_vec_structural(types: Vec<LuaType>) -> Self {
        match types.len() {
            0 => LuaType::Nil,
            1 => types.into_iter().next().unwrap_or(LuaType::Nil),
            _ => {
                let mut result_types: Vec<LuaType> = Vec::new();
                // Membership only: the union's order comes from `result_types`,
                // so the hasher cannot reach a result.
                //
                // Small inputs dedup faster with a linear scan: hashing a
                // `LuaType` walks its contents, which costs more than a few
                // equality probes. Once the result outgrows the linear
                // window, the scan migrates to a hash set seeded from what is
                // already there. Both paths keep first-occurrence order and
                // drop the same duplicates, so the outcome is identical
                // whichever path an input takes.
                let mut hash_set: Option<rustc_hash::FxHashSet<LuaType>> = None;
                for typ in types {
                    match typ {
                        LuaType::Union(u) => {
                            let members = match Arc::try_unwrap(u) {
                                Ok(union) => union.into_vec_owned(),
                                Err(union) => union.into_vec(),
                            };
                            for t in members {
                                push_dedup(&mut result_types, &mut hash_set, t);
                            }
                        }
                        _ => {
                            push_dedup(&mut result_types, &mut hash_set, typ);
                        }
                    }
                }
                super::merge_copies_among(&mut result_types);

                match result_types.len() {
                    0 => LuaType::Nil,
                    1 => result_types.into_iter().next().unwrap_or(LuaType::Nil),
                    _ => LuaType::Union(LuaUnionType::from_vec(result_types).into()),
                }
            }
        }
    }

    /// [`from_vec`](Self::from_vec) for unions assembled from inference results.
    ///
    /// Same flattening and de-duplication, but the members come out in a
    /// canonical order. See [`LuaUnionType::from_inferred_vec`] for why declared
    /// unions must keep the author's order while inferred ones must not.
    pub fn from_inferred_vec(types: Vec<LuaType>) -> Self {
        match crate::db_index::r#type::type_ops::union_type::union_type_all_inferred(types) {
            LuaType::Union(union) => match Arc::try_unwrap(union) {
                Ok(LuaUnionType::Multi(members)) => {
                    LuaType::Union(LuaUnionType::from_inferred_vec(members).into())
                }
                Ok(union) => LuaType::Union(union.into()),
                Err(union) => match union.as_ref() {
                    LuaUnionType::Multi(members) => {
                        LuaType::Union(LuaUnionType::from_inferred_vec(members.clone()).into())
                    }
                    LuaUnionType::Nullable(_) => LuaType::Union(union),
                },
            },
            other => other,
        }
    }

    pub fn is_module_ref(&self) -> bool {
        matches!(self, LuaType::ModuleRef(_))
    }
}

impl TypeVisitTrait for LuaType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        f(self);
        match self {
            LuaType::Array(base) => base.visit_type(f),
            LuaType::Call(base) => base.visit_type(f),
            LuaType::Tuple(base) => base.visit_type(f),
            LuaType::DocFunction(base) => base.visit_type(f),
            LuaType::Object(base) => base.visit_type(f),
            LuaType::Union(base) => base.visit_type(f),
            LuaType::Intersection(base) => base.visit_type(f),
            LuaType::MergedTable(base) => base.visit_type(f),
            LuaType::Generic(base) => base.visit_type(f),
            LuaType::Variadic(multi) => multi.visit_type(f),
            LuaType::TableGeneric(params) => {
                for param in params.iter() {
                    param.visit_type(f);
                }
            }
            LuaType::MultiLineUnion(inner) => inner.visit_type(f),
            LuaType::TypeGuard(inner) => inner.visit_type(f),
            LuaType::Conditional(inner) => inner.visit_type(f),
            LuaType::TableOf(inner) => inner.visit_type(f),
            _ => {}
        }
    }
}

/// What a type that holds others by value was copied from: the owners of
/// members a record in it was copied from, and the calls that put a value they
/// were given inside it.
///
/// A value that is copied into itself through them would otherwise nest one
/// level deeper each time.
#[derive(Debug, Clone, Default, Hash, PartialEq, Eq)]
pub(crate) struct TypeHolders(Vec<LuaMemberOwner>);

impl TypeHolders {
    fn new(mut holders: Vec<LuaMemberOwner>) -> Self {
        holders.sort_by(LuaMemberOwner::cmp_content);
        holders.dedup();
        Self(holders)
    }
}

impl LuaType {
    pub(crate) fn get_holders(&self) -> &[LuaMemberOwner] {
        match self {
            LuaType::Array(array) => &array.holders.0,
            LuaType::Tuple(tuple) => &tuple.holders.0,
            LuaType::DocFunction(function) => &function.holders.0,
            LuaType::Object(object) => &object.holders.0,
            LuaType::Generic(generic) => &generic.holders.0,
            LuaType::TableGeneric(table) => &table.holders.0,
            _ => &[],
        }
    }

    /// The same type, copied from `holders`; only one [`Self::get_holders`]
    /// reads keeps them.
    pub(crate) fn with_holders(mut self, holders: Vec<LuaMemberOwner>) -> Self {
        let slot = match &mut self {
            LuaType::Array(array) => &mut Arc::make_mut(array).holders,
            LuaType::Tuple(tuple) => &mut Arc::make_mut(tuple).holders,
            LuaType::DocFunction(function) => &mut Arc::make_mut(function).holders,
            LuaType::Object(object) => &mut Arc::make_mut(object).holders,
            LuaType::Generic(generic) => &mut Arc::make_mut(generic).holders,
            LuaType::TableGeneric(table) => &mut Arc::make_mut(table).holders,
            _ => return self,
        };
        *slot = TypeHolders::new(holders);
        self
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaTupleType {
    types: Vec<LuaType>,
    pub status: LuaTupleStatus,
    holders: TypeHolders,
}

impl TypeVisitTrait for LuaTupleType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for ty in &self.types {
            ty.visit_type(f);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LuaTupleStatus {
    DocResolve,
    InferResolve,
}

impl LuaTupleType {
    pub fn new(types: Vec<LuaType>, status: LuaTupleStatus) -> Self {
        Self {
            types,
            status,
            holders: TypeHolders::default(),
        }
    }

    pub fn get_types(&self) -> &[LuaType] {
        &self.types
    }

    pub fn get_type(&self, idx: usize) -> Option<&LuaType> {
        if let Some(ty) = self.types.get(idx) {
            // A spread stored at this position contributes its first value;
            // the pack marker itself is not a value.
            return match ty {
                LuaType::Variadic(variadic) => variadic.get_type(0),
                _ => Some(ty),
            };
        };

        if self.types.is_empty() {
            return None;
        }

        let last_id = self.types.len() - 1;
        let last_type = self.types.get(last_id)?;
        if let LuaType::Variadic(variadic) = last_type {
            return variadic.get_type(idx - last_id);
        }

        None
    }

    pub fn len(&self) -> usize {
        self.types.len()
    }

    pub fn is_empty(&self) -> bool {
        self.types.is_empty()
    }

    pub fn contain_tpl(&self) -> bool {
        self.types.iter().any(|t| t.contain_tpl())
    }

    pub fn cast_down_array_base(&self, db: &DbIndex) -> LuaType {
        // Nothing to union: pin the escape value instead of returning the seed.
        if self.types.is_empty() {
            return LuaType::Unknown;
        }
        let mut ty = LuaType::Never;
        for t in &self.types {
            match t {
                LuaType::IntegerConst(i) => {
                    ty = TypeOps::Union.apply(db, &ty, &LuaType::DocIntegerConst(*i));
                }
                LuaType::FloatConst(_) => {
                    ty = TypeOps::Union.apply(db, &ty, &LuaType::Number);
                }
                LuaType::StringConst(s) => {
                    ty = TypeOps::Union.apply(db, &ty, &LuaType::DocStringConst(s.clone()));
                }
                // A spread element contributes the value type of each
                // position it covers; the pack marker is not a value.
                LuaType::Variadic(variadic) => {
                    for element in variadic.element_types() {
                        ty = TypeOps::Union.apply(db, &ty, element);
                    }
                }
                _ => {
                    ty = TypeOps::Union.apply(db, &ty, t);
                }
            }
        }

        ty
    }

    pub fn is_infer_resolve(&self) -> bool {
        matches!(self.status, LuaTupleStatus::InferResolve)
    }
}

impl From<LuaTupleType> for LuaType {
    fn from(t: LuaTupleType) -> Self {
        LuaType::Tuple(t.into())
    }
}

/// Checks whether an `InFiled<TextRange>` for a `TableConst` resolves back to a
/// `LuaTableExpr` whose `is_shaped_array_literal()` is true. This ensures that
/// only true shaped sequential table literals (all integer-keyed, no named fields,
/// each value is itself a table literal) receive array-like `TableConst`
/// treatment.
///
/// Reads only the statement holding the literal: `syntax_tree_around()` →
/// `get_red_root()` → `covering_element()` → walk up to `LuaTableExpr`.
pub fn is_table_const_shaped_array(db: &DbIndex, range: &InFiled<TextRange>) -> bool {
    let Some(tree) = db.get_vfs().syntax_tree_around(&range.file_id, range.value) else {
        return false;
    };
    let root = tree.get_red_root();

    let mut node = match root.covering_element(range.value) {
        NodeOrToken::Node(node) => Some(node),
        NodeOrToken::Token(token) => token.parent(),
    };

    while let Some(current) = node {
        if let Some(table_expr) = LuaTableExpr::cast(current.clone()) {
            return table_expr.get_range() == range.value && table_expr.is_shaped_array_literal();
        }
        node = current.parent();
    }

    false
}

/// The integer-keyed element members of a shaped sequential `TableConst`, or
/// `None` when `range` is not one.
fn shaped_array_members<'a>(
    db: &'a DbIndex,
    range: &InFiled<TextRange>,
) -> Option<impl Iterator<Item = &'a LuaMember>> {
    if !is_table_const_shaped_array(db, range) {
        return None;
    }

    let owner = crate::LuaMemberOwner::Element(range.clone());
    Some(
        db.get_member_index()
            .get_members(&owner)?
            .into_iter()
            .filter(|member| matches!(member.get_key(), LuaMemberKey::Integer(_))),
    )
}

/// Whether [`table_const_array_base`] would return a base type for `range`.
///
/// Callers that only classify the literal use this instead, so they do not
/// build the element union they would discard.
pub(crate) fn has_table_const_array_base(db: &DbIndex, range: &InFiled<TextRange>) -> bool {
    shaped_array_members(db, range).is_some_and(|mut members| members.next().is_some())
}

/// Derive the array element base type for a `TableConst` produced from a shaped
/// sequential table literal (see `infer_table_expr`).
///
/// Iterates the integer-keyed members `[1..=n]` and unions their resolved types,
/// applying the same literal-widening as [`LuaTupleType::cast_down_array_base`]
/// (`IntegerConst` → `DocIntegerConst`, `FloatConst` → `number`, `StringConst` →
/// `DocStringConst`). Returns `None` when the table has no integer members or
/// when the provenance check (`is_table_const_shaped_array`) fails, so callers
/// can fall back to their existing behavior.
pub fn table_const_array_base(db: &DbIndex, range: &InFiled<TextRange>) -> Option<LuaType> {
    let mut ty = LuaType::Never;
    let mut saw_integer_member = false;
    for member in shaped_array_members(db, range)? {
        // Read the inferred type from the type cache rather than `resolve_type`,
        // which can fail with a NeedResolve error mid-analysis. An unresolved
        // member falls back to `Unknown`, matching other member-reading sites.
        let member_type = db
            .get_type_index()
            .get_type_cache(&member.get_id().into())
            .map(|cache| cache.as_type().clone())
            .unwrap_or(LuaType::Unknown);
        saw_integer_member = true;
        let widened = match &member_type {
            LuaType::IntegerConst(int) => LuaType::DocIntegerConst(*int),
            LuaType::FloatConst(_) => LuaType::Number,
            LuaType::StringConst(s) => LuaType::DocStringConst(s.clone()),
            _ => member_type,
        };
        ty = TypeOps::Union.apply(db, &ty, &widened);
    }

    saw_integer_member.then_some(ty)
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaFunctionType {
    async_state: AsyncState,
    is_colon_define: bool,
    is_variadic: bool,
    params: Vec<(String, Option<LuaType>)>,
    optional_params: Vec<bool>,
    call_arg_roles: Vec<LuaCallArgRole>,
    ret: LuaType,
    holders: TypeHolders,
}

impl TypeVisitTrait for LuaFunctionType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for (_, t) in &self.params {
            if let Some(t) = t {
                t.visit_type(f);
            }
        }
        self.ret.visit_type(f);
    }
}

impl LuaFunctionType {
    pub fn new(
        async_state: AsyncState,
        is_colon_define: bool,
        is_variadic: bool,
        params: Vec<(String, Option<LuaType>)>,
        ret: LuaType,
    ) -> Self {
        let optional_params = vec![false; params.len()];
        Self {
            async_state,
            is_colon_define,
            is_variadic,
            params,
            optional_params,
            call_arg_roles: Vec::new(),
            ret,
            holders: TypeHolders::default(),
        }
    }

    pub fn with_optional_params(mut self, optional_params: Vec<bool>) -> Self {
        self.optional_params = optional_params;
        self.optional_params.resize(self.params.len(), false);
        self
    }

    pub fn with_call_arg_roles(mut self, call_arg_roles: Vec<LuaCallArgRole>) -> Self {
        self.call_arg_roles = call_arg_roles;
        self
    }

    pub fn with_ret(mut self, ret: LuaType) -> Self {
        self.ret = ret;
        self
    }

    pub fn get_call_arg_roles(&self) -> &[LuaCallArgRole] {
        &self.call_arg_roles
    }

    pub fn get_async_state(&self) -> AsyncState {
        self.async_state
    }

    pub fn is_colon_define(&self) -> bool {
        self.is_colon_define
    }

    pub fn get_params(&self) -> &[(String, Option<LuaType>)] {
        &self.params
    }

    pub fn get_optional_params(&self) -> &[bool] {
        &self.optional_params
    }

    pub fn is_param_optional(&self, idx: usize) -> bool {
        self.optional_params.get(idx).copied().unwrap_or(false)
    }

    pub fn get_ret(&self) -> &LuaType {
        &self.ret
    }

    pub fn is_variadic(&self) -> bool {
        self.is_variadic
    }

    pub fn get_variadic_ret(&self) -> VariadicType {
        if let LuaType::Variadic(variadic) = &self.ret {
            return variadic.deref().clone();
        }

        VariadicType::Base(self.ret.clone())
    }

    pub fn contain_tpl(&self) -> bool {
        self.params
            .iter()
            .any(|(_, t)| t.as_ref().is_some_and(|t| t.contain_tpl()))
            || self.ret.contain_tpl()
    }

    pub fn contain_self(&self) -> bool {
        self.is_colon_define
            || self
                .params
                .iter()
                .any(|(name, t)| name == "self" || t.as_ref().is_some_and(|t| t.is_self_infer()))
            || self.ret.is_self_infer()
            || matches!(&self.ret, LuaType::TableOf(inner) if inner.is_self_infer())
    }

    pub fn is_method(&self, semantic_model: &SemanticModel, owner_type: Option<&LuaType>) -> bool {
        if self.is_colon_define {
            return true;
        }
        if let Some((name, t)) = self.params.first() {
            match t {
                Some(t) => {
                    if t.is_self_infer() {
                        return true;
                    }
                    match owner_type {
                        Some(owner_type) => {
                            if matches!(owner_type, LuaType::Ref(_) | LuaType::Def(_))
                                && first_param_may_not_self(t)
                            {
                                return false;
                            }
                            if semantic_model.type_check(owner_type, t).is_ok() {
                                return true;
                            }
                            // If the name is `self`, do a broader check
                            name == "self" && semantic_model.type_check(t, owner_type).is_ok()
                        }
                        None => name == "self",
                    }
                }
                None => name == "self",
            }
        } else {
            false
        }
    }
}

impl From<LuaFunctionType> for LuaType {
    fn from(t: LuaFunctionType) -> Self {
        LuaType::DocFunction(t.into())
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum LuaIndexAccessKey {
    Integer(i64),
    String(SmolStr),
    Type(LuaType),
}

/// An anonymous table shape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LuaObjectType {
    fields: BTreeMap<LuaMemberKey, LuaType>,
    index_access: Vec<(LuaType, LuaType)>,
    holders: TypeHolders,
}

impl TypeVisitTrait for LuaObjectType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for t in self.fields.values() {
            t.visit_type(f);
        }
        for (key, value_type) in &self.index_access {
            key.visit_type(f);
            value_type.visit_type(f);
        }
    }
}

impl LuaObjectType {
    pub fn new(object_fields: Vec<(LuaIndexAccessKey, LuaType)>) -> Self {
        let mut fields = BTreeMap::new();
        let mut index_access = Vec::new();
        for (key, value_type) in object_fields.into_iter() {
            match key {
                LuaIndexAccessKey::Integer(i) => {
                    fields.insert(LuaMemberKey::Integer(i), value_type);
                }
                LuaIndexAccessKey::String(s) => {
                    fields.insert(LuaMemberKey::name(s.as_str()), value_type.clone());
                }
                LuaIndexAccessKey::Type(t) => {
                    index_access.push((t, value_type));
                }
            }
        }

        Self::new_with_fields(fields, index_access)
    }

    pub fn new_with_fields(
        fields: BTreeMap<LuaMemberKey, LuaType>,
        index_access: Vec<(LuaType, LuaType)>,
    ) -> Self {
        Self {
            fields,
            index_access,
            holders: TypeHolders::default(),
        }
    }

    pub fn get_fields(&self) -> &BTreeMap<LuaMemberKey, LuaType> {
        &self.fields
    }

    pub fn get_index_access(&self) -> &[(LuaType, LuaType)] {
        &self.index_access
    }

    pub fn get_field(&self, key: &LuaMemberKey) -> Option<&LuaType> {
        self.fields.get(key)
    }

    pub fn contain_tpl(&self) -> bool {
        self.fields.values().any(|t| t.contain_tpl())
            || self
                .index_access
                .iter()
                .any(|(k, v)| k.contain_tpl() || v.contain_tpl())
    }

    pub fn cast_down_array_base(&self, db: &DbIndex) -> Option<LuaType> {
        if !self.index_access.is_empty() {
            let mut ty = None;
            for (key, value_type) in self.index_access.iter() {
                if matches!(key, LuaType::Integer) {
                    if ty.is_none() {
                        ty = Some(LuaType::Never);
                    }
                    if let Some(t) = ty {
                        ty = Some(TypeOps::Union.apply(db, &t, value_type));
                    }
                }
            }
            return ty;
        }

        // Nothing to union: pin the escape value instead of returning the seed.
        if self.fields.is_empty() {
            return Some(LuaType::Unknown);
        }

        let mut ty = LuaType::Never;
        let mut fields = self.fields.iter().collect::<Vec<_>>();

        fields.sort_by_key(|(a, _)| *a);

        for (count, (key, value_type)) in (1..).zip(fields) {
            let idx = match key {
                LuaMemberKey::Integer(i) => i,
                _ => {
                    return None;
                }
            };

            if *idx != count {
                return None;
            }

            ty = TypeOps::Union.apply(db, &ty, value_type);
        }

        Some(ty)
    }
}

impl From<LuaObjectType> for LuaType {
    fn from(t: LuaObjectType) -> Self {
        LuaType::Object(t.into())
    }
}
/// Member order is part of a union's identity: unions of callables and
/// templates keep the order they were built in (see [`Self::from_vec`]), and
/// every type built from a union inherits it, so only unions in the same
/// order are interchangeable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LuaUnionType {
    Nullable(LuaType),
    Multi(Vec<LuaType>),
}

impl TypeVisitTrait for LuaUnionType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        match self {
            LuaUnionType::Nullable(ty) => ty.visit_type(f),
            LuaUnionType::Multi(types) => {
                for ty in types {
                    ty.visit_type(f);
                }
            }
        }
    }
}

impl LuaUnionType {
    pub fn from_set(mut set: HashSet<LuaType>) -> Self {
        if set.len() == 2 && set.contains(&LuaType::Nil) {
            set.remove(&LuaType::Nil);
            if let Some(first) = set.iter().next() {
                return Self::Nullable(first.clone());
            }
            Self::Nullable(LuaType::Unknown)
        } else {
            let mut types: Vec<LuaType> = set.into_iter().collect();
            // Deterministic ordering using a discriminant-based sort key, stable across runs without a `format!` allocation per member.
            types.sort_by_cached_key(lua_type_sort_key);
            Self::Multi(types)
        }
    }

    pub fn from_vec(mut types: Vec<LuaType>) -> Self {
        // Member order in a union is only ever consulted for members that
        // take part in ordered resolution: overloads are matched and
        // displayed in declaration order, and `` `T` ``|T resolves the
        // string-template branch first on purpose. Every other union is a
        // set, and leaving those in discovery order let an otherwise
        // identical type render differently and offer a different first
        // candidate to member resolution, purely because the contributing
        // files were analysed in a different order or batch.
        if types.len() > 1 && types.iter().all(Self::is_order_insensitive_member) {
            super::merge_copies_among(&mut types);
            types.sort_by_cached_key(lua_type_sort_key);
            types.dedup();
        }

        Self::from_normalized_vec(types)
    }

    /// Builds a union out of *inferred* alternatives, in a canonical order.
    ///
    /// Stronger than [`from_vec`]'s normalisation: this sorts even when the
    /// union contains overload-like members, because a union assembled purely
    /// from inference results carries no author intent about order.
    pub fn from_inferred_vec(mut types: Vec<LuaType>) -> Self {
        if types.len() > 1 {
            super::merge_copies_among(&mut types);
            types.sort_by_cached_key(lua_type_sort_key);
            types.dedup();
        }
        Self::from_normalized_vec(types)
    }

    fn from_normalized_vec(types: Vec<LuaType>) -> Self {
        if types.len() == 2
            && types.contains(&LuaType::Nil)
            && let Some(ty) = types.iter().find(|t| !matches!(t, LuaType::Nil))
        {
            return Self::Nullable(ty.clone());
        }
        Self::Multi(types)
    }

    /// Builds a `Multi` union out of members that are already in their final
    /// form, skipping the normalisation [`from_vec`](Self::from_vec) applies.
    pub(crate) fn from_multi_unchecked(types: Vec<LuaType>) -> Self {
        Self::Multi(types)
    }

    /// The `T` of a `T|nil` union, or `None` for any other union.
    pub fn nullable_inner(&self) -> Option<&LuaType> {
        match self {
            LuaUnionType::Nullable(ty) => Some(ty),
            LuaUnionType::Multi(_) => None,
        }
    }

    /// Number of members, counting the implicit `nil` of a nullable union.
    pub fn len(&self) -> usize {
        match self {
            LuaUnionType::Nullable(_) => 2,
            LuaUnionType::Multi(types) => types.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn into_vec(&self) -> Vec<LuaType> {
        match self {
            LuaUnionType::Nullable(ty) => vec![ty.clone(), LuaType::Nil],
            LuaUnionType::Multi(types) => types.clone(),
        }
    }

    pub(crate) fn into_vec_owned(self) -> Vec<LuaType> {
        match self {
            LuaUnionType::Nullable(ty) => vec![ty, LuaType::Nil],
            LuaUnionType::Multi(types) => types,
        }
    }

    /// Whether a union member's position carries no meaning.
    ///
    /// Callables are matched and rendered in declaration order, and template
    /// refs drive `` `T` ``|T dispatch, so a union containing either keeps the
    /// order it was built with.
    pub(crate) fn is_order_insensitive_member(typ: &LuaType) -> bool {
        !matches!(
            typ,
            LuaType::Signature(_)
                | LuaType::DocFunction(_)
                | LuaType::TplRef(_)
                | LuaType::StrTplRef(_)
                | LuaType::ConstTplRef(_)
        )
    }

    /// Borrowing iterator over the union members. Zero-allocation alternative to
    /// [`into_vec`](Self::into_vec) for the common case of iterating the members
    /// without needing to own them. For `Nullable(T)` it yields `T` then `nil`.
    pub fn types(&self) -> UnionTypeIter<'_> {
        match self {
            LuaUnionType::Nullable(ty) => UnionTypeIter::Nullable {
                ty: Some(ty),
                nil_yielded: false,
            },
            LuaUnionType::Multi(types) => UnionTypeIter::Multi(types.iter()),
        }
    }

    #[allow(unused, clippy::wrong_self_convention)]
    pub(crate) fn into_set(&self) -> HashSet<LuaType> {
        match self {
            LuaUnionType::Nullable(ty) => {
                let mut set = HashSet::new();
                set.insert(ty.clone());
                set.insert(LuaType::Nil);
                set
            }
            LuaUnionType::Multi(types) => types.clone().into_iter().collect(),
        }
    }

    pub fn contain_tpl(&self) -> bool {
        match self {
            LuaUnionType::Nullable(ty) => ty.contain_tpl(),
            LuaUnionType::Multi(types) => types.iter().any(|t| t.contain_tpl()),
        }
    }

    pub fn is_nullable(&self) -> bool {
        match self {
            LuaUnionType::Nullable(_) => true,
            LuaUnionType::Multi(types) => types.iter().any(|t| t.is_nullable()),
        }
    }

    /// An `unknown` arm is a type that has not settled yet, not a statement that
    /// the value may be absent, so it never makes the union optional on its own.
    pub fn is_optional(&self) -> bool {
        match self {
            LuaUnionType::Nullable(_) => true,
            LuaUnionType::Multi(types) => types
                .iter()
                .any(|t| !matches!(t, LuaType::Unknown) && t.is_optional()),
        }
    }

    pub fn is_always_truthy(&self) -> bool {
        match self {
            LuaUnionType::Nullable(_) => false,
            LuaUnionType::Multi(types) => types.iter().all(|t| t.is_always_truthy()),
        }
    }

    pub fn is_always_falsy(&self) -> bool {
        match self {
            LuaUnionType::Nullable(f) => f.is_always_falsy(),
            LuaUnionType::Multi(types) => types.iter().all(|t| t.is_always_falsy()),
        }
    }
}

/// Borrowing iterator over the members of a [`LuaUnionType`], produced by
/// [`LuaUnionType::types`]. Avoids the `into_vec` clone in hot inference and
/// dynamic-field scans.
pub enum UnionTypeIter<'a> {
    Nullable {
        ty: Option<&'a LuaType>,
        nil_yielded: bool,
    },
    Multi(std::slice::Iter<'a, LuaType>),
}

impl<'a> Iterator for UnionTypeIter<'a> {
    type Item = &'a LuaType;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            UnionTypeIter::Nullable { ty, nil_yielded } => {
                if let Some(t) = ty.take() {
                    Some(t)
                } else if !*nil_yielded {
                    *nil_yielded = true;
                    const NIL: LuaType = LuaType::Nil;
                    Some(&NIL)
                } else {
                    None
                }
            }
            UnionTypeIter::Multi(iter) => iter.next(),
        }
    }
}

impl From<LuaUnionType> for LuaType {
    fn from(t: LuaUnionType) -> Self {
        LuaType::Union(t.into())
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaIntersectionType {
    types: Vec<LuaType>,
}

impl TypeVisitTrait for LuaIntersectionType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for ty in &self.types {
            ty.visit_type(f);
        }
    }
}

impl LuaIntersectionType {
    pub fn new(types: Vec<LuaType>) -> Self {
        Self { types }
    }

    pub fn get_types(&self) -> &[LuaType] {
        &self.types
    }

    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn into_types(&self) -> Vec<LuaType> {
        self.types.clone()
    }

    pub fn contain_tpl(&self) -> bool {
        self.types.iter().any(|t| t.contain_tpl())
    }
}

impl From<LuaIntersectionType> for LuaType {
    fn from(t: LuaIntersectionType) -> Self {
        LuaType::Intersection(t.into())
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaMergedTableType {
    types: Vec<LuaType>,
}

impl TypeVisitTrait for LuaMergedTableType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for ty in &self.types {
            ty.visit_type(f);
        }
    }
}

/// Appends `types` to `out`, replacing every nested merged table by its own
/// components so the result is the set of tables actually being merged.
fn flatten_merged_tables(types: &[LuaType], out: &mut Vec<LuaType>) {
    for typ in types {
        match typ {
            LuaType::MergedTable(nested) => flatten_merged_tables(nested.get_types(), out),
            _ => out.push(typ.clone()),
        }
    }
}

impl LuaMergedTableType {
    /// Builds a merged table, normalising it to the flat, ordered set of
    /// the tables it is written from.
    pub fn new(types: Vec<LuaType>) -> Self {
        let mut types = if types
            .iter()
            .any(|typ| matches!(typ, LuaType::MergedTable(_)))
        {
            let mut flattened = Vec::with_capacity(types.len());
            flatten_merged_tables(&types, &mut flattened);
            flattened
        } else {
            types
        };
        types.sort_by_key(lua_type_sort_key);
        types.dedup();
        Self { types }
    }

    pub fn get_types(&self) -> &[LuaType] {
        &self.types
    }

    pub fn contain_tpl(&self) -> bool {
        self.types.iter().any(|t| t.contain_tpl())
    }
}

impl From<LuaMergedTableType> for LuaType {
    fn from(t: LuaMergedTableType) -> Self {
        LuaType::MergedTable(t.into())
    }
}

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub enum LuaAliasCallKind {
    KeyOf,
    Index,
    Extends,
    Add,
    Sub,
    Select,
    Unpack,
    RawGet,
    Merge,
    Split,
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaAliasCallType {
    call_kind: LuaAliasCallKind,
    operand: Vec<LuaType>,
}

impl TypeVisitTrait for LuaAliasCallType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for t in &self.operand {
            t.visit_type(f);
        }
    }
}

impl LuaAliasCallType {
    pub fn new(call_kind: LuaAliasCallKind, operand: Vec<LuaType>) -> Self {
        Self { call_kind, operand }
    }

    pub fn get_operands(&self) -> &Vec<LuaType> {
        &self.operand
    }

    pub fn get_call_kind(&self) -> LuaAliasCallKind {
        self.call_kind
    }

    pub fn contain_tpl(&self) -> bool {
        self.operand.iter().any(|t| t.contain_tpl())
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaGenericType {
    base: LuaTypeDeclId,
    params: Vec<LuaType>,
    holders: TypeHolders,
}

impl TypeVisitTrait for LuaGenericType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for param in &self.params {
            param.visit_type(f);
        }
    }
}

impl LuaGenericType {
    pub fn new(base: LuaTypeDeclId, params: Vec<LuaType>) -> Self {
        Self {
            base,
            params,
            holders: TypeHolders::default(),
        }
    }

    pub fn get_base_type(&self) -> LuaType {
        LuaType::Ref(self.base.clone())
    }

    pub fn get_base_type_id(&self) -> LuaTypeDeclId {
        self.base.clone()
    }

    pub fn get_base_type_id_ref(&self) -> &LuaTypeDeclId {
        &self.base
    }

    pub fn get_params(&self) -> &Vec<LuaType> {
        &self.params
    }

    pub fn contain_tpl(&self) -> bool {
        self.params.iter().any(|t| t.contain_tpl())
    }
}

/// `table<K, V>`.
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaTableGenericType {
    params: Vec<LuaType>,
    holders: TypeHolders,
}

impl LuaTableGenericType {
    pub fn new(params: Vec<LuaType>) -> Self {
        Self {
            params,
            holders: TypeHolders::default(),
        }
    }
}

impl Deref for LuaTableGenericType {
    type Target = Vec<LuaType>;

    fn deref(&self) -> &Self::Target {
        &self.params
    }
}

impl From<LuaTableGenericType> for LuaType {
    fn from(t: LuaTableGenericType) -> Self {
        LuaType::TableGeneric(t.into())
    }
}

impl From<LuaGenericType> for LuaType {
    fn from(t: LuaGenericType) -> Self {
        LuaType::Generic(t.into())
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum VariadicType {
    Multi(Vec<LuaType>),
    Base(LuaType),
}

impl TypeVisitTrait for VariadicType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        match self {
            VariadicType::Multi(types) => {
                for ty in types {
                    ty.visit_type(f);
                }
            }
            VariadicType::Base(t) => t.visit_type(f),
        }
    }
}

impl VariadicType {
    /// The value stored in a slot that `ty` fills. A spread marker collapses
    /// to the first value it contributes, since a slot holds a value, not a
    /// pack.
    fn slot_type(ty: &LuaType) -> Option<&LuaType> {
        match ty {
            LuaType::Variadic(variadic) => variadic.get_type(0),
            _ => Some(ty),
        }
    }

    /// The value types each position of this spread holds: `Base(t)` is `t`
    /// at every position, `Multi` lists each element with nested spreads
    /// collapsed to the values they contribute.
    pub fn element_types(&self) -> Vec<&LuaType> {
        match self {
            VariadicType::Base(t) => Self::slot_type(t).into_iter().collect(),
            VariadicType::Multi(types) => types
                .iter()
                .flat_map(|t| match t {
                    LuaType::Variadic(variadic) => variadic.element_types(),
                    _ => vec![t],
                })
                .collect(),
        }
    }

    pub fn get_type(&self, idx: usize) -> Option<&LuaType> {
        match self {
            VariadicType::Multi(types) => {
                let types_len = types.len();
                if types_len == 0 {
                    return None;
                }

                // If the index exceeds the range, return the last element
                if idx + 1 < types.len() {
                    Self::slot_type(&types[idx])
                } else {
                    let last_idx = types_len - 1;
                    let last_ty = &types[last_idx];
                    let offset = idx - last_idx;
                    if let LuaType::Variadic(variadic) = last_ty {
                        variadic.get_type(offset)
                    } else if offset == 0 {
                        Some(last_ty)
                    } else {
                        None
                    }
                }
            }
            VariadicType::Base(t) => Self::slot_type(t),
        }
    }

    pub fn get_new_variadic_from(&self, idx: usize) -> VariadicType {
        match self {
            VariadicType::Multi(types) => {
                if types.is_empty() {
                    return VariadicType::Multi(Vec::new());
                }

                let mut new_types = Vec::new();
                if idx < types.len() {
                    new_types.extend_from_slice(&types[idx..]);
                } else {
                    let last = types.len() - 1;
                    if let LuaType::Variadic(multi) = &types[last] {
                        let rest_offset = idx - last;
                        return multi.get_new_variadic_from(rest_offset);
                    }
                }

                VariadicType::Multi(new_types)
            }
            VariadicType::Base(t) => VariadicType::Base(t.clone()),
        }
    }

    pub fn contain_tpl(&self) -> bool {
        match self {
            VariadicType::Multi(types) => types.iter().any(|t| t.contain_tpl()),
            VariadicType::Base(t) => t.contain_tpl(),
        }
    }

    /// Gets the minimum length of the variadic parameters; returns None if they have unbounded length
    pub fn get_min_len(&self) -> Option<usize> {
        match self {
            VariadicType::Base(_) => None,
            VariadicType::Multi(types) => {
                let mut total_len = 0;
                for t in types {
                    if let LuaType::Variadic(variadic) = t {
                        let len = match variadic.get_min_len() {
                            Some(len) => len,
                            None => return Some(total_len),
                        };
                        total_len += len;
                    } else {
                        total_len += 1;
                    }
                }
                Some(total_len)
            }
        }
    }

    /// Gets the maximum length of the variadic parameters; returns None if they have unbounded length
    pub fn get_max_len(&self) -> Option<usize> {
        match self {
            VariadicType::Base(_) => None,
            VariadicType::Multi(types) => {
                let mut total_len = 0;
                for t in types {
                    if let LuaType::Variadic(variadic) = t {
                        let len = variadic.get_max_len()?;
                        total_len += len;
                    } else {
                        total_len += 1;
                    }
                }
                Some(total_len)
            }
        }
    }
}

/// How the table an instance stands for relates to its base type.
#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq, Default)]
pub enum LuaInstanceKind {
    /// A value of the base type: fields written on it belong to the base.
    #[default]
    Shared,
    /// A table one call of a function built from the constructor the base
    /// names. Fields written on it are its own; the constructor's other
    /// tables and the function's own code, which sees any of them, see them
    /// through the base.
    Made,
    /// A copy one call made of the base table: it starts with the base's
    /// contents and writes to it never reach the base.
    Copy,
}

#[derive(Debug, Clone, Eq)]
pub struct LuaInstanceType {
    base: LuaType,
    range: InFiled<TextRange>,
    kind: LuaInstanceKind,
}

impl std::hash::Hash for LuaInstanceType {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.base.hash(state);
        self.range.hash(state);
        self.kind.hash(state);
    }
}

impl PartialEq for LuaInstanceType {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.range == other.range && self.kind == other.kind && self.base == other.base
    }
}

impl TypeVisitTrait for LuaInstanceType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        self.base.visit_type(f);
    }
}

impl LuaInstanceType {
    pub fn new(base: LuaType, range: InFiled<TextRange>) -> Self {
        Self::with_kind(base, range, LuaInstanceKind::Shared)
    }

    pub fn with_kind(base: LuaType, range: InFiled<TextRange>, kind: LuaInstanceKind) -> Self {
        Self { base, range, kind }
    }

    /// The same table seen through `base`.
    pub fn rebased(&self, base: LuaType) -> Self {
        Self::with_kind(base, self.range.clone(), self.kind)
    }

    pub fn get_kind(&self) -> LuaInstanceKind {
        self.kind
    }

    pub fn get_base(&self) -> &LuaType {
        &self.base
    }

    pub fn get_range(&self) -> &InFiled<TextRange> {
        &self.range
    }
}

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub enum GenericTplId {
    Type(u32),
    Func(u32),
}

impl GenericTplId {
    pub fn get_idx(&self) -> usize {
        match self {
            GenericTplId::Type(idx) => *idx as usize,
            GenericTplId::Func(idx) => *idx as usize,
        }
    }

    pub fn is_func(&self) -> bool {
        matches!(self, GenericTplId::Func(_))
    }

    pub fn is_type(&self) -> bool {
        matches!(self, GenericTplId::Type(_))
    }

    pub fn with_idx(&self, idx: u32) -> Self {
        match self {
            GenericTplId::Type(_) => GenericTplId::Type(idx),
            GenericTplId::Func(_) => GenericTplId::Func(idx),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericTpl {
    tpl_id: GenericTplId,
    name: ArcIntern<SmolStr>,
    constraint: Option<LuaType>,
}

impl GenericTpl {
    pub fn new(
        tpl_id: GenericTplId,
        name: ArcIntern<SmolStr>,
        constraint: Option<LuaType>,
    ) -> Self {
        Self {
            tpl_id,
            name,
            constraint,
        }
    }

    pub fn get_tpl_id(&self) -> GenericTplId {
        self.tpl_id
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_constraint(&self) -> Option<&LuaType> {
        self.constraint.as_ref()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LuaStringTplType {
    prefix: ArcIntern<String>,
    tpl_id: GenericTplId,
    name: ArcIntern<String>,
    suffix: ArcIntern<String>,
    constraint: Option<LuaType>,
}

impl LuaStringTplType {
    pub fn new(
        prefix: &str,
        name: &str,
        tpl_id: GenericTplId,
        suffix: &str,
        constraint: Option<LuaType>,
    ) -> Self {
        Self {
            prefix: ArcIntern::new(prefix.to_string()),
            tpl_id,
            name: ArcIntern::new(name.to_string()),
            suffix: ArcIntern::new(suffix.to_string()),
            constraint,
        }
    }

    pub fn get_prefix(&self) -> &str {
        &self.prefix
    }

    pub fn get_tpl_id(&self) -> GenericTplId {
        self.tpl_id
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_suffix(&self) -> &str {
        &self.suffix
    }

    pub fn get_constraint(&self) -> Option<&LuaType> {
        self.constraint.as_ref()
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaMultiLineUnion {
    unions: Vec<(LuaType, Option<String>)>,
}

impl TypeVisitTrait for LuaMultiLineUnion {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for (t, _) in &self.unions {
            t.visit_type(f);
        }
    }
}

impl LuaMultiLineUnion {
    pub fn new(unions: Vec<(LuaType, Option<String>)>) -> Self {
        Self { unions }
    }

    pub fn get_unions(&self) -> &[(LuaType, Option<String>)] {
        &self.unions
    }

    pub fn to_union(&self) -> LuaType {
        let mut types = Vec::new();
        for (t, _) in &self.unions {
            types.push(t.clone());
        }

        LuaType::Union(Arc::new(LuaUnionType::from_vec(types)))
    }

    pub fn contain_tpl(&self) -> bool {
        self.unions.iter().any(|(t, _)| t.contain_tpl())
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaArrayType {
    base: LuaType,
    len: LuaArrayLen,
    holders: TypeHolders,
}

impl TypeVisitTrait for LuaArrayType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        self.base.visit_type(f);
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum LuaArrayLen {
    None,
    /// A callback's proven minimum length; elements beyond it can be absent.
    CallbackMin(i64),
    Max(i64),
}

impl LuaArrayType {
    pub fn new(base: LuaType, len: LuaArrayLen) -> Self {
        Self {
            base,
            len,
            holders: TypeHolders::default(),
        }
    }

    pub(crate) fn with_min_len(&self, min: i64) -> Self {
        let len = match self.len {
            LuaArrayLen::CallbackMin(previous) => LuaArrayLen::CallbackMin(previous.max(min)),
            _ => LuaArrayLen::Max(min),
        };
        Self {
            len,
            ..self.clone()
        }
    }

    pub fn from_base_type(base: LuaType) -> Self {
        Self::new(base, LuaArrayLen::None)
    }

    pub fn get_base(&self) -> &LuaType {
        &self.base
    }

    pub fn get_len(&self) -> &LuaArrayLen {
        &self.len
    }

    pub fn contain_tpl(&self) -> bool {
        self.base.contain_tpl()
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaAttributeType {
    params: Vec<(String, Option<LuaType>)>,
}

impl TypeVisitTrait for LuaAttributeType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        for (_, t) in &self.params {
            if let Some(t) = t {
                t.visit_type(f);
            }
        }
    }
}

impl LuaAttributeType {
    pub fn new(params: Vec<(String, Option<LuaType>)>) -> Self {
        Self { params }
    }

    pub fn get_params(&self) -> &[(String, Option<LuaType>)] {
        &self.params
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaConditionalType {
    condition: LuaType,
    true_type: LuaType,
    false_type: LuaType,
    /// infer parameter declarations, visible only within the scope of true_type
    infer_params: Vec<GenericParam>,
    pub has_new: bool,
}

impl TypeVisitTrait for LuaConditionalType {
    fn visit_type<F>(&self, f: &mut F)
    where
        F: FnMut(&LuaType),
    {
        self.condition.visit_type(f);
        self.true_type.visit_type(f);
        self.false_type.visit_type(f);
    }
}

impl LuaConditionalType {
    pub fn new(
        condition: LuaType,
        true_type: LuaType,
        false_type: LuaType,
        infer_params: Vec<GenericParam>,
        has_new: bool,
    ) -> Self {
        Self {
            condition,
            true_type,
            false_type,
            infer_params,
            has_new,
        }
    }

    pub fn get_condition(&self) -> &LuaType {
        &self.condition
    }

    pub fn get_true_type(&self) -> &LuaType {
        &self.true_type
    }

    pub fn get_false_type(&self) -> &LuaType {
        &self.false_type
    }

    pub fn get_infer_params(&self) -> &[GenericParam] {
        &self.infer_params
    }

    pub fn contain_tpl(&self) -> bool {
        self.condition.contain_tpl()
            || self.true_type.contain_tpl()
            || self.false_type.contain_tpl()
    }
}

impl From<LuaConditionalType> for LuaType {
    fn from(t: LuaConditionalType) -> Self {
        LuaType::Conditional(Arc::new(t))
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct LuaMappedType {
    pub param: (GenericTplId, GenericParam),
    pub value: LuaType,
    pub is_readonly: bool,
    pub is_optional: bool,
}

impl LuaMappedType {
    pub fn new(
        param: (GenericTplId, GenericParam),
        value: LuaType,
        is_readonly: bool,
        is_optional: bool,
    ) -> Self {
        Self {
            param,
            value,
            is_readonly,
            is_optional,
        }
    }
}

/// See [`lua_type_sort_key`].
pub(crate) type LuaTypeSortKey = (u8, u64, Option<Arc<[u64]>>);

/// Produces a deterministic sort key for `LuaType` variants, the canonical
/// order of an order-insensitive union's members.
///
/// The key is `(discriminant_ordinal, variant_detail, positions)`: the detail
/// tells same-variant entries apart, and a composite type that names
/// positions is told apart by its content without them, then by those
/// positions file-major. An edit moves one file's positions without
/// reordering them, so the order survives remapping.
pub(crate) fn lua_type_sort_key(ty: &LuaType) -> LuaTypeSortKey {
    let (detail, positions) = lua_type_sort_detail(ty);
    (lua_type_sort_ordinal(ty), detail, positions)
}

/// The discriminant half of [`lua_type_sort_key`], on its own.
///
/// Callers that only compare variants pay nothing for the detail half, which
/// for the complex variants means hashing a `Debug` rendering of the type.
pub(crate) fn lua_type_sort_ordinal(ty: &LuaType) -> u8 {
    match ty {
        LuaType::Nil => 0,
        LuaType::Boolean => 1,
        LuaType::BooleanConst(_) => 2,
        LuaType::DocBooleanConst(_) => 3,
        LuaType::Integer => 4,
        LuaType::IntegerConst(_) => 5,
        LuaType::DocIntegerConst(_) => 6,
        LuaType::Number => 7,
        LuaType::FloatConst(_) => 8,
        LuaType::String => 9,
        LuaType::StringConst(_) => 10,
        LuaType::DocStringConst(_) => 11,
        LuaType::Table => 12,
        LuaType::TableConst(_) => 13,
        LuaType::TableOf(_) => 14,
        LuaType::Userdata => 15,
        LuaType::Function => 16,
        LuaType::DocFunction(_) => 17,
        LuaType::Thread => 18,
        LuaType::SelfInfer => 19,
        LuaType::Global => 20,
        LuaType::Never => 21,
        LuaType::Unknown => 22,
        LuaType::Any => 23,
        LuaType::Io => 24,
        LuaType::Ref(_) => 25,
        LuaType::Def(_) => 26,
        LuaType::Array(_) => 27,
        LuaType::Tuple(_) => 28,
        LuaType::Object(_) => 29,
        LuaType::Union(_) => 30,
        LuaType::Intersection(_) => 31,
        LuaType::MergedTable(_) => 32,
        LuaType::Generic(_) => 33,
        LuaType::TableGeneric(_) => 34,
        LuaType::TplRef(_) => 35,
        LuaType::StrTplRef(_) => 36,
        LuaType::Variadic(_) => 37,
        LuaType::Signature(_) => 38,
        LuaType::Instance(_) => 39,
        LuaType::Namespace(_) => 40,
        LuaType::Call(_) => 41,
        LuaType::MultiLineUnion(_) => 42,
        LuaType::TypeGuard(_) => 43,
        LuaType::ConstTplRef(_) => 44,
        LuaType::Language(_) => 45,
        LuaType::ModuleRef(_) => 46,
        LuaType::DocAttribute(_) => 47,
        LuaType::Conditional(_) => 48,
        LuaType::ConditionalInfer(_) => 49,
        LuaType::Mapped(_) => 50,
    }
}

// For same-variant tiebreaking, use a deterministic identity value.
// Copy types use their value; Arc-wrapped types use content hashing
// for determinism (pointer addresses vary across runs/edits).
fn lua_type_sort_detail(ty: &LuaType) -> (u64, Option<Arc<[u64]>>) {
    let detail = match ty {
        LuaType::BooleanConst(b) => *b as u64,
        LuaType::IntegerConst(n) => *n as u64,
        LuaType::DocIntegerConst(n) => *n as u64,
        LuaType::FloatConst(f) => f.to_bits(),
        LuaType::DocBooleanConst(b) => *b as u64,
        // String-like: hash the content for determinism
        LuaType::StringConst(s) | LuaType::DocStringConst(s) => hash_str_content(s.as_str()),
        LuaType::Ref(id) | LuaType::Def(id) => hash_str_content(id.get_name()),
        // File-major, like `TableConst`: an edit moves one file's positions
        // without reordering them, so the order survives remapping.
        LuaType::Signature(id) => {
            ((id.get_file_id().id as u64) << 32) | (u32::from(id.get_position()) as u64)
        }
        LuaType::ModuleRef(id) => id.id as u64,
        LuaType::Namespace(s) | LuaType::Language(s) | LuaType::ConditionalInfer(s) => {
            hash_str_content(s.as_str())
        }
        LuaType::TableConst(filed) => {
            ((filed.file_id.id as u64) << 32) | (u32::from(filed.value.start()) as u64)
        }
        // Singleton variants: can never appear twice in a HashSet-derived union
        // (LuaType derives Eq+Hash), so tiebreaking detail is unnecessary.
        LuaType::Nil
        | LuaType::Boolean
        | LuaType::Integer
        | LuaType::Number
        | LuaType::String
        | LuaType::Table
        | LuaType::Userdata
        | LuaType::Function
        | LuaType::Thread
        | LuaType::SelfInfer
        | LuaType::Global
        | LuaType::Never
        | LuaType::Unknown
        | LuaType::Any
        | LuaType::Io => 0,
        // Complex types: their content apart from the positions they name,
        // then those positions, file-major like `TableConst`.
        _ => return memoized_content_detail(ty),
    };
    (detail, None)
}

/// A complex type's content hashed apart from the positions it names, and
/// those positions.
fn content_detail(ty: &LuaType) -> (u64, Option<Arc<[u64]>>) {
    let (hash, positions) = crate::db_index::derivation::hash_apart_from_positions(ty);
    (hash, (!positions.is_empty()).then(|| positions.into()))
}

/// [`content_detail`], computed once per allocation.
///
/// Hashing a whole type is the expensive half of the sort key, and a union
/// re-sorts the same members on every rebuild. The detail is a pure function
/// of the type's contents, which are immutable, so it is cached against the
/// identity of the allocation the type points at. The cache owns a clone of
/// the type, which keeps that allocation alive: no other live type can reuse
/// the address while it is a key, and dropping an entry drops the type with
/// it. Nothing derived from the address leaves this function.
/// Entries are dropped wholesale rather than individually, so a session that
/// churns through types cannot grow the cache without bound.
const TYPE_DETAIL_MEMO_CAPACITY: usize = 4096;

thread_local! {
    static TYPE_DETAIL_MEMO: std::cell::RefCell<
        rustc_hash::FxHashMap<(u8, usize), (LuaType, (u64, Option<Arc<[u64]>>))>,
    > = Default::default();
}

pub(crate) fn clear_type_detail_memo() {
    TYPE_DETAIL_MEMO.with(|memo| {
        let mut memo = memo.borrow_mut();
        memo.clear();
        memo.shrink_to_fit();
    });
}

fn memoized_content_detail(ty: &LuaType) -> (u64, Option<Arc<[u64]>>) {
    let Some(address) = payload_address(ty) else {
        return content_detail(ty);
    };
    // Two variants can wrap the same allocation (`TplRef` and `ConstTplRef`),
    // and they hash differently.
    let id = (lua_type_sort_ordinal(ty), address);

    TYPE_DETAIL_MEMO.with(|memo| {
        if let Some((_, detail)) = memo.borrow().get(&id) {
            return detail.clone();
        }
        let detail = content_detail(ty);
        let mut memo = memo.borrow_mut();
        if memo.len() >= TYPE_DETAIL_MEMO_CAPACITY {
            memo.clear();
        }
        memo.insert(id, (ty.clone(), detail.clone()));
        detail
    })
}

/// The payload address retained by cloning the type, or `None` otherwise.
fn payload_address(ty: &LuaType) -> Option<usize> {
    fn addr<T>(ptr: *const T) -> usize {
        ptr as usize
    }

    Some(match ty {
        LuaType::Array(a) => addr(Arc::as_ptr(a)),
        LuaType::Tuple(a) => addr(Arc::as_ptr(a)),
        LuaType::DocFunction(a) => addr(Arc::as_ptr(a)),
        LuaType::Object(a) => addr(Arc::as_ptr(a)),
        LuaType::Union(a) => addr(Arc::as_ptr(a)),
        LuaType::Intersection(a) => addr(Arc::as_ptr(a)),
        LuaType::MergedTable(a) => addr(Arc::as_ptr(a)),
        LuaType::Generic(a) => addr(Arc::as_ptr(a)),
        LuaType::TableGeneric(a) => addr(Arc::as_ptr(a)),
        LuaType::TplRef(a) | LuaType::ConstTplRef(a) => addr(Arc::as_ptr(a)),
        LuaType::StrTplRef(a) => addr(Arc::as_ptr(a)),
        LuaType::Variadic(a) => addr(Arc::as_ptr(a)),
        LuaType::Instance(a) => addr(Arc::as_ptr(a)),
        LuaType::Call(a) => addr(Arc::as_ptr(a)),
        LuaType::MultiLineUnion(a) => addr(Arc::as_ptr(a)),
        LuaType::TypeGuard(a) => addr(Arc::as_ptr(a)),
        LuaType::DocAttribute(a) => addr(Arc::as_ptr(a)),
        LuaType::Conditional(a) => addr(Arc::as_ptr(a)),
        LuaType::Mapped(a) => addr(Arc::as_ptr(a)),
        LuaType::TableOf(_) => return None,
        _ => return None,
    })
}

/// Deterministic hash of a string's content for use as a sort key detail.
/// Uses `DefaultHasher` which produces consistent results within a single run
/// and is deterministic for identical input strings.
fn hash_str_content(s: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    s.hash(&mut h);
    h.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::GenericParam;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    fn hash_of(ty: &LuaType) -> u64 {
        let mut hasher = DefaultHasher::new();
        ty.hash(&mut hasher);
        hasher.finish()
    }

    #[test]
    fn signed_float_zeros_hash_equal_but_keep_distinct_fingerprints() {
        let positive = LuaType::FloatConst(0.0);
        let negative = LuaType::FloatConst(-0.0);
        assert_eq!(positive, negative);
        assert_eq!(hash_of(&positive), hash_of(&negative));
        assert_ne!(
            crate::db_index::derivation::fingerprint_of(&positive),
            crate::db_index::derivation::fingerprint_of(&negative)
        );
    }

    fn union_of(members: impl IntoIterator<Item = LuaType>) -> LuaUnionType {
        LuaUnionType::from_multi_unchecked(members.into_iter().collect())
    }

    fn integers(values: impl IntoIterator<Item = i64>) -> LuaUnionType {
        union_of(values.into_iter().map(LuaType::IntegerConst))
    }

    /// A memo keyed by a union answers only for its member order: a value
    /// built from one order is never handed to a lookup of another.
    #[test]
    fn unions_with_the_same_members_in_another_order_differ() {
        let union = union_of([LuaType::String, LuaType::Integer, LuaType::Boolean]);
        let reordered = union_of([LuaType::Boolean, LuaType::String, LuaType::Integer]);
        let large = integers(0..40);
        let large_reordered = integers((0..40).rev());

        assert_eq!(
            (
                union == union.clone(),
                union == reordered,
                large == large_reordered
            ),
            (true, false, false)
        );
    }

    #[test]
    fn structural_union_flattens_nested_owned_members_in_order() {
        let template = LuaType::TplRef(Arc::new(GenericTpl::new(
            GenericTplId::Type(3),
            ArcIntern::new(SmolStr::new("T")),
            None,
        )));
        let nested = LuaType::Union(
            LuaUnionType::from_multi_unchecked(vec![template.clone(), LuaType::String]).into(),
        );

        let LuaType::Union(union) = LuaType::from_vec_structural(vec![nested, LuaType::Nil]) else {
            panic!("expected a flattened union");
        };

        assert_eq!(
            union.types().cloned().collect::<Vec<_>>(),
            vec![template, LuaType::String, LuaType::Nil]
        );
    }

    #[test]
    fn declared_union_preserves_order_sensitive_member_order() {
        let template = LuaType::TplRef(Arc::new(GenericTpl::new(
            GenericTplId::Type(3),
            ArcIntern::new(SmolStr::new("T")),
            None,
        )));
        let declared = LuaType::from_vec(vec![template.clone(), LuaType::String]);

        let LuaType::Union(union) = declared else {
            panic!("expected a declared union");
        };

        assert_eq!(
            union.types().cloned().collect::<Vec<_>>(),
            vec![template, LuaType::String]
        );
    }

    #[test]
    fn inferred_union_order_is_independent_of_input_order() {
        let template = LuaType::TplRef(Arc::new(GenericTpl::new(
            GenericTplId::Type(3),
            ArcIntern::new(SmolStr::new("T")),
            None,
        )));
        let forward = LuaType::from_inferred_vec(vec![template.clone(), LuaType::String]);
        let reverse = LuaType::from_inferred_vec(vec![LuaType::String, template]);

        assert_eq!(forward, reverse);
    }

    #[test]
    fn inferred_union_preserves_absorption_and_nullable_nil() {
        assert_eq!(
            LuaType::from_inferred_vec(vec![
                LuaType::IntegerConst(1),
                LuaType::Integer,
                LuaType::Nil
            ]),
            LuaType::Union(LuaUnionType::Nullable(LuaType::Integer).into())
        );
    }

    /// `k1 == k2` must imply `hash(k1) == hash(k2)`, for separately
    /// allocated values.
    #[test]
    fn content_equal_types_hash_equal() {
        let builders: Vec<(&str, fn() -> LuaType)> = vec![
            ("TplRef", || {
                LuaType::TplRef(Arc::new(GenericTpl::new(
                    GenericTplId::Type(3),
                    ArcIntern::new(SmolStr::new("T")),
                    Some(LuaType::String),
                )))
            }),
            ("ConstTplRef", || {
                LuaType::ConstTplRef(Arc::new(GenericTpl::new(
                    GenericTplId::Func(1),
                    ArcIntern::new(SmolStr::new("K")),
                    None,
                )))
            }),
            ("Array", || {
                LuaType::Array(Arc::new(LuaArrayType::from_base_type(LuaType::String)))
            }),
            ("StrTplRef", || {
                LuaType::StrTplRef(Arc::new(LuaStringTplType::new(
                    "pre",
                    "T",
                    GenericTplId::Type(0),
                    "suf",
                    None,
                )))
            }),
            ("Variadic::Multi", || {
                LuaType::Variadic(Arc::new(VariadicType::Multi(vec![
                    LuaType::String,
                    LuaType::Integer,
                ])))
            }),
            ("Variadic::Base", || {
                LuaType::Variadic(Arc::new(VariadicType::Base(LuaType::Number)))
            }),
            ("MultiLineUnion", || {
                LuaType::MultiLineUnion(Arc::new(LuaMultiLineUnion::new(vec![
                    (
                        LuaType::DocStringConst(ArcIntern::new(SmolStr::new("a"))),
                        None,
                    ),
                    (
                        LuaType::DocStringConst(ArcIntern::new(SmolStr::new("b"))),
                        None,
                    ),
                ])))
            }),
            ("TypeGuard", || {
                LuaType::TypeGuard(Arc::new(LuaType::String))
            }),
            ("Union::Nullable", || {
                LuaType::Union(Arc::new(LuaUnionType::Nullable(LuaType::String)))
            }),
            ("Union::Multi", || {
                LuaType::Union(Arc::new(LuaUnionType::from_vec(vec![
                    LuaType::String,
                    LuaType::Integer,
                    LuaType::Boolean,
                ])))
            }),
            ("Object", || {
                LuaType::Object(Arc::new(LuaObjectType::new(vec![(
                    LuaIndexAccessKey::String(SmolStr::new("field")),
                    LuaType::String,
                )])))
            }),
            ("Intersection", || {
                LuaType::Intersection(Arc::new(LuaIntersectionType::new(vec![
                    LuaType::String,
                    LuaType::Integer,
                ])))
            }),
            ("Generic", || {
                LuaType::Generic(Arc::new(LuaGenericType::new(
                    LuaTypeDeclId::global("Box"),
                    vec![LuaType::String],
                )))
            }),
            ("TableGeneric", || {
                LuaTableGenericType::new(vec![LuaType::String, LuaType::Integer]).into()
            }),
            ("Conditional", || {
                LuaType::Conditional(Arc::new(LuaConditionalType::new(
                    LuaType::String,
                    LuaType::Integer,
                    LuaType::Number,
                    vec![],
                    false,
                )))
            }),
            ("Mapped", || {
                LuaType::Mapped(Arc::new(LuaMappedType::new(
                    (
                        GenericTplId::Type(0),
                        GenericParam::new(SmolStr::new("K"), None, None),
                    ),
                    LuaType::String,
                    false,
                    false,
                )))
            }),
        ];

        for (name, build) in builders {
            let (left, right) = (build(), build());
            assert_eq!(left, right, "{name} builders disagreed");
            assert_eq!(
                hash_of(&left),
                hash_of(&right),
                "{name} hashed its allocation, not its contents"
            );
        }
    }

    /// The sort key's content detail is memoised against the address of the
    /// type's allocation, which only holds while the cache pins that
    /// allocation: two equal types allocated apart still key alike, and two
    /// variants sharing one allocation still key apart.
    #[test]
    fn memoised_sort_keys_follow_contents_not_allocations() {
        let build = || LuaTableGenericType::new(vec![LuaType::String, LuaType::Integer]).into();
        let (left, right) = (build(), build());
        assert_eq!(lua_type_sort_key(&left), lua_type_sort_key(&right));
        assert_eq!(
            lua_type_sort_key(&left).1,
            content_detail(&left).0,
            "memoised detail drifted from the hash it caches"
        );

        let shared = Arc::new(GenericTpl::new(
            GenericTplId::Type(3),
            ArcIntern::new(SmolStr::new("T")),
            None,
        ));
        assert_ne!(
            lua_type_sort_key(&LuaType::TplRef(shared.clone())).1,
            lua_type_sort_key(&LuaType::ConstTplRef(shared)).1
        );
    }

    /// An edit moves the signatures of one file and an inferred union keeps
    /// its member order through the remap, so the canonical order has to
    /// survive such a move and must not hang on the order members came in.
    #[test]
    fn inferred_unions_order_signatures_independent_of_edits_and_arrival() {
        let signature = |file: u32, position: u32| {
            LuaType::Signature(crate::LuaSignatureId::new(
                crate::FileId::new(file),
                position.into(),
            ))
        };
        let members = |types: Vec<LuaType>| -> Vec<LuaType> {
            match LuaType::from_inferred_vec(types) {
                LuaType::Union(union) => union.into_vec(),
                other => vec![other],
            }
        };
        let before_edit = members(vec![signature(238, 40805), signature(1026, 40700)])
            .into_iter()
            .map(|typ| match typ {
                LuaType::Signature(id) if id.get_file_id() == crate::FileId::new(1026) => {
                    signature(1026, u32::from(id.get_position()) + 120)
                }
                typ => typ,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            before_edit,
            members(vec![signature(238, 40805), signature(1026, 40820)])
        );
        assert_eq!(
            members(vec![signature(1, 5), signature(2, 5)]),
            members(vec![signature(2, 5), signature(1, 5)])
        );
    }

    /// An edit moves the table literals of one file that objects name, and an
    /// inferred union keeps its member order through the remap, so the
    /// canonical order of such objects has to survive the move.
    #[test]
    fn inferred_unions_order_objects_naming_table_literals_independent_of_edits() {
        let table = |start: u32| {
            LuaType::TableConst(InFiled::new(
                crate::FileId::new(7),
                TextRange::at(start.into(), 10.into()),
            ))
        };
        let object = |model: &str, groups: u32| {
            LuaType::Object(Arc::new(LuaObjectType::new_with_fields(
                BTreeMap::from([
                    (
                        LuaMemberKey::name("model"),
                        LuaType::StringConst(ArcIntern::new(SmolStr::new(model))),
                    ),
                    (LuaMemberKey::name("bodygroups"), table(groups)),
                ]),
                Vec::new(),
            )))
        };
        let models = |shift: u32| -> Vec<String> {
            let members = match LuaType::from_inferred_vec(vec![
                object("male", 12717 + shift),
                object("female", 12992 + shift),
            ]) {
                LuaType::Union(union) => union.into_vec(),
                other => vec![other],
            };
            members
                .iter()
                .map(|member| match member {
                    LuaType::Object(object) => {
                        format!("{:?}", object.get_field(&LuaMemberKey::name("model")))
                    }
                    other => format!("{other:?}"),
                })
                .collect()
        };
        let unedited = models(0);
        for shift in 1..64 {
            assert_eq!(
                models(shift),
                unedited,
                "the order moved with a shift of {shift}"
            );
        }
    }

    /// A file deleted and created again is opened under a higher id, and types
    /// that differ only in the file they name keep the order of those files.
    #[test]
    fn inferred_unions_order_instances_by_their_files_whatever_id_each_has() {
        let instance = |file: u32| {
            LuaType::Instance(Arc::new(LuaInstanceType::new(
                LuaType::Unknown,
                InFiled::new(
                    crate::FileId::new(file),
                    TextRange::at(20.into(), 10.into()),
                ),
            )))
        };
        for reopened in 4..32 {
            let LuaType::Union(union) =
                LuaType::from_inferred_vec(vec![instance(reopened), instance(3)])
            else {
                unreachable!();
            };
            assert_eq!(union.into_vec(), vec![instance(3), instance(reopened)]);
        }
    }

    #[test]
    fn tableof_sort_keys_do_not_memoise_box_addresses() {
        let original = LuaType::TableOf(Box::new(LuaType::Number));
        let cloned = original.clone();
        let (LuaType::TableOf(left), LuaType::TableOf(right)) = (&original, &cloned) else {
            unreachable!();
        };
        assert!(!std::ptr::eq(left.as_ref(), right.as_ref()));
        assert_eq!(payload_address(&original), None);
        for inner in [LuaType::Number, LuaType::String, LuaType::Boolean] {
            let typ = LuaType::TableOf(Box::new(inner));
            assert_eq!(lua_type_sort_key(&typ).1, content_detail(&typ).0);
        }
    }
}
