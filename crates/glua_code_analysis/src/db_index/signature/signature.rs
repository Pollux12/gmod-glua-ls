use serde::de::{self, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use glua_parser::{LuaAstNode, LuaClosureExpr, LuaDocFuncType};
use rowan::{TextRange, TextSize};
use smol_str::SmolStr;

use crate::db_index::signature::async_state::AsyncState;
use crate::{DbIndex, LuaAttributeUse, SemanticModel, VariadicType, first_param_may_not_self};
use crate::{
    FileId, InFiled,
    db_index::{LuaFunctionType, LuaMemberKey, LuaType},
};

pub const ADDS_FIELD_ATTRIBUTE: &str = "adds_field";
pub const BASE_CLASS_ATTRIBUTE: &str = "base_class";
pub const CALL_ARG_ATTRIBUTE: &str = "call_arg";
pub const CALL_ARG_FIELD_ATTRIBUTE: &str = "call_arg_field";
pub const OVERLOAD_CALL_ARG_ATTRIBUTE: &str = "overload_call_arg";
pub const OVERLOAD_CALL_ARG_FIELD_ATTRIBUTE: &str = "overload_call_arg_field";

#[derive(Debug, Clone, PartialEq)]
pub struct LuaSignature {
    pub param_docs: ParamDocs,
    pub params: Vec<SmolStr>,
    pub return_docs: Vec<LuaDocReturnInfo>,
    pub resolve_return: SignatureReturnStatus,
    pub is_colon_define: bool,
    /// Whether a function statement declares it under an indexed name
    /// (`function a.b()`, `function a:b()`).
    pub is_member_define: bool,
    pub async_state: AsyncState,
    pub is_vararg: bool,
    /// Whether `param_docs` was filled in from the slot this closure was assigned
    /// into rather than from its own `@param` tags.
    ///
    /// Those params are one receiver's answer, not a contract: the next closure
    /// filling the same slot must not inherit them, or its receiver would be
    /// whichever sibling the batch happened to resolve first.
    pub params_filled_from_slot: bool,
    pub receiver_filled_from_slot: bool,
    /// Whether `return_docs` was filled in from the slot this closure was
    /// assigned into rather than from its own `@return` tags. Slot-filled
    /// returns may be refreshed when the inherited contract settles; explicit
    /// doc-tag returns may not.
    pub return_filled_from_slot: bool,
    /// Whether `return_docs` came from a body that returns a value whose type is
    /// still `never`.
    pub hands_out_untyped: bool,
    /// Whether syntax suggests a direct or protected call to a formal parameter.
    /// Skips `CallbackParamsQuery` for functions that never invoke a callback.
    pub calls_param: bool,
    /// Doc-annotation fields few signatures carry (`@generic`, `@overload`,
    /// `@out`, `@nodiscard`); `None` exactly when all are empty.
    doc_extras: Option<Box<SignatureDocExtras>>,
    /// The facts few signatures carry; `None` exactly when all are empty.
    facts: Option<Box<SignatureFacts>>,
    pub return_cast: Option<Box<super::LuaSignatureCast>>,
}

const _: () = assert!(std::mem::size_of::<LuaSignature>() <= 96);

/// What the returns in a function's body say it returns.
#[derive(Debug, Clone)]
pub struct BodyReturns {
    pub docs: Vec<LuaDocReturnInfo>,
    /// See [`LuaSignature::hands_out_untyped`].
    pub hands_out_untyped: bool,
}

#[derive(Debug, Clone, Default, PartialEq)]
struct SignatureDocExtras {
    generic_params: Vec<Arc<LuaGenericParamInfo>>,
    overloads: Vec<Arc<LuaFunctionType>>,
    out_params: Vec<LuaOutParamInfo>,
    nodiscard: Option<LuaNoDiscard>,
}

impl SignatureDocExtras {
    fn is_empty(&self) -> bool {
        self.generic_params.is_empty()
            && self.overloads.is_empty()
            && self.out_params.is_empty()
            && self.nodiscard.is_none()
    }
}

/// The documented params in index order, shared by the clones of a signature.
#[derive(Clone, Default, PartialEq)]
pub struct ParamDocs(Option<Arc<Vec<(usize, LuaDocParamInfo)>>>);

impl ParamDocs {
    fn as_slice(&self) -> &[(usize, LuaDocParamInfo)] {
        self.0.as_deref().map(Vec::as_slice).unwrap_or_default()
    }

    fn find(&self, index: usize) -> Result<usize, usize> {
        self.as_slice()
            .binary_search_by_key(&index, |(idx, _)| *idx)
    }

    pub fn get(&self, index: &usize) -> Option<&LuaDocParamInfo> {
        let at = self.find(*index).ok()?;
        Some(&self.as_slice()[at].1)
    }

    pub fn get_mut(&mut self, index: &usize) -> Option<&mut LuaDocParamInfo> {
        let at = self.find(*index).ok()?;
        Some(&mut Arc::make_mut(self.0.as_mut()?)[at].1)
    }

    pub fn insert(&mut self, index: usize, info: LuaDocParamInfo) -> Option<LuaDocParamInfo> {
        let found = self.find(index);
        let docs = Arc::make_mut(self.0.get_or_insert_default());
        match found {
            Ok(at) => Some(std::mem::replace(&mut docs[at].1, info)),
            Err(at) => {
                docs.reserve_exact(1);
                docs.insert(at, (index, info));
                None
            }
        }
    }

    pub fn contains_key(&self, index: &usize) -> bool {
        self.find(*index).is_ok()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&usize, &LuaDocParamInfo)> {
        self.as_slice().iter().map(|(idx, info)| (idx, info))
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &LuaDocParamInfo> {
        self.as_slice().iter().map(|(_, info)| info)
    }
}

impl fmt::Debug for ParamDocs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// Parameter/return relations inferred from a function body.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
struct SignatureFacts {
    require_guard_param: Option<usize>,
    nil_return_guard_params: Vec<usize>,
    return_correlations: Vec<LuaReturnCorrelation>,
    direct_param_return_alias: Option<usize>,
    class_name_param_return_alias: Option<LuaClassNameReturnAlias>,
    /// Every return is the colon receiver `self`, never reassigned.
    returns_receiver: bool,
    instance_return_alias: Option<LuaInstanceReturnAlias>,
    index_function_summary: Option<IndexFunctionSummary>,
    falsy_param_nil_free_return_slots: Vec<LuaFalsyParamNilFreeReturnSlot>,
    falsy_param_return_aliases: Vec<LuaFalsyParamReturnAlias>,
    /// The table constructors and calls whose value the function returns and
    /// which each call of it evaluates anew, relative to the function's start
    /// so a shift of its file leaves the fact unchanged.
    fresh_returned_values: Vec<TextRange>,
}

impl SignatureFacts {
    /// The facts a call of the signature `id` observes. The table its instance
    /// is made of is a value the call yields, so it is named by where it
    /// stands, as the types of the return name theirs. The values the return
    /// names are left to [`LuaSignature::returned_freshness`].
    fn of_result(&self, id: LuaSignatureId) -> impl Hash + '_ {
        (
            (
                self.require_guard_param,
                &self.nil_return_guard_params,
                self.direct_param_return_alias,
                &self.class_name_param_return_alias,
                self.returns_receiver,
            ),
            self.instance_return_alias.as_ref().map(|alias| {
                (
                    &alias.metatable,
                    alias.index_is_metatable_field,
                    alias
                        .table
                        .map(|table| InFiled::new(id.get_file_id(), table + id.get_position())),
                    &alias.field_params,
                )
            }),
            &self.falsy_param_nil_free_return_slots,
            &self.falsy_param_return_aliases,
        )
    }
}

/// A function whose every return is a table given the metatable `metatable`
/// names: each call returns an instance of that call's metatable.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaInstanceReturnAlias {
    pub metatable: LuaInstanceMetatable,
    /// Whether the metatable is the literal `{ __index = X }` around what
    /// `metatable` names, which instances then read through directly.
    pub index_is_metatable_field: bool,
    /// The table constructor every call makes anew for the instance, relative
    /// to the function's start so a shift of its file leaves the fact unchanged.
    pub table: Option<TextRange>,
    /// Table-literal fields in `table` initialized directly from a never-reassigned
    /// parameter of this constructor, counting a method's `self` as parameter 0.
    pub field_params: Vec<(LuaMemberKey, usize)>,
}

/// Where a call of a function with a [`LuaInstanceReturnAlias`] takes the
/// metatable of the instance it returns from.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LuaInstanceMetatable {
    /// Its parameter, counting a method's `self` as parameter 0.
    Param(usize),
    /// A table the enclosing factory constructs in the same file, stored as
    /// signed byte offset from this closure's start and length so a file shift
    /// leaves the fact unchanged and lookup needs no syntax tree.
    Upvalue { table_offset: i64, table_len: u32 },
    /// Its parameter `param`, when it returns `param:method(...)` or
    /// `param.method(...)` and that method makes an instance of `param`.
    MadeBy {
        param: usize,
        method: SmolStr,
        is_colon: bool,
        /// Leading argument slots forwarded without changing their positions.
        positional_params: usize,
    },
}

/// Summary of an `__index(self, key)` function's body, precomputed once during
/// closure analysis so member reads never open foreign syntax trees or allocate
/// a fresh `LuaInferCache`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IndexFunctionSummary {
    pub sources: Vec<IndexLookupSource>,
    pub parent_walks: Vec<IndexParentWalk>,
    pub has_other_returns: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IndexParentWalk {
    pub start: IndexLookupSource,
    pub parent_field: SmolStr,
    pub raw_parent: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IndexLookupSource {
    pub root: IndexSourceRoot,
    pub fields: Vec<SmolStr>,
    pub raw_index: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum IndexSourceRoot {
    SelfParam,
    Global(SmolStr),
    LocalDecl { offset: i64 },
}

/// A call whose result the function returns and which is handed some of the
/// function's parameters, optionally prefixed by a literal. Whether one of them reaches a `` `T` ``
/// parameter of the callee is decided at each call site, so a call passing a
/// class name returns what the callee returns for it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaClassNameReturnAlias {
    /// The call, relative to the function's start so a shift of its file
    /// leaves the fact unchanged.
    pub create_call: TextRange,
    /// Parameter index, forwarded argument index and literal class name prefix.
    pub forwarded: Vec<(usize, usize, SmolStr)>,
    /// A method call on the created value that is returned in its place; it
    /// keeps the created type only when the method returns its receiver.
    /// Relative to the function's start like `create_call`.
    pub receiver_call: Option<TextRange>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaReturnCorrelation {
    pub discriminant_slot: usize,
    pub implied_non_nil_slots: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaFalsyParamNilFreeReturnSlot {
    pub param_idx: usize,
    pub return_slot: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaFalsyParamReturnAlias {
    pub falsy_param_idx: usize,
    pub aliased_param_idx: usize,
    pub return_slot: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaCallArgRole {
    pub param_idx: usize,
    pub domain: String,
    pub role: String,
    pub field_path: Vec<String>,
    pub priority: Option<i64>,
}

impl LuaCallArgRole {
    pub fn is_direct_arg(&self) -> bool {
        self.field_path.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LuaNoDiscard {
    NoDiscard,
    NoDiscardWithMessage(Box<String>),
}

impl LuaSignature {
    /// What a read of the signature as declared observes; see
    /// [`crate::db_index::derivation::FactKey::SignatureDecl`].
    pub(crate) fn declaration(&self) -> impl Hash + '_ {
        (
            self.generic_params(),
            self.overloads(),
            self.param_docs.as_slice(),
            self.out_params(),
            &self.params,
            self.is_colon_define,
            self.is_member_define,
            self.is_vararg,
            self.params_filled_from_slot,
            self.receiver_filled_from_slot,
            self.calls_param,
        )
    }

    /// What a read of what calling the signature yields observes; see
    /// [`crate::db_index::derivation::FactKey::SignatureCall`].
    pub(crate) fn outcome(&self, id: LuaSignatureId) -> impl Hash + '_ {
        (
            self.doc_extras.is_some().then(|| {
                (
                    self.generic_params(),
                    self.overloads(),
                    self.out_params(),
                    self.nodiscard(),
                )
            }),
            &self.return_docs,
            &self.resolve_return,
            self.is_colon_define,
            self.is_member_define,
            self.async_state,
            self.return_filled_from_slot,
            self.hands_out_untyped,
            self.facts.as_deref().map(|facts| facts.of_result(id)),
            self.returned_freshness(id),
            &self.return_cast,
            self.params_decide_result(),
        )
    }
}

/// Content hash; `param_docs` is hashed in param-index order.
impl Hash for LuaSignature {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.generic_params().hash(state);
        self.overloads().hash(state);
        self.param_docs.as_slice().hash(state);
        self.out_params().hash(state);
        self.params.hash(state);
        self.return_docs.hash(state);
        self.resolve_return.hash(state);
        self.is_colon_define.hash(state);
        self.is_member_define.hash(state);
        self.async_state.hash(state);
        self.nodiscard().hash(state);
        self.is_vararg.hash(state);
        self.params_filled_from_slot.hash(state);
        self.receiver_filled_from_slot.hash(state);
        self.return_filled_from_slot.hash(state);
        self.hands_out_untyped.hash(state);
        self.calls_param.hash(state);
        self.require_guard_param().hash(state);
        self.nil_return_guard_params().hash(state);
        self.return_correlations().hash(state);
        self.direct_param_return_alias().hash(state);
        self.class_name_param_return_alias().hash(state);
        self.returns_receiver().hash(state);
        self.instance_return_alias().hash(state);
        self.index_function_summary().hash(state);
        self.falsy_param_nil_free_return_slots().hash(state);
        self.falsy_param_return_aliases().hash(state);
        self.fresh_returned_values().hash(state);
        self.return_cast.hash(state);
    }
}

impl Default for LuaSignature {
    fn default() -> Self {
        Self::new()
    }
}

impl LuaSignature {
    pub fn new() -> Self {
        Self {
            param_docs: ParamDocs::default(),
            params: Vec::new(),
            return_docs: Vec::new(),
            resolve_return: SignatureReturnStatus::UnResolve,
            is_colon_define: false,
            is_member_define: false,
            async_state: AsyncState::None,
            is_vararg: false,
            params_filled_from_slot: false,
            receiver_filled_from_slot: false,
            return_filled_from_slot: false,
            hands_out_untyped: false,
            calls_param: false,
            doc_extras: None,
            facts: None,
            return_cast: None,
        }
    }

    fn doc_extras_mut(&mut self) -> &mut SignatureDocExtras {
        self.doc_extras.get_or_insert_default()
    }

    fn prune_doc_extras(&mut self) {
        if self
            .doc_extras
            .as_deref()
            .is_some_and(SignatureDocExtras::is_empty)
        {
            self.doc_extras = None;
        }
    }

    #[inline]
    pub fn generic_params(&self) -> &[Arc<LuaGenericParamInfo>] {
        match &self.doc_extras {
            Some(extras) => &extras.generic_params,
            None => &[],
        }
    }

    pub fn set_generic_params(&mut self, params: Vec<Arc<LuaGenericParamInfo>>) {
        if params.is_empty() {
            if let Some(extras) = &mut self.doc_extras {
                extras.generic_params.clear();
                self.prune_doc_extras();
            }
        } else {
            self.doc_extras_mut().generic_params = params;
        }
    }

    pub fn push_generic_param(&mut self, param: Arc<LuaGenericParamInfo>) {
        self.doc_extras_mut().generic_params.push(param);
    }

    pub fn generic_params_mut(&mut self) -> &mut [Arc<LuaGenericParamInfo>] {
        match &mut self.doc_extras {
            Some(extras) => &mut extras.generic_params,
            None => &mut [],
        }
    }

    #[inline]
    pub fn overloads(&self) -> &[Arc<LuaFunctionType>] {
        match &self.doc_extras {
            Some(extras) => &extras.overloads,
            None => &[],
        }
    }

    pub fn push_overload(&mut self, overload: Arc<LuaFunctionType>) {
        self.doc_extras_mut().overloads.push(overload);
    }

    #[inline]
    pub fn out_params(&self) -> &[LuaOutParamInfo] {
        match &self.doc_extras {
            Some(extras) => &extras.out_params,
            None => &[],
        }
    }

    pub fn push_out_param(&mut self, out_param: LuaOutParamInfo) {
        self.doc_extras_mut().out_params.push(out_param);
    }

    pub fn upsert_out_param(&mut self, out_param: LuaOutParamInfo) {
        let out_params = &mut self.doc_extras_mut().out_params;
        if let Some(existing) = out_params
            .iter_mut()
            .find(|p| p.root == out_param.root && p.field_path == out_param.field_path)
        {
            existing.type_ref = out_param.type_ref;
        } else {
            out_params.push(out_param);
        }
    }

    #[inline]
    pub fn nodiscard(&self) -> Option<&LuaNoDiscard> {
        self.doc_extras.as_deref()?.nodiscard.as_ref()
    }

    pub fn set_nodiscard(&mut self, nodiscard: Option<LuaNoDiscard>) {
        match nodiscard {
            Some(value) => self.doc_extras_mut().nodiscard = Some(value),
            None => {
                if let Some(extras) = &mut self.doc_extras {
                    extras.nodiscard = None;
                    self.prune_doc_extras();
                }
            }
        }
    }

    fn facts_mut(&mut self) -> &mut SignatureFacts {
        self.facts.get_or_insert_default()
    }

    pub fn return_correlations(&self) -> &[LuaReturnCorrelation] {
        match &self.facts {
            Some(facts) => &facts.return_correlations,
            None => &[],
        }
    }

    pub fn set_return_correlations(&mut self, correlations: Vec<LuaReturnCorrelation>) {
        match &mut self.facts {
            Some(facts) => {
                facts.return_correlations = correlations;
                if **facts == SignatureFacts::default() {
                    self.facts = None;
                }
            }
            None if correlations.is_empty() => {}
            None => self.facts_mut().return_correlations = correlations,
        }
    }

    pub fn return_correlation_implies(
        &self,
        discriminant_slot: usize,
        implied_slot: usize,
    ) -> bool {
        self.return_correlations().iter().any(|correlation| {
            correlation.discriminant_slot == discriminant_slot
                && correlation.implied_non_nil_slots.contains(&implied_slot)
        })
    }

    pub fn set_direct_param_return_alias(&mut self, param_idx: usize) {
        self.facts_mut().direct_param_return_alias = Some(param_idx);
    }

    pub fn direct_param_return_alias(&self) -> Option<usize> {
        self.facts.as_ref()?.direct_param_return_alias
    }

    pub fn set_class_name_param_return_alias(&mut self, alias: LuaClassNameReturnAlias) {
        self.facts_mut().class_name_param_return_alias = Some(alias);
    }

    pub fn class_name_param_return_alias(&self) -> Option<&LuaClassNameReturnAlias> {
        self.facts.as_ref()?.class_name_param_return_alias.as_ref()
    }

    pub fn set_returns_receiver(&mut self) {
        self.facts_mut().returns_receiver = true;
    }

    pub fn returns_receiver(&self) -> bool {
        self.facts
            .as_ref()
            .is_some_and(|facts| facts.returns_receiver)
    }

    pub fn set_instance_return_alias(&mut self, alias: LuaInstanceReturnAlias) {
        self.facts_mut().instance_return_alias = Some(alias);
    }

    pub fn instance_return_alias(&self) -> Option<&LuaInstanceReturnAlias> {
        self.facts.as_ref()?.instance_return_alias.as_ref()
    }

    pub fn set_index_function_summary(&mut self, summary: IndexFunctionSummary) {
        self.facts_mut().index_function_summary = Some(summary);
    }

    pub fn index_function_summary(&self) -> Option<&IndexFunctionSummary> {
        self.facts.as_ref()?.index_function_summary.as_ref()
    }

    pub fn require_guard_param(&self) -> Option<usize> {
        self.facts.as_ref()?.require_guard_param
    }

    pub fn set_require_guard_param(&mut self, param_idx: usize) {
        self.facts_mut().require_guard_param = Some(param_idx);
    }

    pub fn add_nil_return_guard_param(&mut self, param_idx: usize) {
        if !self.nil_return_guard_params().contains(&param_idx) {
            self.facts_mut().nil_return_guard_params.push(param_idx);
        }
    }

    pub fn nil_return_guard_params(&self) -> &[usize] {
        match &self.facts {
            Some(facts) => &facts.nil_return_guard_params,
            None => &[],
        }
    }

    pub fn add_falsy_param_nil_free_return_slot(&mut self, param_idx: usize, return_slot: usize) {
        let fact = LuaFalsyParamNilFreeReturnSlot {
            param_idx,
            return_slot,
        };
        if !self.falsy_param_nil_free_return_slots().contains(&fact) {
            self.facts_mut()
                .falsy_param_nil_free_return_slots
                .push(fact);
        }
    }

    pub fn falsy_param_nil_free_return_slots(&self) -> &[LuaFalsyParamNilFreeReturnSlot] {
        match &self.facts {
            Some(facts) => &facts.falsy_param_nil_free_return_slots,
            None => &[],
        }
    }

    pub fn add_falsy_param_return_alias(
        &mut self,
        falsy_param_idx: usize,
        aliased_param_idx: usize,
        return_slot: usize,
    ) {
        let fact = LuaFalsyParamReturnAlias {
            falsy_param_idx,
            aliased_param_idx,
            return_slot,
        };
        if !self.falsy_param_return_aliases().contains(&fact) {
            self.facts_mut().falsy_param_return_aliases.push(fact);
        }
    }

    pub fn falsy_param_return_aliases(&self) -> &[LuaFalsyParamReturnAlias] {
        match &self.facts {
            Some(facts) => &facts.falsy_param_return_aliases,
            None => &[],
        }
    }

    pub fn set_fresh_returned_values(&mut self, tables: Vec<TextRange>) {
        self.facts_mut().fresh_returned_values = tables;
    }

    pub fn fresh_returned_values(&self) -> &[TextRange] {
        match &self.facts {
            Some(facts) => &facts.fresh_returned_values,
            None => &[],
        }
    }

    pub fn is_generic(&self) -> bool {
        !self.generic_params().is_empty()
    }

    pub fn is_resolve_return(&self) -> bool {
        self.resolve_return != SignatureReturnStatus::UnResolve
    }

    pub fn has_special_call_params(&self) -> bool {
        self.param_docs.values().any(|param_info| {
            type_contains_str_tpl_ref(&param_info.type_ref)
                || param_info.get_attribute_by_name("constructor").is_some()
                || param_info
                    .get_attribute_by_name(ADDS_FIELD_ATTRIBUTE)
                    .is_some()
                || param_info
                    .get_attribute_by_name(BASE_CLASS_ATTRIBUTE)
                    .is_some()
        }) || !self.out_params().is_empty()
            || self.direct_param_return_alias().is_some()
            || self
                .overloads()
                .iter()
                .any(|overload| overload_has_special_call_params(overload.as_ref()))
    }

    pub fn has_call_arg_roles(&self) -> bool {
        self.param_docs.values().any(|param_info| {
            param_info
                .get_attribute_by_name(CALL_ARG_ATTRIBUTE)
                .is_some()
                || param_info
                    .get_attribute_by_name(CALL_ARG_FIELD_ATTRIBUTE)
                    .is_some()
        }) || self
            .overloads()
            .iter()
            .any(|overload| !overload.get_call_arg_roles().is_empty())
    }

    pub fn call_arg_roles_for_param(&self, param_idx: usize) -> Vec<LuaCallArgRole> {
        let mut roles = Vec::new();
        self.visit_call_arg_roles_for_param(param_idx, &mut |role| roles.push(role.clone()));
        roles
    }

    pub fn visit_call_arg_roles_for_param<F>(&self, param_idx: usize, visitor: &mut F)
    where
        F: FnMut(&LuaCallArgRole),
    {
        if let Some(param_info) = self.get_param_info_by_id(param_idx) {
            visit_call_arg_roles_from_param_attribute(param_idx, param_info, visitor);
        }
        for overload in self.overloads() {
            for role in overload.get_call_arg_roles() {
                if role.param_idx == param_idx {
                    visitor(role);
                }
            }
        }
    }

    pub fn call_arg_roles(&self) -> Vec<LuaCallArgRole> {
        let mut roles = Vec::new();
        for (param_idx, param_info) in self.param_docs.iter() {
            visit_call_arg_roles_from_param_attribute(*param_idx, param_info, &mut |role| {
                roles.push(role.clone());
            });
        }
        roles.sort_by_key(|role| {
            (
                role.param_idx,
                std::cmp::Reverse(role.priority.unwrap_or(0)),
            )
        });
        roles
    }

    pub fn overload_call_arg_roles(&self) -> impl Iterator<Item = &LuaCallArgRole> {
        self.overloads()
            .iter()
            .flat_map(|overload| overload.get_call_arg_roles().iter())
    }

    pub fn get_type_params(&self) -> Vec<(String, Option<LuaType>)> {
        self.params
            .iter()
            .enumerate()
            .map(|(idx, param_name)| {
                let type_ref = self
                    .param_docs
                    .get(&idx)
                    .map(|param_info| param_info.type_ref.clone());
                (param_name.as_str().to_owned(), type_ref)
            })
            .collect()
    }

    pub fn get_param_optional_flags(&self) -> Vec<bool> {
        (0..self.params.len())
            .map(|idx| {
                self.param_docs
                    .get(&idx)
                    .is_some_and(|param_info| param_info.default_value.is_some())
            })
            .collect()
    }

    pub fn find_param_idx(&self, param_name: &str) -> Option<usize> {
        self.params.iter().position(|name| name == param_name)
    }

    pub fn get_param_info_by_name(&self, param_name: &str) -> Option<&LuaDocParamInfo> {
        // fast enough
        let idx = self.params.iter().position(|name| name == param_name)?;
        self.param_docs.get(&idx)
    }

    pub fn get_param_name_by_id(&self, idx: usize) -> Option<String> {
        if idx < self.params.len() {
            return Some(self.params[idx].to_string());
        } else if let Some(name) = self.params.last()
            && name == "..."
        {
            return Some(name.to_string());
        }

        None
    }

    pub fn get_param_info_by_id(&self, idx: usize) -> Option<&LuaDocParamInfo> {
        if idx < self.params.len() {
            return self.param_docs.get(&idx);
        } else if let Some(name) = self.params.last()
            && name == "..."
        {
            return self.param_docs.get(&(self.params.len() - 1));
        }

        None
    }

    /// The declared type of the parameter call argument `arg_idx` binds, when
    /// it is a string-template generic (`` `T` ``).
    pub fn str_tpl_param_for_call_arg(
        &self,
        is_colon_call: bool,
        arg_idx: usize,
    ) -> Option<&LuaType> {
        let param_idx = match (self.is_colon_define, is_colon_call) {
            (true, false) => arg_idx.checked_sub(1)?,
            (false, true) => arg_idx + 1,
            _ => arg_idx,
        };
        let type_ref = &self.get_param_info_by_id(param_idx)?.type_ref;
        type_contains_str_tpl_ref(type_ref).then_some(type_ref)
    }

    /// Whether a call never returns: [`Self::get_return_type`] is `never`, and
    /// not because the value handed out has no type yet.
    pub fn returns_never(&self) -> bool {
        !self.hands_out_untyped
            && matches!(self.return_docs.as_slice(), [only] if only.type_ref.is_never())
    }

    pub(crate) fn set_body_returns(&mut self, id: LuaSignatureId, returns: BodyReturns) {
        use crate::db_index::derivation::{self, FactKey};
        let returned_never = self.returns_never();
        self.return_docs = returns.docs;
        self.hands_out_untyped = returns.hands_out_untyped;
        if returned_never || self.returns_never() {
            derivation::note_write(|| FactKey::SignatureReturnsNever(id));
        }
    }

    pub fn get_return_type(&self) -> LuaType {
        match self.return_docs.len() {
            0 => LuaType::Nil,
            1 => self.return_docs[0].type_ref.clone(),
            _ => LuaType::Variadic(
                VariadicType::Multi(
                    self.return_docs
                        .iter()
                        .map(|info| info.type_ref.clone())
                        .collect(),
                )
                .into(),
            ),
        }
    }

    pub fn is_method(&self, semantic_model: &SemanticModel, owner_type: Option<&LuaType>) -> bool {
        if self.is_colon_define {
            return true;
        }

        if let Some(param_info) = self.get_param_info_by_id(0) {
            let param_type = &param_info.type_ref;
            if param_type.is_self_infer() {
                return true;
            }
            match owner_type {
                Some(owner_type) => {
                    if matches!(owner_type, LuaType::Ref(_) | LuaType::Def(_))
                        && first_param_may_not_self(param_type)
                    {
                        return false;
                    }

                    semantic_model
                        .type_check(owner_type, &param_info.type_ref)
                        .is_ok()
                }
                None => param_info.name == "self",
            }
        } else {
            false
        }
    }

    pub fn to_doc_func_type(&self) -> Arc<LuaFunctionType> {
        let params = self.get_type_params();
        let return_type = self.get_return_type();
        let is_vararg = self.is_vararg;
        let func_type = LuaFunctionType::new(
            self.async_state,
            self.is_colon_define,
            is_vararg,
            params,
            return_type,
        )
        .with_optional_params(self.get_param_optional_flags());
        Arc::new(func_type)
    }

    pub fn to_call_operator_func_type(&self) -> Arc<LuaFunctionType> {
        let mut params = self.get_type_params();
        if !params.is_empty() && !self.is_colon_define {
            params.remove(0);
        }

        let return_type = self.get_return_type();
        let mut optional_params = self.get_param_optional_flags();
        if !optional_params.is_empty() && !self.is_colon_define {
            optional_params.remove(0);
        }
        let func_type =
            LuaFunctionType::new(self.async_state, false, self.is_vararg, params, return_type)
                .with_optional_params(optional_params);
        Arc::new(func_type)
    }

    /// Every top-level `LuaType` this signature stores.
    ///
    /// Covers generic constraints, overload params/returns, param doc
    /// `type_ref`s, out-param `type_ref`s and return doc `type_ref`s. Fields
    /// holding only indexes, names or correlations carry no `LuaType` and are
    /// intentionally absent.
    pub(crate) fn visit_payload_types(&self, visitor: &mut impl FnMut(&LuaType)) {
        for generic in self.generic_params() {
            if let Some(constraint) = &generic.constraint {
                visitor(constraint);
            }
        }
        for overload in self.overloads() {
            for (_, param_ty) in overload.get_params() {
                if let Some(ty) = param_ty {
                    visitor(ty);
                }
            }
            visitor(overload.get_ret());
        }
        for param in self.param_docs.values() {
            visitor(&param.type_ref);
        }
        for out in self.out_params() {
            visitor(&out.type_ref);
        }
        for ret in &self.return_docs {
            visitor(&ret.type_ref);
        }
    }

    /// Rewrites every nested position-bearing identity in the typed payloads.
    ///
    /// Atomic per signature: when any nested identity is lost nothing is
    /// rewritten and `lost` is reported, so the caller dirties the holder
    /// instead of leaving a guessed mix of old and new coordinates.
    pub(crate) fn remap_payload_types(
        &mut self,
        remap: &crate::FileRemap,
    ) -> SignaturePayloadRemap {
        let mut lost = false;
        let mut changed = false;

        let mut new_constraints: Vec<Option<LuaType>> =
            Vec::with_capacity(self.generic_params().len());
        for generic in self.generic_params() {
            match &generic.constraint {
                Some(constraint) => {
                    let result = crate::db_index::remap_identities_in_type(constraint, remap);
                    if result.lost {
                        lost = true;
                    }
                    if result.typ.is_some() {
                        changed = true;
                    }
                    new_constraints.push(result.typ);
                }
                None => new_constraints.push(None),
            }
        }

        let mut new_overloads: Vec<Option<Arc<LuaFunctionType>>> =
            Vec::with_capacity(self.overloads().len());
        for overload in self.overloads() {
            let mut overload_changed = false;
            let mut new_params = Vec::with_capacity(overload.get_params().len());
            for (name, ty) in overload.get_params() {
                match ty {
                    Some(ty) => {
                        let result = crate::db_index::remap_identities_in_type(ty, remap);
                        if result.lost {
                            lost = true;
                        }
                        match result.typ {
                            Some(new_ty) => {
                                overload_changed = true;
                                new_params.push((name.clone(), Some(new_ty)));
                            }
                            None => new_params.push((name.clone(), Some(ty.clone()))),
                        }
                    }
                    None => new_params.push((name.clone(), None)),
                }
            }
            let ret_result = crate::db_index::remap_identities_in_type(overload.get_ret(), remap);
            if ret_result.lost {
                lost = true;
            }
            let new_ret = match ret_result.typ {
                Some(new_ty) => {
                    overload_changed = true;
                    new_ty
                }
                None => overload.get_ret().clone(),
            };
            if overload_changed {
                changed = true;
                let rebuilt = LuaFunctionType::new(
                    overload.get_async_state(),
                    overload.is_colon_define(),
                    overload.is_variadic(),
                    new_params,
                    new_ret,
                )
                .with_optional_params(overload.get_optional_params().to_vec())
                .with_call_arg_roles(overload.get_call_arg_roles().to_vec());
                new_overloads.push(Some(Arc::new(rebuilt)));
            } else {
                new_overloads.push(None);
            }
        }

        let mut new_param_types: std::collections::HashMap<usize, LuaType> =
            std::collections::HashMap::new();
        for (idx, info) in self.param_docs.iter() {
            let result = crate::db_index::remap_identities_in_type(&info.type_ref, remap);
            if result.lost {
                lost = true;
            }
            if let Some(new_ty) = result.typ {
                changed = true;
                new_param_types.insert(*idx, new_ty);
            }
        }

        let mut new_out_types: Vec<Option<LuaType>> = Vec::with_capacity(self.out_params().len());
        for out in self.out_params() {
            let result = crate::db_index::remap_identities_in_type(&out.type_ref, remap);
            if result.lost {
                lost = true;
            }
            if result.typ.is_some() {
                changed = true;
            }
            new_out_types.push(result.typ);
        }

        let mut new_return_types: Vec<Option<LuaType>> = Vec::with_capacity(self.return_docs.len());
        for ret in &self.return_docs {
            let result = crate::db_index::remap_identities_in_type(&ret.type_ref, remap);
            if result.lost {
                lost = true;
            }
            if result.typ.is_some() {
                changed = true;
            }
            new_return_types.push(result.typ);
        }

        if lost {
            return SignaturePayloadRemap {
                lost: true,
                changed: false,
            };
        }
        if !changed {
            return SignaturePayloadRemap {
                lost: false,
                changed: false,
            };
        }

        if let Some(extras) = &mut self.doc_extras {
            for (generic, new_constraint) in extras.generic_params.iter_mut().zip(new_constraints) {
                if let Some(new_ty) = new_constraint {
                    let rebuilt = LuaGenericParamInfo::new(
                        generic.name.clone(),
                        Some(new_ty),
                        generic.attributes.clone(),
                    );
                    *generic = Arc::new(rebuilt);
                }
            }
            for (overload, new_overload) in extras.overloads.iter_mut().zip(new_overloads) {
                if let Some(new_ty) = new_overload {
                    *overload = new_ty;
                }
            }
            for (out, new_ty) in extras.out_params.iter_mut().zip(new_out_types) {
                if let Some(new_ty) = new_ty {
                    out.type_ref = new_ty;
                }
            }
        }
        for (idx, new_ty) in new_param_types {
            if let Some(info) = self.param_docs.get_mut(&idx) {
                info.type_ref = new_ty;
            }
        }
        for (ret, new_ty) in self.return_docs.iter_mut().zip(new_return_types) {
            if let Some(new_ty) = new_ty {
                ret.type_ref = new_ty;
            }
        }
        SignaturePayloadRemap {
            lost: false,
            changed: true,
        }
    }
}

impl LuaSignature {
    /// The signature of `from`, which moved to `to`, with every identity and
    /// place of `remap`'s file it names moved, if all of them stand.
    pub(crate) fn carried(
        mut self,
        from: LuaSignatureId,
        to: LuaSignatureId,
        remap: &crate::FileRemap,
    ) -> Option<Self> {
        if self.remap_payload_types(remap).lost {
            return None;
        }
        if from.get_file_id() == remap.file_id
            && let Some(facts) = &mut self.facts
        {
            facts.carry_places(&PlacesIn { from, to, remap })?;
        }
        Some(self)
    }
}

/// Moves the places a function's facts name relative to its start, which moved
/// with it.
struct PlacesIn<'a> {
    from: LuaSignatureId,
    to: LuaSignatureId,
    remap: &'a crate::FileRemap,
}

impl PlacesIn<'_> {
    /// The place in the old text `offset` names.
    fn old_position(&self, offset: i64) -> Option<TextSize> {
        let position = i64::from(u32::from(self.from.position)) + offset;
        u32::try_from(position).ok().map(TextSize::new)
    }

    /// The offset that names `position` of the new text.
    fn new_offset(&self, position: TextSize) -> i64 {
        i64::from(u32::from(position)) - i64::from(u32::from(self.to.position))
    }

    fn range(&self, range: TextRange) -> Option<TextRange> {
        let old = range + self.from.position;
        let new = self.remap.range(self.from.file_id, old).moved()?;
        new.checked_sub(self.to.position)
    }
}

impl SignatureFacts {
    fn carry_places(&mut self, places: &PlacesIn) -> Option<()> {
        if let Some(alias) = &mut self.class_name_param_return_alias {
            alias.create_call = places.range(alias.create_call)?;
            if let Some(call) = &mut alias.receiver_call {
                *call = places.range(*call)?;
            }
        }
        if let Some(alias) = &mut self.instance_return_alias {
            if let Some(table) = &mut alias.table {
                *table = places.range(*table)?;
            }
            if let LuaInstanceMetatable::Upvalue {
                table_offset,
                table_len,
            } = &mut alias.metatable
            {
                let start = places.old_position(*table_offset)?;
                let old = TextRange::at(start, TextSize::new(*table_len));
                let new = places.remap.range(places.from.file_id, old).moved()?;
                *table_offset = places.new_offset(new.start());
                *table_len = new.len().into();
            }
        }
        if let Some(summary) = &mut self.index_function_summary {
            let walks = summary.parent_walks.iter_mut().map(|walk| &mut walk.start);
            for source in summary.sources.iter_mut().chain(walks) {
                if let IndexSourceRoot::LocalDecl { offset } = &mut source.root {
                    let old = places.old_position(*offset)?;
                    let new = places.remap.pos(places.from.file_id, old).moved()?;
                    *offset = places.new_offset(new);
                }
            }
        }
        for value in &mut self.fresh_returned_values {
            *value = places.range(*value)?;
        }
        Some(())
    }
}

/// Whether remapping one signature's typed payloads moved or lost anything.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignaturePayloadRemap {
    pub lost: bool,
    pub changed: bool,
}

fn visit_call_arg_roles_from_param_attribute<F>(
    param_idx: usize,
    param_info: &LuaDocParamInfo,
    visitor: &mut F,
) where
    F: FnMut(&LuaCallArgRole),
{
    for attribute_use in param_info.iter_attributes_by_name(CALL_ARG_ATTRIBUTE) {
        let Some(role) = call_arg_role_from_attribute(param_idx, attribute_use, Vec::new()) else {
            continue;
        };
        visitor(&role);
    }

    for attribute_use in param_info.iter_attributes_by_name(CALL_ARG_FIELD_ATTRIBUTE) {
        let Some(field_path) = attribute_field_path_arg(attribute_use, "field_path") else {
            continue;
        };
        let Some(role) = call_arg_role_from_attribute(param_idx, attribute_use, field_path) else {
            continue;
        };
        visitor(&role);
    }
}

fn call_arg_role_from_attribute(
    param_idx: usize,
    attribute_use: &LuaAttributeUse,
    field_path: Vec<String>,
) -> Option<LuaCallArgRole> {
    let domain = attribute_string_arg(attribute_use, "domain")?;
    let role = attribute_string_arg(attribute_use, "role")?;
    let priority = attribute_integer_arg(attribute_use, "priority");
    Some(LuaCallArgRole {
        param_idx,
        domain,
        role,
        field_path,
        priority,
    })
}

fn attribute_string_arg(attribute_use: &LuaAttributeUse, name: &str) -> Option<String> {
    match attribute_use.get_param_by_name(name)? {
        LuaType::DocStringConst(value) | LuaType::StringConst(value) => Some(value.to_string()),
        _ => None,
    }
}

fn attribute_integer_arg(attribute_use: &LuaAttributeUse, name: &str) -> Option<i64> {
    match attribute_use.get_param_by_name(name)? {
        LuaType::DocIntegerConst(value) | LuaType::IntegerConst(value) => Some(*value),
        _ => None,
    }
}

fn attribute_field_path_arg(attribute_use: &LuaAttributeUse, name: &str) -> Option<Vec<String>> {
    let path = attribute_string_arg(attribute_use, name)?;
    let field_path = path
        .split('.')
        .filter(|segment| !segment.is_empty())
        .map(ToString::to_string)
        .collect::<Vec<_>>();
    (!field_path.is_empty()).then_some(field_path)
}

pub fn visit_call_arg_roles_from_type<F>(
    db: &DbIndex,
    typ: &LuaType,
    arg_idx: usize,
    visitor: &mut F,
) where
    F: FnMut(&LuaCallArgRole),
{
    match typ {
        LuaType::Signature(signature_id) => {
            if let Some(signature) = db.get_signature_index().get(signature_id) {
                signature.visit_call_arg_roles_for_param(arg_idx, visitor);
            }
        }
        LuaType::TypeGuard(inner) => {
            visit_call_arg_roles_from_type(db, inner, arg_idx, visitor);
        }
        LuaType::TableOf(inner) => {
            visit_call_arg_roles_from_type(db, inner, arg_idx, visitor);
        }
        LuaType::Instance(instance) => {
            visit_call_arg_roles_from_type(db, instance.get_base(), arg_idx, visitor);
        }
        LuaType::Union(union) => match union.nullable_inner() {
            Some(inner) => {
                visit_call_arg_roles_from_type(db, inner, arg_idx, visitor);
            }
            None => {
                for typ in union.types() {
                    visit_call_arg_roles_from_type(db, typ, arg_idx, visitor);
                }
            }
        },
        LuaType::Intersection(intersection) => {
            for typ in intersection.get_types() {
                visit_call_arg_roles_from_type(db, typ, arg_idx, visitor);
            }
        }
        LuaType::MultiLineUnion(union) => {
            for (typ, _) in union.get_unions() {
                visit_call_arg_roles_from_type(db, typ, arg_idx, visitor);
            }
        }
        _ => {}
    }
}

pub fn find_call_arg_role_from_type(
    db: &DbIndex,
    typ: &LuaType,
    arg_idx: usize,
    domain: &str,
    roles: &[&str],
) -> Option<LuaCallArgRole> {
    let mut best: Option<LuaCallArgRole> = None;
    visit_call_arg_roles_from_type(db, typ, arg_idx, &mut |role| {
        if role.domain != domain || !roles.iter().any(|candidate| *candidate == role.role) {
            return;
        }

        if best
            .as_ref()
            .is_none_or(|current| role.priority.unwrap_or(0) > current.priority.unwrap_or(0))
        {
            best = Some(role.clone());
        }
    });
    best
}

/// The signatures a callee type names: its own, or each of a union's.
pub(crate) fn callee_signature_ids(callee: &LuaType) -> Vec<LuaSignatureId> {
    match callee {
        LuaType::Signature(id) => vec![*id],
        LuaType::Union(union) => union
            .types()
            .filter_map(|typ| match typ {
                LuaType::Signature(id) => Some(*id),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn type_contains_str_tpl_ref(typ: &LuaType) -> bool {
    match typ {
        LuaType::StrTplRef(_) => true,
        LuaType::TypeGuard(inner) => type_contains_str_tpl_ref(inner),
        LuaType::Union(union) => union.types().any(type_contains_str_tpl_ref),
        LuaType::Intersection(intersection) => intersection
            .get_types()
            .iter()
            .any(type_contains_str_tpl_ref),
        LuaType::MultiLineUnion(union) => union
            .get_unions()
            .iter()
            .any(|(union_type, _)| type_contains_str_tpl_ref(union_type)),
        _ => false,
    }
}

fn overload_has_special_call_params(func: &LuaFunctionType) -> bool {
    func.get_params().iter().any(|(_, param_type)| {
        param_type
            .as_ref()
            .map(type_contains_str_tpl_ref)
            .unwrap_or(false)
    })
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaDocParamInfo {
    pub name: String,
    pub type_ref: LuaType,
    pub default_value: Option<LuaDocDefaultValue>,
    pub nullable: bool,
    pub description: Option<String>,
    pub attributes: Option<Vec<LuaAttributeUse>>,
}

impl LuaDocParamInfo {
    pub fn get_attribute_by_name(&self, name: &str) -> Option<&LuaAttributeUse> {
        self.attributes
            .iter()
            .flatten()
            .find(|attr| attr.id.get_name() == name)
    }

    pub fn iter_attributes_by_name<'a>(
        &'a self,
        name: &'a str,
    ) -> impl Iterator<Item = &'a LuaAttributeUse> + 'a {
        self.attributes
            .iter()
            .flatten()
            .filter(move |attr| attr.id.get_name() == name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LuaOutParamRoot {
    Param(usize),
    SelfReceiver,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaOutParamInfo {
    pub root: LuaOutParamRoot,
    pub field_path: Vec<String>,
    pub type_ref: LuaType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum ReturnTypeKind {
    #[default]
    Reference,
    Instance,
    Definition,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LuaDocDefaultValue {
    Nil,
    Boolean(bool),
    Number(String),
    String(String),
    Expression(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LuaDocReturnInfo {
    pub name: Option<String>,
    pub type_ref: LuaType,
    pub default_value: Option<LuaDocDefaultValue>,
    pub description: Option<String>,
    pub attributes: Option<Vec<LuaAttributeUse>>,
    pub return_kind: ReturnTypeKind,
}

#[derive(Debug, Eq, PartialEq, Clone, Copy)]
pub struct LuaSignatureId {
    file_id: FileId,
    position: TextSize,
}

impl Serialize for LuaSignatureId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let value = format!("{}|{}", self.file_id.id, u32::from(self.position));
        serializer.serialize_str(&value)
    }
}

impl<'de> Deserialize<'de> for LuaSignatureId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct LuaSignatureIdVisitor;

        impl<'de> Visitor<'de> for LuaSignatureIdVisitor {
            type Value = LuaSignatureId;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                formatter.write_str("a string with format 'file_id:position'")
            }

            fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                let parts: Vec<&str> = value.split('|').collect();
                if parts.len() != 2 {
                    return Err(E::custom("expected format 'file_id:position'"));
                }

                let file_id = FileId {
                    id: parts[0]
                        .parse()
                        .map_err(|e| E::custom(format!("invalid file_id: {}", e)))?,
                };
                let position = TextSize::new(
                    parts[1]
                        .parse()
                        .map_err(|e| E::custom(format!("invalid position: {}", e)))?,
                );

                Ok(LuaSignatureId { file_id, position })
            }
        }

        deserializer.deserialize_str(LuaSignatureIdVisitor)
    }
}

impl LuaSignatureId {
    pub(crate) fn new(file_id: FileId, position: TextSize) -> Self {
        Self { file_id, position }
    }

    pub fn from_closure(file_id: FileId, closure: &LuaClosureExpr) -> Self {
        Self {
            file_id,
            position: closure.get_position(),
        }
    }

    pub fn from_doc_func(file_id: FileId, func_type: &LuaDocFuncType) -> Self {
        Self {
            file_id,
            position: func_type.get_position(),
        }
    }

    pub fn get_file_id(&self) -> FileId {
        self.file_id
    }

    pub fn get_position(&self) -> TextSize {
        self.position
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SignatureReturnStatus {
    UnResolve,
    DocResolve,
    InferResolve,
}

#[derive(Debug, Clone, Hash, PartialEq)]
pub struct LuaGenericParamInfo {
    pub name: String,
    pub constraint: Option<LuaType>,
    pub attributes: Option<Vec<LuaAttributeUse>>,
}

impl LuaGenericParamInfo {
    pub fn new(
        name: String,
        constraint: Option<LuaType>,
        attributes: Option<Vec<LuaAttributeUse>>,
    ) -> Self {
        Self {
            name,
            constraint,
            attributes,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{CALL_ARG_ATTRIBUTE, LuaDocParamInfo, LuaSignature};
    use crate::{LuaAttributeUse, LuaType, LuaTypeDeclId};
    use smol_str::SmolStr;

    fn call_arg_attribute(domain: &str, role: &str) -> LuaAttributeUse {
        LuaAttributeUse::new(
            LuaTypeDeclId::global(CALL_ARG_ATTRIBUTE),
            vec![
                (
                    "domain".to_string(),
                    Some(LuaType::DocStringConst(SmolStr::new(domain).into())),
                ),
                (
                    "role".to_string(),
                    Some(LuaType::DocStringConst(SmolStr::new(role).into())),
                ),
            ],
        )
    }

    fn call_arg_field_attribute(domain: &str, role: &str, field_path: &str) -> LuaAttributeUse {
        LuaAttributeUse::new(
            LuaTypeDeclId::global(super::CALL_ARG_FIELD_ATTRIBUTE),
            vec![
                (
                    "domain".to_string(),
                    Some(LuaType::DocStringConst(SmolStr::new(domain).into())),
                ),
                (
                    "role".to_string(),
                    Some(LuaType::DocStringConst(SmolStr::new(role).into())),
                ),
                (
                    "field_path".to_string(),
                    Some(LuaType::DocStringConst(SmolStr::new(field_path).into())),
                ),
            ],
        )
    }

    #[test]
    fn call_arg_roles_for_param_keeps_multiple_attributes() {
        let mut signature = LuaSignature::new();
        signature.params.push("name".into());
        signature.param_docs.insert(
            0,
            LuaDocParamInfo {
                name: "name".to_string(),
                type_ref: LuaType::String,
                default_value: None,
                nullable: false,
                description: None,
                attributes: Some(vec![
                    call_arg_attribute("gmod.vgui_panel", "define"),
                    call_arg_attribute("gmod.derma_skin", "reference"),
                ]),
            },
        );

        let roles = signature.call_arg_roles_for_param(0);

        assert_eq!(roles.len(), 2);
        assert_eq!(roles[0].domain, "gmod.vgui_panel");
        assert_eq!(roles[0].role, "define");
        assert_eq!(roles[0].param_idx, 0);
        assert!(roles[0].field_path.is_empty());
        assert_eq!(roles[1].domain, "gmod.derma_skin");
        assert_eq!(roles[1].role, "reference");
        assert_eq!(roles[1].param_idx, 0);
        assert!(roles[1].field_path.is_empty());
    }

    #[test]
    fn call_arg_roles_for_param_keeps_field_path_attributes() {
        let mut signature = LuaSignature::new();
        signature.params.push("panel".into());
        signature.param_docs.insert(
            0,
            LuaDocParamInfo {
                name: "panel".to_string(),
                type_ref: LuaType::Table,
                default_value: None,
                nullable: false,
                description: None,
                attributes: Some(vec![call_arg_field_attribute(
                    "gmod.vgui_panel",
                    "base",
                    "Base.Name",
                )]),
            },
        );

        let roles = signature.call_arg_roles_for_param(0);

        assert_eq!(roles.len(), 1);
        assert_eq!(roles[0].domain, "gmod.vgui_panel");
        assert_eq!(roles[0].role, "base");
        assert_eq!(roles[0].param_idx, 0);
        assert_eq!(roles[0].field_path, vec!["Base", "Name"]);
    }
}
