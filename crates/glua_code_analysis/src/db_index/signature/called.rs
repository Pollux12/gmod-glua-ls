//! Narrow views of a signature: what a reader sees that does not go through its
//! parameter list, each recorded as a fact of its own.

use std::hash::{Hash, Hasher};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

use rowan::TextRange;

use super::signature::{
    LuaClassNameReturnAlias, LuaDocReturnInfo, LuaFalsyParamNilFreeReturnSlot,
    LuaFalsyParamReturnAlias, LuaInstanceReturnAlias, LuaNoDiscard, LuaSignature, LuaSignatureId,
    SignatureReturnStatus,
};
use super::{AsyncState, LuaSignatureCast};
use crate::db_index::derivation::{self, FactKey};
use crate::{InFiled, LuaFunctionType, LuaType, TypeVisitTrait};

/// What a signature's declaration says short of naming a parameter: whether it
/// gives its arguments roles, and how it is declared.
#[derive(Debug, Clone, Copy)]
pub struct SignatureTraits<'a>(&'a LuaSignature);

impl SignatureTraits<'_> {
    pub fn has_call_arg_roles(self) -> bool {
        self.0.has_call_arg_roles()
    }

    pub fn is_colon_define(self) -> bool {
        self.0.is_colon_define
    }

    pub fn is_member_define(self) -> bool {
        self.0.is_member_define
    }

    fn values(self) -> [bool; 3] {
        [
            self.has_call_arg_roles(),
            self.is_colon_define(),
            self.is_member_define(),
        ]
    }
}

impl Hash for SignatureTraits<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.values().hash(state);
    }
}

/// How far each call decides what a signature takes and returns, by its
/// declaration or by what its body was inferred to return.
#[derive(Debug, Clone, Copy)]
pub struct PerCallTraits<'a>(&'a LuaSignature);

impl PerCallTraits<'_> {
    pub fn has_special_call_params(self) -> bool {
        self.0.has_special_call_params()
    }

    /// Whether what it takes or returns is decided per call: it declares
    /// generic params or special-call params, or mentions a template.
    pub fn is_generic_callable(self) -> bool {
        self.0.is_generic()
            || self.0.has_special_call_params()
            || self.0.param_types().any(LuaType::contain_tpl)
            || self
                .0
                .return_docs
                .iter()
                .any(|docs| docs.type_ref.contain_tpl())
    }

    fn values(self) -> [bool; 2] {
        [self.has_special_call_params(), self.is_generic_callable()]
    }
}

impl Hash for PerCallTraits<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.values().hash(state);
    }
}

/// The answers of a signature's [`SignatureTraits`] and [`PerCallTraits`].
#[derive(Debug, Clone, Copy)]
pub(super) struct TraitValues {
    declared: [bool; 3],
    per_call: [bool; 2],
}

impl TraitValues {
    /// Records a write of each of the traits of `id` that `now` answers
    /// otherwise.
    pub(super) fn note_changes(self, id: LuaSignatureId, now: Self) {
        if self.declared != now.declared {
            derivation::note_write(|| FactKey::SignatureTraits(id));
        }
        if self.per_call != now.per_call {
            derivation::note_write(|| FactKey::SignaturePerCall(id));
        }
    }
}

/// A signature open for writing. Letting it go records a write of those of
/// its traits that changed meanwhile.
#[derive(Debug)]
pub struct SignatureMut<'a> {
    id: LuaSignatureId,
    signature: &'a mut LuaSignature,
    /// Its traits as it was opened, while a derivation records its writes.
    opened_with: Option<TraitValues>,
}

impl<'a> SignatureMut<'a> {
    pub(super) fn open(id: LuaSignatureId, signature: &'a mut LuaSignature) -> Self {
        let opened_with = derivation::recording().then(|| signature.trait_values());
        Self {
            id,
            signature,
            opened_with,
        }
    }
}

impl Deref for SignatureMut<'_> {
    type Target = LuaSignature;

    fn deref(&self) -> &LuaSignature {
        self.signature
    }
}

impl DerefMut for SignatureMut<'_> {
    fn deref_mut(&mut self) -> &mut LuaSignature {
        self.signature
    }
}

impl Drop for SignatureMut<'_> {
    fn drop(&mut self) {
        if let Some(opened_with) = self.opened_with {
            opened_with.note_changes(self.id, self.signature.trait_values());
        }
    }
}

/// What a call passes: how many arguments, and whether it is a `:` call, which
/// passes its receiver before them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PassedArgs(u32);

impl PassedArgs {
    pub(crate) fn new(count: usize, by_colon: bool) -> Self {
        Self((count as u32) << 1 | u32::from(by_colon))
    }

    fn values(self) -> usize {
        (self.0 >> 1) as usize + usize::from(self.0 & 1 == 1)
    }
}

/// The params of a signature whose type tells values apart.
#[derive(Debug, Clone, Copy)]
pub(crate) struct TypedParams<'a>(&'a LuaSignature);

impl<'a> TypedParams<'a> {
    /// Whether every call of the signature takes these, as they are declared.
    pub(crate) fn is_fixed(self) -> bool {
        self.0.has_fixed_params()
    }

    pub(crate) fn is_colon_define(self) -> bool {
        self.0.is_colon_define
    }

    /// The params and their places.
    pub(crate) fn iter(self) -> impl Iterator<Item = (usize, &'a str, &'a LuaType)> {
        let signature = self.0;
        signature
            .params
            .iter()
            .enumerate()
            .filter_map(move |(idx, name)| {
                let typ = &signature.param_docs.get(&idx)?.type_ref;
                is_typed_param(name, typ).then_some((idx, name.as_str(), typ))
            })
    }
}

impl Hash for TypedParams<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.is_fixed().hash(state);
        self.is_colon_define().hash(state);
        for param in self.iter() {
            param.hash(state);
            self.0
                .param_docs
                .get(&param.0)
                .is_some_and(|doc| doc.default_value.is_some())
                .hash(state);
        }
    }
}

/// Whether the type `typ` of a param called `name` tells values apart. A
/// vararg's always counts: it is what every further argument is for.
pub(crate) fn is_typed_param(name: &str, typ: &LuaType) -> bool {
    name == "..." || !matches!(typ, LuaType::Any | LuaType::Unknown | LuaType::Never)
}

/// What a signature lets a condition that calls it prove, by its return type or
/// its `---@return_cast`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct SignatureNarrowing<'a>(&'a LuaSignature);

impl<'a> SignatureNarrowing<'a> {
    /// The return type, when it is a guard or is resolved per call.
    pub(crate) fn guard_return(self) -> Option<LuaType> {
        let return_type = self.0.get_return_type();
        (matches!(return_type, LuaType::TypeGuard(_) | LuaType::Call(_))
            || return_type.contain_tpl())
        .then_some(return_type)
    }

    pub(crate) fn return_cast(self) -> Option<&'a LuaSignatureCast> {
        self.0.return_cast.as_deref()
    }
}

impl Hash for SignatureNarrowing<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.guard_return().hash(state);
        self.return_cast().hash(state);
    }
}

/// A signature for a reader that calls it: everything but its parameter list,
/// which [`Self::with_params`] records a read of.
#[derive(Debug, Clone, Copy)]
pub struct CalledSignature<'a> {
    id: LuaSignatureId,
    signature: &'a LuaSignature,
}

impl<'a> CalledSignature<'a> {
    pub(super) fn new(id: LuaSignatureId, signature: &'a LuaSignature) -> Self {
        Self { id, signature }
    }

    pub fn id(self) -> LuaSignatureId {
        self.id
    }

    /// The whole signature, its parameter list included.
    pub fn with_params(self) -> &'a LuaSignature {
        derivation::note_signature_read(self.id);
        self.signature
    }

    /// The function a call of it calls. Its params are covered by the reader's
    /// record only once [`Self::with_params`] was asked for: until then only
    /// its return may be used.
    pub(crate) fn function(self) -> LuaFunctionType {
        LuaFunctionType::new(
            self.signature.async_state,
            self.signature.is_colon_define,
            self.signature.is_vararg,
            self.signature.get_type_params(),
            self.signature.get_return_type(),
        )
        .with_optional_params(self.signature.get_param_optional_flags())
    }

    pub fn params_decide_result(self) -> bool {
        self.signature.params_decide_result()
    }

    pub fn is_generic(self) -> bool {
        self.signature.is_generic()
    }

    pub fn overloads(self) -> &'a [Arc<LuaFunctionType>] {
        self.signature.overloads()
    }

    pub fn is_resolve_return(self) -> bool {
        self.signature.is_resolve_return()
    }

    /// Whether its return comes from its documentation or from the slot it
    /// fills, not from its body.
    pub fn has_documented_return(self) -> bool {
        self.signature.resolve_return == SignatureReturnStatus::DocResolve
    }

    pub fn is_colon_define(self) -> bool {
        self.signature.is_colon_define
    }

    pub fn nodiscard(self) -> Option<&'a LuaNoDiscard> {
        self.signature.nodiscard()
    }

    pub fn async_state(self) -> AsyncState {
        self.signature.async_state
    }

    pub fn return_docs(self) -> &'a [LuaDocReturnInfo] {
        &self.signature.return_docs
    }

    pub fn get_return_type(self) -> LuaType {
        self.signature.get_return_type()
    }

    pub fn return_cast(self) -> Option<&'a LuaSignatureCast> {
        self.signature.return_cast.as_deref()
    }

    pub fn nil_return_guard_params(self) -> &'a [usize] {
        self.signature.nil_return_guard_params()
    }

    pub fn falsy_param_nil_free_return_slots(self) -> &'a [LuaFalsyParamNilFreeReturnSlot] {
        self.signature.falsy_param_nil_free_return_slots()
    }

    pub fn falsy_param_return_aliases(self) -> &'a [LuaFalsyParamReturnAlias] {
        self.signature.falsy_param_return_aliases()
    }

    pub fn direct_param_return_alias(self) -> Option<usize> {
        self.signature.direct_param_return_alias()
    }

    pub fn class_name_param_return_alias(self) -> Option<&'a LuaClassNameReturnAlias> {
        self.signature.class_name_param_return_alias()
    }

    pub fn instance_return_alias(self) -> Option<&'a LuaInstanceReturnAlias> {
        self.signature.instance_return_alias()
    }

    pub fn returns_receiver(self) -> bool {
        self.signature.returns_receiver()
    }

    /// Whether `value` is one the function returns and evaluates anew on every
    /// call. The reader's record covers the values its return names; asking
    /// about another records a read of the whole signature.
    pub fn returns_fresh(self, value: &InFiled<TextRange>) -> bool {
        let mut is_named = false;
        self.signature
            .visit_returned_values(&mut |named| is_named |= named == value);
        if !is_named {
            derivation::note_signature_read(self.id);
        }
        self.signature.returns_fresh(self.id, value)
    }

    pub fn require_guard_param(self) -> Option<usize> {
        self.signature.require_guard_param()
    }
}

impl LuaSignature {
    pub(super) fn typed_params(&self) -> TypedParams<'_> {
        TypedParams(self)
    }

    pub(super) fn narrowing(&self) -> SignatureNarrowing<'_> {
        SignatureNarrowing(self)
    }

    /// Whether every call of it takes its params as they are declared: it has
    /// no overload and nothing generic.
    fn has_fixed_params(&self) -> bool {
        self.overloads().is_empty() && !self.per_call_traits().is_generic_callable()
    }

    /// Whether a call that passes `passed` surely leaves out no param that has
    /// to be given and passes no value that no param takes.
    pub(super) fn accepts(&self, passed: PassedArgs) -> bool {
        if !self.has_fixed_params() {
            return false;
        }
        let Some(passed) = passed
            .values()
            .checked_sub(usize::from(self.is_colon_define))
        else {
            return false;
        };
        let type_of = |idx: usize| self.param_docs.get(&idx).map(|info| &info.type_ref);
        if passed > self.params.len() {
            return self.params.last().is_some_and(|name| name == "...")
                || type_of(self.params.len().wrapping_sub(1)).is_some_and(LuaType::is_variadic);
        }
        self.params
            .iter()
            .enumerate()
            .skip(passed)
            .take_while(|(_, name)| *name != "...")
            .all(|(idx, _)| {
                type_of(idx).is_none_or(|typ| {
                    matches!(typ, LuaType::Any | LuaType::Unknown) || typ.is_nullable()
                })
            })
    }

    pub(super) fn traits(&self) -> SignatureTraits<'_> {
        SignatureTraits(self)
    }

    pub(super) fn per_call_traits(&self) -> PerCallTraits<'_> {
        PerCallTraits(self)
    }

    pub(super) fn trait_values(&self) -> TraitValues {
        TraitValues {
            declared: self.traits().values(),
            per_call: self.per_call_traits().values(),
        }
    }

    /// Visits where each value its return names is made.
    fn visit_returned_values(&self, visit: &mut dyn FnMut(&InFiled<TextRange>)) {
        for docs in &self.return_docs {
            visit_through_instances(&docs.type_ref, &mut |typ| match typ {
                LuaType::TableConst(made_at) => visit(made_at),
                LuaType::Instance(instance) => visit(instance.get_range()),
                _ => {}
            });
        }
    }

    fn returns_fresh(&self, id: LuaSignatureId, value: &InFiled<TextRange>) -> bool {
        value.file_id == id.get_file_id()
            && value.value.start() >= id.get_position()
            && self
                .fresh_returned_values()
                .contains(&(value.value - id.get_position()))
    }

    /// Whether each value its return names is one [`Self::returns_fresh`].
    pub(super) fn returned_freshness(&self, id: LuaSignatureId) -> Vec<bool> {
        let mut fresh = Vec::new();
        if !self.fresh_returned_values().is_empty() {
            self.visit_returned_values(&mut |value| fresh.push(self.returns_fresh(id, value)));
        }
        fresh
    }

    /// The declared types of its params, in order.
    fn param_types(&self) -> impl Iterator<Item = &LuaType> {
        self.param_docs
            .iter()
            .filter(|(idx, _)| **idx < self.params.len())
            .map(|(_, info)| &info.type_ref)
    }

    /// Whether what a call of it returns can depend on its parameter list: an
    /// overload is chosen, or a template or `self` is bound, by matching the
    /// arguments against it.
    pub(super) fn params_decide_result(&self) -> bool {
        let bound_per_call = |typ: &LuaType| {
            let mut bound = typ.contain_tpl();
            visit_through_instances(typ, &mut |typ| {
                bound |= matches!(typ, LuaType::SelfInfer | LuaType::Call(_));
            });
            bound
        };
        self.is_generic()
            || !self.overloads().is_empty()
            || self.param_types().any(bound_per_call)
            || self
                .return_docs
                .iter()
                .any(|docs| bound_per_call(&docs.type_ref))
    }
}

/// Visits `typ` and every type it is made of, an instance's base included.
fn visit_through_instances(typ: &LuaType, visit: &mut dyn FnMut(&LuaType)) {
    typ.visit_type(&mut |typ| {
        visit(typ);
        if let LuaType::Instance(instance) = typ {
            visit_through_instances(instance.get_base(), visit);
        }
    });
}
