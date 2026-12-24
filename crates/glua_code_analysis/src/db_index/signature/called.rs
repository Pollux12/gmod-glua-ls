//! Narrow views of a signature: what a reader sees that does not go through its
//! parameter list, each recorded as a fact of its own.

use std::hash::{Hash, Hasher};
use std::sync::Arc;

use rowan::TextRange;

use super::signature::{
    LuaClassNameReturnAlias, LuaDocReturnInfo, LuaFalsyParamNilFreeReturnSlot,
    LuaFalsyParamReturnAlias, LuaInstanceReturnAlias, LuaSignature, LuaSignatureId,
    SignatureReturnStatus,
};
use super::{AsyncState, LuaSignatureCast};
use crate::db_index::derivation;
use crate::{InFiled, LuaFunctionType, LuaType, TypeVisitTrait};

/// What a signature's declaration says short of naming a parameter: whether it
/// has params of some special sort, and how it is declared.
#[derive(Debug, Clone, Copy)]
pub struct SignatureTraits<'a>(&'a LuaSignature);

impl SignatureTraits<'_> {
    pub fn has_special_call_params(self) -> bool {
        self.0.has_special_call_params()
    }

    pub fn has_call_arg_roles(self) -> bool {
        self.0.has_call_arg_roles()
    }

    pub fn is_colon_define(self) -> bool {
        self.0.is_colon_define
    }

    pub fn is_member_define(self) -> bool {
        self.0.is_member_define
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
}

impl Hash for SignatureTraits<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.has_special_call_params().hash(state);
        self.has_call_arg_roles().hash(state);
        self.is_colon_define().hash(state);
        self.is_member_define().hash(state);
        self.is_generic_callable().hash(state);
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
    pub(super) fn traits(&self) -> SignatureTraits<'_> {
        SignatureTraits(self)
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
