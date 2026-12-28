use rustc_hash::FxHashSet;

use super::types::payload_address;
use crate::{LuaMemberOwner, LuaType};

/// The types a walk meets before it tells them apart. Most walks end sooner and
/// repeat next to nothing; a longer one repeats no more than these.
pub(crate) const TYPES_WALKED_PLAINLY: usize = 32;

/// The types a walk has met. Types share what they hold, so a walk that went
/// into each as often as it is held would go through a type nested `n` deep up
/// to `2^n` times.
#[derive(Default)]
pub(crate) struct WalkedTypes {
    met: usize,
    addresses: FxHashSet<(u8, usize)>,
}

impl WalkedTypes {
    /// Whether the walk still has to go into `typ`.
    pub(crate) fn enter(&mut self, typ: &LuaType) -> bool {
        let Some(address) = payload_address(typ) else {
            return true;
        };
        self.met += 1;
        self.met <= TYPES_WALKED_PLAINLY || self.addresses.insert(address)
    }
}

pub trait TypeVisitTrait {
    /// Whether `is_wanted` of a type directly in this one.
    fn any_part<'a>(&'a self, is_wanted: &mut impl FnMut(&'a LuaType) -> bool) -> bool;

    /// Visits the types in this one at any depth, each at least once: first
    /// itself, where it is a [`LuaType`].
    fn visit_type(&self, f: &mut impl FnMut(&LuaType)) {
        let mut walked = WalkedTypes::default();
        self.any_part(&mut |part| {
            part.visit_once(f, &mut walked);
            false
        });
    }

    fn contain_tpl(&self) -> bool {
        let mut walked = WalkedTypes::default();
        self.any_part(&mut |part| part.contains_tpl_once(&mut walked))
    }
}

impl TypeVisitTrait for LuaType {
    fn any_part<'a>(&'a self, is_wanted: &mut impl FnMut(&'a LuaType) -> bool) -> bool {
        match self {
            LuaType::Array(base) => base.any_part(is_wanted),
            LuaType::Call(base) => base.any_part(is_wanted),
            LuaType::Tuple(base) => base.any_part(is_wanted),
            LuaType::DocFunction(base) => base.any_part(is_wanted),
            LuaType::Object(base) => base.any_part(is_wanted),
            LuaType::Union(base) => base.any_part(is_wanted),
            LuaType::Intersection(base) => base.any_part(is_wanted),
            LuaType::MergedTable(base) => base.any_part(is_wanted),
            LuaType::Generic(base) => base.any_part(is_wanted),
            LuaType::Variadic(multi) => multi.any_part(is_wanted),
            LuaType::TableGeneric(params) => params.iter().any(is_wanted),
            LuaType::MultiLineUnion(inner) => inner.any_part(is_wanted),
            LuaType::TypeGuard(inner) => is_wanted(inner),
            LuaType::Conditional(inner) => inner.any_part(is_wanted),
            LuaType::TableOf(inner) => is_wanted(inner),
            _ => false,
        }
    }

    fn visit_type(&self, f: &mut impl FnMut(&LuaType)) {
        self.visit_once(f, &mut WalkedTypes::default());
    }

    fn contain_tpl(&self) -> bool {
        self.contains_tpl_once(&mut WalkedTypes::default())
    }
}

impl LuaType {
    pub fn contain_tpl(&self) -> bool {
        TypeVisitTrait::contain_tpl(self)
    }

    fn visit_once(&self, f: &mut impl FnMut(&LuaType), walked: &mut WalkedTypes) {
        if !walked.enter(self) {
            return;
        }
        f(self);
        self.any_part(&mut |part| {
            part.visit_once(f, walked);
            false
        });
    }

    fn contains_tpl_once(&self, walked: &mut WalkedTypes) -> bool {
        match self {
            LuaType::TplRef(_)
            | LuaType::StrTplRef(_)
            | LuaType::ConstTplRef(_)
            | LuaType::SelfInfer
            | LuaType::Mapped(_) => true,
            LuaType::TableOf(_) => false,
            _ => walked.enter(self) && self.any_part(&mut |part| part.contains_tpl_once(walked)),
        }
    }

    /// Includes identity-bearing bases, keys and constraints that inference's visitor skips.
    pub(crate) fn visit_type_identities(&self, f: &mut impl FnMut(&LuaType)) {
        self.visit_identities_once(f, &mut WalkedTypes::default());
    }

    fn visit_identities_once(&self, f: &mut impl FnMut(&LuaType), walked: &mut WalkedTypes) {
        if !walked.enter(self) {
            return;
        }
        f(self);
        for table in self
            .get_holders()
            .iter()
            .filter_map(LuaMemberOwner::get_element_range)
        {
            f(&LuaType::TableConst(table.clone()));
        }
        match self {
            LuaType::Instance(instance) => instance.get_base().visit_identities_once(f, walked),
            LuaType::DocAttribute(attribute) => {
                for (_, typ) in attribute.get_params() {
                    if let Some(typ) = typ {
                        typ.visit_identities_once(f, walked);
                    }
                }
            }
            LuaType::TplRef(tpl) | LuaType::ConstTplRef(tpl) => {
                if let Some(constraint) = tpl.get_constraint() {
                    constraint.visit_identities_once(f, walked);
                }
            }
            LuaType::StrTplRef(tpl) => {
                if let Some(constraint) = tpl.get_constraint() {
                    constraint.visit_identities_once(f, walked);
                }
            }
            LuaType::Mapped(mapped) => {
                if let Some(constraint) = &mapped.param.1.type_constraint {
                    constraint.visit_identities_once(f, walked);
                }
                mapped.value.visit_identities_once(f, walked);
            }
            LuaType::Object(object) => {
                for key in object.get_fields().keys() {
                    if let crate::LuaMemberKey::ExprType(typ) = key {
                        typ.visit_identities_once(f, walked);
                    }
                }
            }
            LuaType::Conditional(conditional) => {
                for param in conditional.get_infer_params() {
                    if let Some(constraint) = &param.type_constraint {
                        constraint.visit_identities_once(f, walked);
                    }
                }
            }
            LuaType::Unknown
            | LuaType::Any
            | LuaType::Nil
            | LuaType::Table
            | LuaType::Userdata
            | LuaType::Function
            | LuaType::Thread
            | LuaType::Boolean
            | LuaType::String
            | LuaType::Integer
            | LuaType::Number
            | LuaType::Io
            | LuaType::SelfInfer
            | LuaType::Global
            | LuaType::Never
            | LuaType::BooleanConst(_)
            | LuaType::StringConst(_)
            | LuaType::IntegerConst(_)
            | LuaType::FloatConst(_)
            | LuaType::TableConst(_)
            | LuaType::Ref(_)
            | LuaType::Def(_)
            | LuaType::Signature(_)
            | LuaType::DocStringConst(_)
            | LuaType::DocIntegerConst(_)
            | LuaType::DocBooleanConst(_)
            | LuaType::Namespace(_)
            | LuaType::Language(_)
            | LuaType::ModuleRef(_)
            | LuaType::ConditionalInfer(_)
            | LuaType::Array(_)
            | LuaType::Tuple(_)
            | LuaType::DocFunction(_)
            | LuaType::Union(_)
            | LuaType::Intersection(_)
            | LuaType::MergedTable(_)
            | LuaType::Generic(_)
            | LuaType::TableGeneric(_)
            | LuaType::Variadic(_)
            | LuaType::Call(_)
            | LuaType::MultiLineUnion(_)
            | LuaType::TypeGuard(_)
            | LuaType::TableOf(_) => {}
        }
        self.any_part(&mut |part| {
            part.visit_identities_once(f, walked);
            false
        });
    }
}
