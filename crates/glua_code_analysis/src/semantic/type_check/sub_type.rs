use std::borrow::Cow;

use crate::{DbIndex, LuaType, LuaTypeDeclId};

/// Checks the subtype relation.
///
/// For a type definition `---@class C: A, B`, `sub_type_ref_id` is `C` and `super_type_ref_id` can be `A` or `B`.
pub fn is_sub_type_of(
    db: &DbIndex,
    sub_type_ref_id: &LuaTypeDeclId,
    super_type_ref_id: &LuaTypeDeclId,
) -> bool {
    SuperTypeWalk::new(Cow::Borrowed(sub_type_ref_id)).reaches(db, super_type_ref_id)
}

/// The supertypes of one type, walked depth first and only as far as the
/// questions asked of it need.
pub(crate) struct SuperTypeWalk<'a> {
    start: Cow<'a, LuaTypeDeclId>,
    started: bool,
    pending: Vec<&'a LuaTypeDeclId>,
    visited: Vec<&'a LuaTypeDeclId>,
    found: Vec<&'a LuaTypeDeclId>,
    found_builtins: Vec<LuaTypeDeclId>,
}

impl<'a> SuperTypeWalk<'a> {
    pub(crate) fn new(start: Cow<'a, LuaTypeDeclId>) -> Self {
        Self {
            start,
            started: false,
            pending: Vec::new(),
            visited: Vec::new(),
            found: Vec::new(),
            found_builtins: Vec::new(),
        }
    }

    /// Whether `target` is the type itself or one of its supertypes.
    pub(crate) fn reaches(&mut self, db: &'a DbIndex, target: &LuaTypeDeclId) -> bool {
        if *self.start == *target
            || self.found.contains(&target)
            || self.found_builtins.contains(target)
        {
            return true;
        }

        let type_index = db.get_type_index();
        loop {
            let current: &LuaTypeDeclId = if self.started {
                let Some(next) = self.pending.pop() else {
                    return false;
                };
                if *next == *self.start || self.visited.contains(&next) {
                    continue;
                }
                self.visited.push(next);
                next
            } else {
                self.started = true;
                &self.start
            };

            let Some(super_types) = type_index.get_super_types_iter(current) else {
                continue;
            };
            let mut reached = false;
            for super_type in super_types {
                let super_id = match super_type {
                    // TODO: when not equal, check whether all required fields match and treat as equal if they do
                    LuaType::Ref(super_id) => super_id,
                    // TODO: should check whether the generic parameters match
                    LuaType::Generic(generic) => generic.get_base_type_id_ref(),
                    _ => {
                        if let Some(base_id) = get_base_type_id(super_type) {
                            reached |= base_id == *target;
                            self.found_builtins.push(base_id);
                        }
                        continue;
                    }
                };
                reached |= super_id == target;
                if !self.found.contains(&super_id) {
                    self.found.push(super_id);
                }
                self.pending.push(super_id);
            }
            if reached {
                return true;
            }
        }
    }
}

pub fn get_base_type_id(typ: &LuaType) -> Option<LuaTypeDeclId> {
    match typ {
        LuaType::Integer | LuaType::IntegerConst(_) | LuaType::DocIntegerConst(_) => {
            Some(LuaTypeDeclId::global("integer"))
        }
        LuaType::Number | LuaType::FloatConst(_) => Some(LuaTypeDeclId::global("number")),
        LuaType::Boolean | LuaType::BooleanConst(_) | LuaType::DocBooleanConst(_) => {
            Some(LuaTypeDeclId::global("boolean"))
        }
        LuaType::String | LuaType::StringConst(_) | LuaType::DocStringConst(_) => {
            Some(LuaTypeDeclId::global("string"))
        }
        LuaType::Table
        | LuaType::TableGeneric(_)
        | LuaType::TableConst(_)
        | LuaType::Tuple(_)
        | LuaType::Array(_) => Some(LuaTypeDeclId::global("table")),
        LuaType::DocFunction(_) | LuaType::Function | LuaType::Signature(_) => {
            Some(LuaTypeDeclId::global("function"))
        }
        LuaType::Thread => Some(LuaTypeDeclId::global("thread")),
        LuaType::Userdata => Some(LuaTypeDeclId::global("userdata")),
        LuaType::Io => Some(LuaTypeDeclId::global("io")),
        LuaType::Global => Some(LuaTypeDeclId::global("global")),
        LuaType::SelfInfer => Some(LuaTypeDeclId::global("self")),
        LuaType::Nil => Some(LuaTypeDeclId::global("nil")),
        _ => None,
    }
}
