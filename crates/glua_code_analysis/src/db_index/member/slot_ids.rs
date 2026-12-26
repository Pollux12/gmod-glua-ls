use std::ops::Deref;

use super::{LuaMemberId, member_id_sort_key};
use crate::db_index::reserve_tight;

/// The ids filed under one owner-key slot, in the slot's sort order. Most
/// slots hold one id, which then lives inline, without a list.
///
/// A list of one id is always `One`, so equal slots have equal shapes.
#[derive(Clone, Default)]
pub(super) enum SlotIds {
    #[default]
    Empty,
    One(LuaMemberId),
    Many(Box<Vec<LuaMemberId>>),
}

const _: () = assert!(std::mem::size_of::<SlotIds>() == 24);

impl Deref for SlotIds {
    type Target = [LuaMemberId];

    fn deref(&self) -> &[LuaMemberId] {
        match self {
            Self::Empty => &[],
            Self::One(id) => std::slice::from_ref(id),
            Self::Many(ids) => ids.as_slice(),
        }
    }
}

impl SlotIds {
    pub(super) fn as_slice(&self) -> &[LuaMemberId] {
        self
    }

    /// Files `id` at `at`, which keeps the slot's order.
    pub(super) fn insert(&mut self, at: usize, id: LuaMemberId) {
        match self {
            Self::Empty => *self = Self::One(id),
            Self::One(existing) => {
                let existing = *existing;
                let pair = if at == 0 {
                    vec![id, existing]
                } else {
                    vec![existing, id]
                };
                *self = Self::Many(Box::new(pair));
            }
            Self::Many(ids) => {
                reserve_tight(ids);
                ids.insert(at, id);
            }
        }
    }

    /// Files `id` in [`member_id_sort_key`] order unless the slot holds it.
    /// Returns whether it was new.
    pub(super) fn insert_sorted(&mut self, id: LuaMemberId) -> bool {
        match self.binary_search_by_key(&member_id_sort_key(id), |existing| {
            member_id_sort_key(*existing)
        }) {
            Ok(_) => false,
            Err(at) => {
                self.insert(at, id);
                true
            }
        }
    }

    /// Whether a slot kept in [`member_id_sort_key`] order holds `id`.
    pub(super) fn holds_sorted(&self, id: LuaMemberId) -> bool {
        self.binary_search_by_key(&member_id_sort_key(id), |existing| {
            member_id_sort_key(*existing)
        })
        .is_ok()
    }

    /// Drops `id` from a slot kept in [`member_id_sort_key`] order. Returns
    /// whether it was there.
    pub(super) fn remove_sorted(&mut self, id: LuaMemberId) -> bool {
        let Ok(at) = self.binary_search_by_key(&member_id_sort_key(id), |existing| {
            member_id_sort_key(*existing)
        }) else {
            return false;
        };
        match self {
            Self::Empty => return false,
            Self::One(_) => *self = Self::Empty,
            Self::Many(ids) => {
                if ids.len() == 2 {
                    *self = Self::One(ids[1 - at]);
                } else {
                    ids.remove(at);
                }
            }
        }
        true
    }

    pub(super) fn retain(&mut self, keep: impl FnMut(&LuaMemberId) -> bool) {
        match self {
            Self::Empty => {}
            Self::One(id) => {
                let mut keep = keep;
                if !keep(id) {
                    *self = Self::Empty;
                }
            }
            Self::Many(ids) => {
                ids.retain(keep);
                match ids.len() {
                    0 => *self = Self::Empty,
                    1 => *self = Self::One(ids[0]),
                    _ => {}
                }
            }
        }
    }
}

impl From<Vec<LuaMemberId>> for SlotIds {
    fn from(ids: Vec<LuaMemberId>) -> Self {
        match ids.as_slice() {
            [] => Self::Empty,
            [id] => Self::One(*id),
            _ => Self::Many(Box::new(ids)),
        }
    }
}

impl PartialEq for SlotIds {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SlotIds {}

impl std::fmt::Debug for SlotIds {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<'a> IntoIterator for &'a SlotIds {
    type Item = &'a LuaMemberId;
    type IntoIter = std::slice::Iter<'a, LuaMemberId>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use glua_parser::{LuaSyntaxId, LuaSyntaxKind};
    use rowan::TextRange;

    use super::*;
    use crate::FileId;

    fn member_id(file: u32, start: u32) -> LuaMemberId {
        LuaMemberId::new(
            LuaSyntaxId::new(
                LuaSyntaxKind::TableFieldAssign.into(),
                TextRange::new(start.into(), (start + 4).into()),
            ),
            FileId::new(file),
        )
    }

    #[test]
    fn slot_ids_insert_remove_and_retain_preserve_order_and_shape() {
        let a = member_id(1, 0);
        let b = member_id(1, 10);
        let c = member_id(1, 20);
        let d = member_id(2, 0);

        let mut slot = SlotIds::default();
        assert!(slot.is_empty());
        assert!(slot.insert_sorted(c));
        assert!(matches!(slot, SlotIds::One(id) if id == c));
        assert!(!slot.insert_sorted(c));

        assert!(slot.insert_sorted(a));
        assert_eq!(slot.as_slice(), &[a, c]);
        assert!(slot.insert_sorted(d));
        assert!(slot.insert_sorted(b));
        assert_eq!(slot.as_slice(), &[a, b, c, d]);

        assert!(slot.remove_sorted(b));
        assert!(!slot.remove_sorted(b));
        assert_eq!(slot.as_slice(), &[a, c, d]);

        slot.retain(|id| id.file_id == FileId::new(1));
        assert_eq!(slot.as_slice(), &[a, c]);

        assert!(slot.remove_sorted(a));
        assert!(matches!(slot, SlotIds::One(id) if id == c));

        slot.retain(|_| false);
        assert!(matches!(slot, SlotIds::Empty));
    }
}
