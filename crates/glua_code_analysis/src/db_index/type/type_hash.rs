use std::{
    cell::RefCell,
    hash::{DefaultHasher, Hash, Hasher},
};

use rustc_hash::{FxBuildHasher, FxHashMap};

use crate::db_index::derivation;

use super::{LuaType, type_visit_trait::TYPES_WALKED_PLAINLY, types::payload_address};

/// The types of the one being hashed, by where they are: those it has hashed as
/// part of it, and the hashes of those it hashed apart.
struct HashedTypes {
    depth: usize,
    in_place: usize,
    apart: FxHashMap<(u8, usize), u64>,
}

thread_local! {
    static HASHED_TYPES: RefCell<HashedTypes> = const {
        RefCell::new(HashedTypes {
            depth: 0,
            in_place: 0,
            apart: FxHashMap::with_hasher(FxBuildHasher),
        })
    };
}

/// Hashes all that `typ` holds, for a fingerprint.
///
/// Past the first [`TYPES_WALKED_PLAINLY`] types in it, each type stands as a
/// hash of its own, taken once however many types share it. Which do depends on
/// what `typ` holds alone, never on what is shared, so equal types hash alike.
pub(super) fn hash_type_content<H: Hasher>(typ: &LuaType, state: &mut H) {
    let Some(address) = payload_address(typ) else {
        typ.hash_content(state);
        return;
    };
    let in_place = HASHED_TYPES.with_borrow_mut(|hashed| {
        hashed.depth += 1;
        hashed.in_place += 1;
        hashed.in_place <= TYPES_WALKED_PLAINLY
    });
    let _leave = LeaveType;
    if in_place {
        typ.hash_content(state);
        return;
    }
    let known = HASHED_TYPES.with_borrow(|hashed| hashed.apart.get(&address).copied());
    let hash = known.unwrap_or_else(|| {
        derivation::list_positions_once();
        let mut own = DefaultHasher::new();
        typ.hash_content(&mut own);
        let hash = own.finish();
        HASHED_TYPES.with_borrow_mut(|hashed| hashed.apart.insert(address, hash));
        hash
    });
    hash.hash(state);
}

/// Leaves a type, forgetting every address once the outermost is hashed: only
/// while it is borrowed do they name the same types.
struct LeaveType;

impl Drop for LeaveType {
    fn drop(&mut self) {
        HASHED_TYPES.with_borrow_mut(|hashed| {
            hashed.depth -= 1;
            if hashed.depth == 0 {
                hashed.in_place = 0;
                hashed.apart.clear();
            }
        });
    }
}
