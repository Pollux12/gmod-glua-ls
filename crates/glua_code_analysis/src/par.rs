//! Parallel maps over vectors on rayon's current pool.
//!
//! The scheduling is compiled once, for [`for_each_index`]; each caller adds
//! only its own loop body, so a map in a type with many instances stays cheap
//! to compile.

use std::mem::ManuallyDrop;

/// Calls `f` with every index below `len`.
fn for_each_index(len: usize, f: &(dyn Fn(usize) + Sync)) {
    use rayon::prelude::*;
    (0..len).into_par_iter().for_each(f);
}

/// A buffer whose elements each belong to one index of a loop.
struct Elements<T>(*mut T);

// SAFETY: every index of a loop is visited once, so no two threads reach the
// same element; an element moves to the thread that visits it.
unsafe impl<T: Send> Sync for Elements<T> {}

impl<T> Elements<T> {
    /// # Safety
    /// `at` is within the buffer.
    unsafe fn at(&self, at: usize) -> *mut T {
        unsafe { self.0.add(at) }
    }
}

/// What `f` returns for each of `items`, in order.
pub(crate) fn map<T: Send, R: Send>(items: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    let len = items.len();
    let mut items = ManuallyDrop::new(items);
    let mut mapped = Vec::with_capacity(len);
    let from = Elements(items.as_mut_ptr());
    let to = Elements::<R>(mapped.as_mut_ptr());
    // SAFETY: each index below `len` is read out of `items` once and written
    // once within the capacity of `mapped`. A panic leaks both buffers.
    for_each_index(len, &|at| unsafe {
        to.at(at).write(f(from.at(at).read()));
    });
    // SAFETY: the loop wrote all of `mapped` and moved everything out of
    // `items`, which keeps only its allocation.
    unsafe {
        mapped.set_len(len);
        items.set_len(0);
        ManuallyDrop::drop(&mut items);
    }
    mapped
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;

    #[gtest]
    fn map_keeps_order_and_moves_each_item_once() {
        let items = (0..1000).map(|at| at.to_string()).collect::<Vec<_>>();
        let mapped = super::map(items.clone(), |item| format!("{item}!"));
        let expected = items
            .iter()
            .map(|item| format!("{item}!"))
            .collect::<Vec<_>>();
        assert_that!(mapped, eq(&expected));
    }
}
