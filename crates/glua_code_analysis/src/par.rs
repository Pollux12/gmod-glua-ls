//! Loops over vectors and slices on rayon's current pool.
//!
//! The scheduling is compiled once, for [`for_each_index`]; each caller adds
//! only its own loop body. A rayon iterator chain compiles a scheduler of its
//! own instead, and has the compiler prove every type in it `Send` or `Sync`
//! again, which is slow for a body that captures the index.

use std::mem::ManuallyDrop;

/// Calls `f` with every index below `len`. A job takes at least `min_len` of
/// them.
fn for_each_index(len: usize, min_len: usize, f: &(dyn Fn(usize) + Sync)) {
    use rayon::prelude::*;
    (0..len).into_par_iter().with_min_len(min_len).for_each(f);
}

/// Runs `job` on `scope`'s pool. Boxed, so each caller compiles its own job
/// and none of the scheduling.
pub(crate) fn spawn<'scope>(scope: &rayon::Scope<'scope>, job: Box<dyn FnOnce() + Send + 'scope>) {
    scope.spawn(move |_| job());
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

/// Calls `f` with each of `items`.
pub(crate) fn for_each<T: Send>(items: Vec<T>, f: impl Fn(T) + Sync) {
    map(items, f);
}

/// Calls `f` with each of `items`.
pub(crate) fn for_each_mut<T: Send>(items: &mut [T], f: impl Fn(&mut T) + Sync) {
    let len = items.len();
    let items = Elements(items.as_mut_ptr());
    // SAFETY: each index below `len` is visited once, so the borrows are of
    // separate elements of `items`, borrowed mutably for the whole loop.
    for_each_index(len, 1, &|at| f(unsafe { &mut *items.at(at) }));
}

/// What `f` returns for each index below `len`, in order. A job takes at
/// least `min_len` of them.
pub(crate) fn map_indices<R: Send>(
    len: usize,
    min_len: usize,
    f: impl Fn(usize) -> R + Sync,
) -> Vec<R> {
    let mut mapped = Vec::with_capacity(len);
    let to = Elements::<R>(mapped.as_mut_ptr());
    // SAFETY: each index below `len` is written once within the capacity of
    // `mapped`. A panic leaks what was written.
    for_each_index(len, min_len, &|at| unsafe { to.at(at).write(f(at)) });
    // SAFETY: the loop wrote all of `mapped`.
    unsafe { mapped.set_len(len) };
    mapped
}

/// What `f` returns for each of `items`, in order. A job takes at least
/// `min_len` of them.
pub(crate) fn map_ref<T: Sync, R: Send>(
    items: &[T],
    min_len: usize,
    f: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    map_indices(items.len(), min_len, |at| f(&items[at]))
}

/// What `f` returns for each of `items`, in order.
pub(crate) fn map<T: Send, R: Send>(items: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    let len = items.len();
    let mut items = ManuallyDrop::new(items);
    let from = Elements(items.as_mut_ptr());
    // SAFETY: each index below `len` is read out of `items` once. A panic
    // leaks the items.
    let mapped = map_indices(len, 1, |at| f(unsafe { from.at(at).read() }));
    // SAFETY: the loop moved everything out of `items`, which keeps only its
    // allocation.
    unsafe {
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
