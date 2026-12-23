use std::{cell::RefCell, rc::Rc};

use rustc_hash::FxHashSet;

use crate::{InferFailReason, LuaTypeDeclId};

pub type InferGuardRef = Rc<InferGuard>;

/// Guard to prevent infinite recursion with optimized lazy allocation
///
/// This guard uses a lazy allocation strategy:
/// - Fork is zero-cost (no HashSet allocation)
/// - The first type a level visits is held inline; a second one allocates
/// - Most child guards never allocate memory if they only read from parents
///
/// # Memory Layout
/// ```text
/// Root: current=[A, B] parent=None  (allocated on second write)
///   |
///   +-- Child1: current=[] parent=Root  (no allocation!)
///   |     |
///   |     +-- GrandChild: current=[C] parent=Child1  (no allocation!)
///   |
///   +-- Child2: current=[] parent=Root  (no allocation!)
/// ```
#[derive(Debug, Clone)]
pub struct InferGuard {
    /// Current level's visited types, none of them in the parent chain
    current: RefCell<VisitedTypes>,
    parent: Option<Rc<InferGuard>>,
}

#[derive(Debug, Clone, Default)]
enum VisitedTypes {
    #[default]
    Empty,
    One(LuaTypeDeclId),
    Many(FxHashSet<LuaTypeDeclId>),
}

impl VisitedTypes {
    fn contains(&self, type_id: &LuaTypeDeclId) -> bool {
        match self {
            Self::Empty => false,
            Self::One(visited) => visited == type_id,
            Self::Many(visited) => visited.contains(type_id),
        }
    }

    fn insert(&mut self, type_id: LuaTypeDeclId) -> bool {
        if self.contains(&type_id) {
            return false;
        }
        match std::mem::take(self) {
            Self::Empty => *self = Self::One(type_id),
            Self::One(first) => *self = Self::Many(FxHashSet::from_iter([first, type_id])),
            Self::Many(mut visited) => {
                visited.insert(type_id);
                *self = Self::Many(visited);
            }
        }
        true
    }

    fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Many(visited) => visited.len(),
        }
    }
}

impl InferGuard {
    pub fn new() -> Rc<Self> {
        Rc::new(Self {
            current: RefCell::default(),
            parent: None,
        })
    }

    /// Create a child guard that inherits from parent
    ///
    /// Zero-cost operation: no HashSet allocation until first write
    pub fn fork(self: &Rc<Self>) -> Rc<Self> {
        Rc::new(Self {
            current: RefCell::default(),
            parent: Some(Rc::clone(self)),
        })
    }

    /// Check if a type has been visited in current branch or any parent
    pub fn check(&self, type_id: &LuaTypeDeclId) -> Result<(), InferFailReason> {
        if self.contains_in_parents(type_id) {
            return Err(InferFailReason::RecursiveInfer);
        }

        if self.current.borrow_mut().insert(type_id.clone()) {
            Ok(())
        } else {
            Err(InferFailReason::RecursiveInfer)
        }
    }

    /// Check if a type has been visited in parent chain
    fn contains_in_parents(&self, type_id: &LuaTypeDeclId) -> bool {
        let mut current_parent = self.parent.as_ref();
        while let Some(parent) = current_parent {
            if parent.current.borrow().contains(type_id) {
                return true;
            }
            current_parent = parent.parent.as_ref();
        }
        false
    }

    /// Check if a type has been visited (without modifying the guard)
    pub fn contains(&self, type_id: &LuaTypeDeclId) -> bool {
        self.current.borrow().contains(type_id) || self.contains_in_parents(type_id)
    }

    /// Get the depth of current level
    pub fn current_depth(&self) -> usize {
        self.current.borrow().len()
    }

    /// Get the total depth of the entire guard chain
    pub fn total_depth(&self) -> usize {
        let mut depth = self.current_depth();
        let mut current_parent = self.parent.as_ref();
        while let Some(parent) = current_parent {
            depth += parent.current_depth();
            current_parent = parent.parent.as_ref();
        }
        depth
    }

    /// Get the level of the guard chain (how many parents)
    pub fn level(&self) -> usize {
        let mut level = 0;
        let mut current_parent = self.parent.as_ref();
        while let Some(parent) = current_parent {
            level += 1;
            current_parent = parent.parent.as_ref();
        }
        level
    }

    /// Check if current level has allocated memory
    #[cfg(test)]
    pub fn has_allocated(&self) -> bool {
        matches!(*self.current.borrow(), VisitedTypes::Many(_))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lazy_allocation() {
        let root = InferGuard::new();
        assert!(!root.has_allocated(), "New guard should not allocate");

        // Fork should NOT allocate
        let child = root.fork();
        assert!(!child.has_allocated(), "Fork should not allocate memory");

        let type_b = LuaTypeDeclId::global("TestTypeB");
        child.check(&type_b).unwrap();
        assert!(!child.has_allocated(), "One type should be held inline");
        let type_c = LuaTypeDeclId::global("TestTypeC");
        child.check(&type_c).unwrap();
        assert!(
            child.has_allocated(),
            "A second type should trigger lazy allocation"
        );
        assert!(child.contains(&type_b) && child.contains(&type_c));
        assert!(!root.has_allocated(), "Root should not be affected");
    }

    #[test]
    fn test_fork_without_write() {
        let root = InferGuard::new();
        let type_a = LuaTypeDeclId::global("TestTypeA");
        root.check(&type_a).unwrap();

        // Create multiple forks
        let child1 = root.fork();
        let child2 = root.fork();
        let grandchild = child1.fork();

        // None of them should allocate if they don't write
        assert!(!child1.has_allocated());
        assert!(!child2.has_allocated());
        assert!(!grandchild.has_allocated());

        // They should still see parent's types
        assert!(child1.contains(&type_a));
        assert!(child2.contains(&type_a));
        assert!(grandchild.contains(&type_a));
    }

    #[test]
    fn test_recursive_detection() {
        let root = InferGuard::new();
        let type_a = LuaTypeDeclId::global("TestTypeA");

        // First check should succeed
        assert!(root.check(&type_a).is_ok());

        // Second check should fail (recursive)
        assert!(root.check(&type_a).is_err());
    }

    #[test]
    fn test_parent_chain_detection() {
        let root = InferGuard::new();
        let type_a = LuaTypeDeclId::global("TestTypeA");
        let type_b = LuaTypeDeclId::global("TestTypeB");

        root.check(&type_a).unwrap();

        let child = root.fork();

        // Child should detect type_a from parent
        assert!(child.check(&type_a).is_err());

        // But can add type_b
        assert!(child.check(&type_b).is_ok());

        let grandchild = child.fork();

        // Grandchild should detect both
        assert!(grandchild.check(&type_a).is_err());
        assert!(grandchild.check(&type_b).is_err());
    }

    #[test]
    fn test_memory_efficiency() {
        let root = InferGuard::new();
        let type_a = LuaTypeDeclId::global("TestTypeA");
        root.check(&type_a).unwrap();
        root.check(&LuaTypeDeclId::global("TestTypeB")).unwrap();

        // Create a deep fork chain
        let mut guards = vec![root];
        for _ in 0..10 {
            let child = guards.last().unwrap().fork();
            guards.push(child);
        }

        // Only root and last guard (if it wrote) should have allocation
        // All intermediate forks should have NO allocation
        for (i, guard) in guards.iter().enumerate() {
            if i == 0 {
                assert!(guard.has_allocated(), "Root should be allocated");
            } else if i < guards.len() - 1 {
                // Intermediate nodes that didn't write
                assert!(
                    !guard.has_allocated(),
                    "Intermediate fork {} should not allocate",
                    i
                );
            }
        }
    }
}
