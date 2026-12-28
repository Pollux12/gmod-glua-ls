#[derive(Debug, Copy, Clone)]
pub struct SemanticDeclGuard {
    level: i32,
    limit: i32,
    /// Whether the lookup reached the current class from one of its subclasses.
    inherited: bool,
    /// Whether the lookup is of a table another one copied, and leaves the tables
    /// that one copied itself to its caller.
    copied: bool,
}

impl SemanticDeclGuard {
    pub fn new(limit: i32) -> Self {
        Self {
            level: 0,
            limit,
            inherited: false,
            copied: false,
        }
    }

    pub fn next_level(&self) -> Option<Self> {
        self.descend(self.inherited)
    }

    /// The next level of a lookup that moves from a class to one of its supers.
    pub fn next_super_level(&self) -> Option<Self> {
        self.descend(true)
    }

    /// The next level of a lookup that moves to a table another one copied.
    pub fn next_copied_level(&self) -> Option<Self> {
        self.next_level().map(|next| Self {
            copied: true,
            ..next
        })
    }

    pub fn is_copied(&self) -> bool {
        self.copied
    }

    pub fn is_inherited(&self) -> bool {
        self.inherited
    }

    fn descend(&self, inherited: bool) -> Option<Self> {
        if self.level > self.limit {
            return None;
        }

        Some(Self {
            level: self.level + 1,
            limit: self.limit,
            inherited,
            copied: self.copied,
        })
    }

    pub fn reached_limit(&self) -> bool {
        self.level >= self.limit
    }
}

impl Default for SemanticDeclGuard {
    fn default() -> Self {
        Self::new(50)
    }
}
