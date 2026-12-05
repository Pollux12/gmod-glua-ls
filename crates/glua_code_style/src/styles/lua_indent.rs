use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum LuaIndent {
    Tab,
    Space(usize),
}

impl Default for LuaIndent {
    fn default() -> Self {
        LuaIndent::Space(4)
    }
}
