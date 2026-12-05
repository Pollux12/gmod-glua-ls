mod lua_indent;

pub use lua_indent::LuaIndent;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct LuaCodeStyle {
    pub indent: LuaIndent,
    /// The maximum width of a line before wrapping
    pub max_line_width: usize,
}
