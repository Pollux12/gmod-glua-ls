use rustc_hash::FxHashMap;
use std::collections::HashMap;

use crate::{LuaNonStdSymbolSet, kind::LuaLanguageLevel, lexer::LexerConfig};

pub struct ParserConfig {
    pub level: LuaLanguageLevel,
    lexer_config: LexerConfig,
    special_like: FxHashMap<String, SpecialFunction>,
    pub enable_emmylua_doc: bool,
}

impl ParserConfig {
    pub fn new(
        level: LuaLanguageLevel,
        special_like: HashMap<String, SpecialFunction>,
        non_std_symbols: LuaNonStdSymbolSet,
        enable_emmylua_doc: bool,
    ) -> Self {
        Self {
            level,
            lexer_config: LexerConfig {
                language_level: level,
                non_std_symbols,
            },
            special_like: special_like.into_iter().collect(),
            enable_emmylua_doc,
        }
    }

    pub fn lexer_config(&self) -> LexerConfig {
        self.lexer_config
    }

    pub fn support_local_attrib(&self) -> bool {
        // Disabled: GMod uses Lua 5.1/LuaJIT which has no <const>/<close> attributes
        false
    }

    pub fn support_emmylua_doc(&self) -> bool {
        self.enable_emmylua_doc
    }

    pub fn support_named_var_args(&self) -> bool {
        // Disabled: GMod uses Lua 5.1/LuaJIT which has no named varargs
        false
    }

    pub fn get_special_function(&self, name: &str) -> SpecialFunction {
        match name {
            "require" => SpecialFunction::Require,
            "error" => SpecialFunction::Error,
            "assert" => SpecialFunction::Assert,
            "type" => SpecialFunction::Type,
            "setmetatable" => SpecialFunction::Setmetaatable,
            _ => *self
                .special_like
                .get(name)
                .unwrap_or(&SpecialFunction::None),
        }
    }

    pub fn with_level(level: LuaLanguageLevel) -> Self {
        Self {
            level,
            lexer_config: LexerConfig {
                language_level: level,
                non_std_symbols: LuaNonStdSymbolSet::new(),
            },
            special_like: FxHashMap::default(),
            enable_emmylua_doc: true,
        }
    }
}

impl Default for ParserConfig {
    fn default() -> Self {
        Self {
            level: LuaLanguageLevel::LuaJIT,
            lexer_config: LexerConfig {
                language_level: LuaLanguageLevel::LuaJIT,
                non_std_symbols: LuaNonStdSymbolSet::new(),
            },
            special_like: FxHashMap::default(),
            enable_emmylua_doc: true,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpecialFunction {
    None,
    Require,
    Error,
    Assert,
    Type,
    Setmetaatable,
}
