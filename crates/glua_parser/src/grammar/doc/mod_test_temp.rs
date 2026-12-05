
#[cfg(test)]
mod test {
    use crate::{LuaDocParser, LuaDocLexer};

    #[test]
    fn test_parse_instance_flag_strict() {
        // TODO: decide whether `( instance )` (spaces inside the parens) should
        // parse as an instance flag or fail, and assert it here.
        // `is_type_modifier_flag` in tag.rs currently trims and accepts it.
    }
}
