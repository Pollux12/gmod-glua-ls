//! Whether an edit moved a file's code without changing it.

use glua_parser::{LexerConfig, LuaLexer, LuaTokenKind, Reader};

/// Whether `new` holds the code and the annotations `old` holds: the two differ
/// at most in whitespace that attaches no annotation and in comments that
/// cannot hold one.
pub(super) fn holds_same_code(old: &str, new: &str, config: LexerConfig) -> bool {
    old == new || pieces(old, config) == pieces(new, config)
}

/// A stretch of text that means something.
#[derive(PartialEq, Eq)]
struct Piece<'a> {
    text: &'a str,
    /// Whether it is an annotation on the line of the code before it.
    trails: bool,
}

/// `text`'s tokens but for trivia, and each stretch of trivia between two of
/// them from its first comment that can hold an annotation on.
fn pieces(text: &str, config: LexerConfig) -> Vec<Piece<'_>> {
    let mut pieces = Vec::new();
    let mut annotations: Option<(usize, bool)> = None;
    let mut annotations_end = 0;
    let mut on_code_line = false;
    for token in LuaLexer::new(Reader::new(text), config, None).tokenize() {
        let start = token.range.start_offset;
        let end = token.range.end_offset();
        let token_text = &text[start..end];
        match token.kind {
            LuaTokenKind::TkWhitespace => {}
            LuaTokenKind::TkEndOfLine => on_code_line = false,
            LuaTokenKind::TkShortComment if !token_text.starts_with("---") => {}
            LuaTokenKind::TkShortComment | LuaTokenKind::TkLongComment => {
                annotations.get_or_insert((start, on_code_line));
                annotations_end = end;
            }
            _ => {
                if let Some((from, trails)) = annotations.take() {
                    pieces.push(Piece {
                        text: &text[from..start],
                        trails,
                    });
                }
                pieces.push(Piece {
                    text: token_text,
                    trails: false,
                });
                on_code_line = true;
            }
        }
    }
    if let Some((from, trails)) = annotations {
        pieces.push(Piece {
            text: &text[from..annotations_end],
            trails,
        });
    }
    pieces
}

#[cfg(test)]
mod tests {
    use super::holds_same_code;
    use crate::Emmyrc;

    fn same(old: &str, new: &str) -> bool {
        let config = Emmyrc::default().get_parse_config().lexer_config();
        holds_same_code(old, new, config)
    }

    #[test]
    fn whitespace_and_plain_comments_leave_the_code_as_it_was() {
        assert!(same("local a = 1", "\n\nlocal a  =\n1 -- one\n"));
        assert!(same(
            "---@type A\nlocal a",
            "-- plain\n\n---@type A\nlocal a\n-- end"
        ));
        assert!(same(
            "local a ---@type A",
            "local  a   ---@type A\n-- end\n"
        ));
    }

    #[test]
    fn code_that_differs_is_not_the_same() {
        assert!(!same("local a = 1", "local a = 2"));
        assert!(!same("local a = b c()", "local a = bc()"));
        assert!(!same("local a = 'b c'", "local a = 'b  c'"));
        assert!(!same("local a = [[\nb]]", "local a = [[\n\nb]]"));
        assert!(!same("a()", "-- a()"));
    }

    #[test]
    fn an_annotation_that_changes_or_attaches_elsewhere_is_not_the_same() {
        assert!(!same("---@type A\nlocal a", "---@type B\nlocal a"));
        assert!(!same("---@type A\nlocal a", "---@type A\n\nlocal a"));
        assert!(!same("a()\n---@type A\nlocal a", "a() ---@type A\nlocal a"));
        assert!(!same("local a", "local a --[[@as A]]"));
        assert!(!same(
            "---@class A\n---@field b C",
            "---@class A\n-- plain\n---@field b C"
        ));
    }
}
