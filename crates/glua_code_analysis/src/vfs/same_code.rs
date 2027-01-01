//! Whether an edit moved a file's code without changing it.

use std::ops::Range;

use glua_parser::{LexerConfig, LuaLexer, LuaTokenKind, Reader};

use crate::PositionMap;

/// Where each piece of `old`'s code and annotations stands in `new`, if `new`
/// holds the same ones: the two differ at most in whitespace that attaches no
/// annotation and in comments that cannot hold one. Each stretch between two
/// pieces that differs is one hunk of the map.
pub(super) fn same_code_map(old: &str, new: &str, config: LexerConfig) -> Option<PositionMap> {
    if old == new {
        return Some(PositionMap::identity());
    }
    let (old_pieces, new_pieces) = (pieces(old, config), pieces(new, config));
    if old_pieces.len() != new_pieces.len() {
        return None;
    }
    let mut gaps = Vec::new();
    let (mut old_end, mut new_end) = (0, 0);
    let mut add_gap = |old_gap: Range<usize>, new_gap: Range<usize>| {
        if old[old_gap.clone()] != new[new_gap.clone()] {
            gaps.push((old_gap, new_gap));
        }
    };
    for (old_piece, new_piece) in old_pieces.iter().zip(&new_pieces) {
        if old_piece.trails != new_piece.trails
            || old[old_piece.range.clone()] != new[new_piece.range.clone()]
        {
            return None;
        }
        add_gap(
            old_end..old_piece.range.start,
            new_end..new_piece.range.start,
        );
        (old_end, new_end) = (old_piece.range.end, new_piece.range.end);
    }
    add_gap(old_end..old.len(), new_end..new.len());
    Some(PositionMap::from_gaps(gaps))
}

/// A stretch of text that means something.
struct Piece {
    range: Range<usize>,
    /// Whether it is an annotation on the line of the code before it.
    trails: bool,
}

/// `text`'s tokens but for trivia, and each stretch of trivia between two of
/// them from its first comment that can hold an annotation on.
fn pieces(text: &str, config: LexerConfig) -> Vec<Piece> {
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
                        range: from..start,
                        trails,
                    });
                }
                pieces.push(Piece {
                    range: start..end,
                    trails: false,
                });
                on_code_line = true;
            }
        }
    }
    if let Some((from, trails)) = annotations {
        pieces.push(Piece {
            range: from..annotations_end,
            trails,
        });
    }
    pieces
}

#[cfg(test)]
mod tests {
    use glua_parser::{LuaAstNode, LuaKind, LuaParser, LuaSyntaxKind, ParserConfig};
    use rowan::{TextRange, TextSize};

    use super::same_code_map;
    use crate::{Emmyrc, PositionMap};

    fn code_map(old: &str, new: &str) -> Option<PositionMap> {
        let config = Emmyrc::default().get_parse_config().lexer_config();
        same_code_map(old, new, config)
    }

    fn same(old: &str, new: &str) -> bool {
        code_map(old, new).is_some()
    }

    fn range(start: usize, len: usize) -> TextRange {
        TextRange::at(TextSize::new(start as u32), TextSize::new(len as u32))
    }

    /// Asserts that each `(old start, new start, length)` maps to its image,
    /// and that image back to it.
    fn assert_maps(map: &PositionMap, stretches: &[(usize, usize, usize)]) {
        let back = map.inverse();
        for &(old, new, len) in stretches {
            let (old, new) = (range(old, len), range(new, len));
            assert_eq!(map.map_range(old), Some(new), "{old:?}");
            assert_eq!(back.map_range(new), Some(old), "{new:?}");
            assert_eq!(map.map(old.start()), Some(new.start()), "{old:?}");
        }
    }

    /// Each node below the top-level block of `text` but for comments, with its
    /// kind and range.
    fn nodes(text: &str) -> Vec<(LuaKind, TextRange)> {
        LuaParser::parse(text, ParserConfig::default())
            .get_chunk_node()
            .syntax()
            .descendants()
            .skip(2)
            .filter(|node| {
                !node
                    .ancestors()
                    .any(|node| node.kind() == LuaSyntaxKind::Comment.into())
            })
            .map(|node| (node.kind(), node.text_range()))
            .collect()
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

    #[test]
    fn unchanged_text_moves_nothing() {
        assert!(code_map("local a = 1", "local a = 1").is_some_and(|map| map.is_identity()));
    }

    #[test]
    fn tokens_and_the_statement_they_make_map_both_ways() {
        let (old, new) = ("local  a  = f()", "local a = f()");
        let map = code_map(old, new).unwrap();
        assert_maps(&map, &[(0, 0, 5), (7, 6, 1), (10, 8, 1), (12, 10, 3)]);
        let (old, new) = (range(0, old.len()), range(0, new.len()));
        assert_eq!(map.map_range(old), Some(new));
        assert_eq!(map.inverse().map_range(new), Some(old));
    }

    #[test]
    fn comments_around_statements_move_only_what_follows_them() {
        let old = "local a = 1\nlocal b = 2";
        let new = "-- top\nlocal a = 1\n-- between\nlocal b = 2\n-- end";
        assert_maps(&code_map(old, new).unwrap(), &[(0, 7, 11), (12, 30, 11)]);
        assert_maps(&code_map(new, old).unwrap(), &[(7, 0, 11), (30, 12, 11)]);
    }

    #[test]
    fn an_annotation_moves_with_the_code_it_is_on() {
        let old = "---@type A\nlocal a ---@type B";
        let new = "-- plain\n\n---@type A\nlocal  a  ---@type B\n";
        let map = code_map(old, new).unwrap();
        assert_maps(&map, &[(0, 10, 16), (17, 28, 1), (19, 31, 10)]);
    }

    #[test]
    fn edits_in_a_row_compose_token_by_token() {
        let (first, second, third) = ("f( a ,  b )", "f(a, b)", "f(a,b)");
        let map = code_map(first, second)
            .unwrap()
            .then(&code_map(second, third).unwrap());
        assert_maps(
            &map,
            &[(0, 0, 1), (3, 2, 1), (5, 3, 1), (8, 4, 1), (10, 5, 1)],
        );
    }

    #[test]
    fn every_node_of_the_code_maps_onto_the_same_node_both_ways() {
        let texts = [
            ("f( a ,  b )", "f(a, b)"),
            (
                "local t = { a = 1,b=2 }",
                "local t = {\n  a = 1,\n  b = 2\n}\n",
            ),
            (
                "function f(a)\n  g()\n  return a\nend\n",
                "function f( a )\n\n  -- one\n  g()\n  -- two\n  return  a -- three\nend",
            ),
            (
                "-- top\nif a then\n  -- x\n  -- y\n  b()\nelse\n  c()\nend\n-- end",
                "if  a then\n  -- z\n  -- y\n  b()\n  -- w\nelse c() end",
            ),
            (
                "hook.Add('a','b',function(p) p:F() end)",
                "hook.Add( 'a', 'b', function( p )\n\tp:F()\nend )\n",
            ),
        ];
        for (old, new) in texts {
            for (old, new) in [(old, new), (new, old)] {
                let map = code_map(old, new).unwrap();
                let (old_nodes, new_nodes) = (nodes(old), nodes(new));
                assert_eq!(old_nodes.len(), new_nodes.len());
                for ((kind, at), (new_kind, image)) in old_nodes.into_iter().zip(new_nodes) {
                    assert_eq!(kind, new_kind);
                    assert_eq!(map.map_range(at), Some(image), "{kind:?} of {old:?}");
                }
            }
        }
    }
}
