use crate::{LuaAstNode, LuaSyntaxNode};
use smol_str::SmolStr;

use super::{LuaExpr, LuaIndexKey};

/// A path written from its last segment to its first.
struct PathTail {
    inline: [u8; 64],
    /// Holds the path in place of `inline` once it outgrew that.
    spilled: Vec<u8>,
    start: usize,
}

impl PathTail {
    fn new() -> Self {
        Self {
            inline: [0; 64],
            spilled: Vec::new(),
            start: 64,
        }
    }

    fn bytes(&mut self) -> &mut [u8] {
        match self.spilled.as_mut_slice() {
            [] => &mut self.inline,
            spilled => spilled,
        }
    }

    fn is_empty(&mut self) -> bool {
        self.start == self.bytes().len()
    }

    fn prepend(&mut self, text: &str) {
        if text.len() > self.start {
            let start = self.start;
            let held = self.bytes()[start..].to_vec();
            let mut grown = vec![0; 2 * (held.len() + text.len())];
            self.start = grown.len() - held.len();
            grown[self.start..].copy_from_slice(&held);
            self.spilled = grown;
        }
        let end = self.start;
        self.start -= text.len();
        let start = self.start;
        self.bytes()[start..end].copy_from_slice(text.as_bytes());
    }

    /// Writes `segment` before what the path holds.
    fn prepend_segment(&mut self, segment: &str) {
        if !self.is_empty() {
            self.prepend(".");
        }
        self.prepend(segment);
    }

    fn finish(mut self) -> SmolStr {
        let start = self.start;
        let path = std::str::from_utf8(&self.bytes()[start..]);
        SmolStr::new(path.expect("a path is made of whole strings"))
    }
}

/// The access-path segment of the string key `key`: bare where it reads as a
/// name would, else `["key"]` with `"` and `\` escaped. No bare segment holds
/// a `.` or a `[` or starts as a number does, so `t["a.b"]` and `t.a.b`, or
/// `t["1"]` and `t[1]`, never share a path.
pub fn path_segment(key: &str) -> SmolStr {
    let bare = key
        .chars()
        .next()
        .is_some_and(|first| !first.is_ascii_digit() && first != '-')
        && !key.contains(['.', '[']);
    if bare {
        return SmolStr::new(key);
    }
    let mut segment = String::with_capacity(key.len() + 4);
    segment.push_str("[\"");
    for ch in key.chars() {
        if matches!(ch, '"' | '\\') {
            segment.push('\\');
        }
        segment.push(ch);
    }
    segment.push_str("\"]");
    SmolStr::new(segment)
}

/// The string key a segment [`path_segment`] bracketed names.
pub fn path_segment_string_key(segment: &str) -> Option<String> {
    let escaped = segment.strip_prefix("[\"")?.strip_suffix("\"]")?;
    let mut key = String::with_capacity(escaped.len());
    let mut chars = escaped.chars();
    while let Some(ch) = chars.next() {
        key.push(if ch == '\\' { chars.next()? } else { ch });
    }
    Some(key)
}

/// Where the `.`s separating `path`'s segments are: none inside a bracketed
/// segment, string key or computed key.
fn path_separators(path: &str) -> impl Iterator<Item = usize> + '_ {
    let mut depth = 0usize;
    let mut quote = None;
    let mut escaped = false;
    path.char_indices().filter_map(move |(index, ch)| {
        if let Some(open) = quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == open {
                quote = None;
            }
            return None;
        }
        match ch {
            '"' | '\'' if depth > 0 => quote = Some(ch),
            '[' => depth += 1,
            ']' => depth = depth.saturating_sub(1),
            '.' if depth == 0 => return Some(index),
            _ => {}
        }
        None
    })
}

/// `path`'s segments in order.
pub fn path_segments(path: &str) -> impl Iterator<Item = &str> + '_ {
    let mut start = 0;
    path_separators(path)
        .chain(std::iter::once(path.len()))
        .map(move |end| {
            let segment = &path[start..end];
            start = end + 1;
            segment
        })
}

/// `path` split before its last segment, if it has more than one.
pub fn split_last_path_segment(path: &str) -> Option<(&str, &str)> {
    let at = path_separators(path).last()?;
    Some((&path[..at], &path[at + 1..]))
}

/// How a computed index key is written into an access path.
#[derive(Clone, Copy)]
enum ComputedKey {
    /// Spelled out, so `t[a]` and `t[b]` are distinct paths.
    Spelled,
    /// Collapsed to `[]`, so every spelling of one runtime slot agrees.
    Collapsed,
}

/// Walk an expression's prefix chain into a dotted path, innermost name first.
fn access_path(node: &LuaSyntaxNode, computed: ComputedKey) -> Option<SmolStr> {
    let mut path = PathTail::new();
    let mut current_node = node.clone();
    loop {
        match LuaExpr::cast(current_node)? {
            LuaExpr::NameExpr(name_expr) => {
                let token = name_expr.get_name_token()?;
                path.prepend_segment(token.get_name_text());
                return Some(path.finish());
            }
            LuaExpr::CallExpr(call_expr) => {
                current_node = call_expr.get_prefix_expr()?.syntax().clone();
            }
            LuaExpr::IndexExpr(index_expr) => {
                match (index_expr.get_index_key()?, computed) {
                    (LuaIndexKey::String(key), _) => {
                        path.prepend_segment(&path_segment(&key.get_value()));
                    }
                    (LuaIndexKey::Name(name), _) => path.prepend_segment(name.get_name_text()),
                    (LuaIndexKey::Integer(key), _) => {
                        path.prepend_segment(&key.get_number_value().to_string());
                    }
                    (LuaIndexKey::Expr(expr), ComputedKey::Spelled) => {
                        path.prepend_segment("]");
                        path.prepend(expr.syntax().text());
                        path.prepend("[");
                    }
                    (LuaIndexKey::Idx(key), ComputedKey::Spelled) => {
                        path.prepend_segment(&format!("[{key}]"));
                    }
                    (LuaIndexKey::Expr(_) | LuaIndexKey::Idx(_), ComputedKey::Collapsed) => {
                        path.prepend_segment("[]");
                    }
                }
                current_node = index_expr.get_prefix_expr()?.syntax().clone();
            }
            _ => return None,
        }
    }
}

pub trait PathTrait: LuaAstNode {
    /// The dotted access path of this expression, e.g. `foo.bar.baz`.
    ///
    /// Returns `SmolStr` because paths are short and this is one of the hottest
    /// allocation sites in analysis: one of 23 bytes or fewer lives inline.
    fn get_access_path(&self) -> Option<SmolStr> {
        access_path(self.syntax(), ComputedKey::Spelled)
    }

    /// The access path used for *member-owner identity*, where a computed key
    /// collapses to `[]`.
    ///
    /// [`get_access_path`](Self::get_access_path) spells a computed key out, so
    /// `t[a]` and `t[b]` are distinct there, which is what flow narrowing needs
    /// since those are different values. An owner is the other question: both
    /// index the same table, so a field written through one has to be visible to
    /// the other.
    fn get_owner_access_path(&self) -> Option<SmolStr> {
        access_path(self.syntax(), ComputedKey::Collapsed)
    }

    fn get_member_path(&self) -> Option<String> {
        let mut paths = Vec::new();
        let mut current_node = self.syntax().clone();
        loop {
            match LuaExpr::cast(current_node)? {
                LuaExpr::NameExpr(_) => {
                    if paths.is_empty() {
                        return None;
                    } else {
                        paths.reverse();
                        return Some(paths.join("."));
                    }
                }
                LuaExpr::CallExpr(call_expr) => {
                    let prefix_expr = call_expr.get_prefix_expr()?;
                    current_node = prefix_expr.syntax().clone();
                }
                LuaExpr::IndexExpr(index_expr) => {
                    let path_parts = index_expr.get_index_key()?.get_path_part();
                    paths.push(path_parts);

                    current_node = index_expr.get_prefix_expr()?.syntax().clone();
                }
                _ => return None,
            }
        }
    }
}
