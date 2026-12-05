use glua_code_analysis::LuaDocument;
use lsp_types::{Position, Range, TextEdit};

#[derive(Debug, Clone)]
enum LineDiff {
    Unchanged(usize),
    Deleted(usize),
    Added(usize),
}

/// Ultra-fast diff algorithm - optimized for formatting scenarios
/// For most formatting cases, changes are minimal, so a fast heuristic algorithm is used
fn compute_line_diff_ultra_fast(source_lines: &[&str], formatted_lines: &[&str]) -> Vec<LineDiff> {
    let n = source_lines.len();
    let m = formatted_lines.len();

    if n == m && source_lines == formatted_lines {
        return (0..n).map(LineDiff::Unchanged).collect();
    }

    if n == 0 {
        return (0..m).map(LineDiff::Added).collect();
    }
    if m == 0 {
        return (0..n).map(LineDiff::Deleted).collect();
    }

    if n <= 100 && m <= 100 {
        return simple_line_diff_optimized(source_lines, formatted_lines);
    }

    heuristic_line_diff(source_lines, formatted_lines)
}

fn simple_line_diff_optimized(source_lines: &[&str], formatted_lines: &[&str]) -> Vec<LineDiff> {
    let mut diffs = Vec::new();
    let mut i = 0;
    let mut j = 0;

    while i < source_lines.len() && j < formatted_lines.len() {
        if source_lines[i] == formatted_lines[j] {
            diffs.push(LineDiff::Unchanged(i));
            i += 1;
            j += 1;
        } else {
            let window_size = 5.min(source_lines.len() - i).min(formatted_lines.len() - j);
            let mut found_match = false;

            for di in 1..=window_size {
                if i + di < source_lines.len() && source_lines[i + di] == formatted_lines[j] {
                    for k in 0..di {
                        diffs.push(LineDiff::Deleted(i + k));
                    }
                    i += di;
                    found_match = true;
                    break;
                }
            }

            if !found_match {
                for dj in 1..=window_size {
                    if j + dj < formatted_lines.len() && source_lines[i] == formatted_lines[j + dj]
                    {
                        for k in 0..dj {
                            diffs.push(LineDiff::Added(j + k));
                        }
                        j += dj;
                        found_match = true;
                        break;
                    }
                }
            }

            if !found_match {
                diffs.push(LineDiff::Deleted(i));
                diffs.push(LineDiff::Added(j));
                i += 1;
                j += 1;
            }
        }
    }

    while i < source_lines.len() {
        diffs.push(LineDiff::Deleted(i));
        i += 1;
    }
    while j < formatted_lines.len() {
        diffs.push(LineDiff::Added(j));
        j += 1;
    }

    diffs
}

fn heuristic_line_diff(source_lines: &[&str], formatted_lines: &[&str]) -> Vec<LineDiff> {
    let chunk_size = 200;
    let mut all_diffs = Vec::new();
    let mut source_offset = 0;
    let mut formatted_offset = 0;

    while source_offset < source_lines.len() || formatted_offset < formatted_lines.len() {
        let source_end = (source_offset + chunk_size).min(source_lines.len());
        let formatted_end = (formatted_offset + chunk_size).min(formatted_lines.len());

        let source_chunk = &source_lines[source_offset..source_end];
        let formatted_chunk = &formatted_lines[formatted_offset..formatted_end];

        let chunk_diffs = simple_line_diff_optimized(source_chunk, formatted_chunk);

        for diff in chunk_diffs {
            match diff {
                LineDiff::Unchanged(idx) => {
                    all_diffs.push(LineDiff::Unchanged(idx + source_offset))
                }
                LineDiff::Deleted(idx) => all_diffs.push(LineDiff::Deleted(idx + source_offset)),
                LineDiff::Added(idx) => all_diffs.push(LineDiff::Added(idx + formatted_offset)),
            }
        }

        source_offset = source_end;
        formatted_offset = formatted_end;
    }

    all_diffs
}

fn count_changes(diffs: &[LineDiff]) -> usize {
    diffs
        .iter()
        .filter(|diff| !matches!(diff, LineDiff::Unchanged(_)))
        .count()
}

fn generate_text_edits(
    diffs: &[LineDiff],
    _source_lines: &[&str],
    formatted_lines: &[&str],
    document: &LuaDocument,
) -> Vec<TextEdit> {
    let mut edits = Vec::with_capacity(diffs.len().min(100)); // Limit max pre-allocation to avoid memory waste

    // Batch consecutive edit operations to reduce the number of TextEdits
    let mut i = 0;
    while i < diffs.len() {
        match &diffs[i] {
            LineDiff::Unchanged(_) => {
                i += 1;
            }
            LineDiff::Deleted(_) => {
                let start_idx = i;
                while i < diffs.len() {
                    if let LineDiff::Deleted(_) = diffs[i] {
                        i += 1;
                    } else {
                        break;
                    }
                }

                if let LineDiff::Deleted(first_line) = diffs[start_idx]
                    && let LineDiff::Deleted(last_line) = diffs[i - 1]
                    && let Some(start_range) = document.get_line_range(first_line)
                    && let Some(end_range) = document.get_line_range(last_line)
                {
                    let combined_range =
                        rowan::TextRange::new(start_range.start(), end_range.end());
                    if let Some(lsp_range) = document.to_lsp_range(combined_range) {
                        edits.push(TextEdit {
                            range: lsp_range,
                            new_text: String::new(),
                        });
                    }
                }
            }
            LineDiff::Added(_) => {
                let mut new_text = String::new();
                let insert_line = match diffs.get(i.saturating_sub(1)) {
                    Some(LineDiff::Unchanged(line)) => line + 1,
                    Some(LineDiff::Deleted(line)) => *line,
                    _ => 0,
                };

                while i < diffs.len() {
                    if let LineDiff::Added(formatted_idx) = diffs[i] {
                        new_text.push_str(formatted_lines[formatted_idx]);
                        new_text.push('\n');
                        i += 1;
                    } else {
                        break;
                    }
                }

                let insert_position = Position {
                    line: insert_line as u32,
                    character: 0,
                };
                edits.push(TextEdit {
                    range: Range {
                        start: insert_position,
                        end: insert_position,
                    },
                    new_text,
                });
            }
        }
    }

    edits
}

pub fn format_diff(
    source_text: &str,
    formatted_text: &str,
    document: &LuaDocument,
    replace_all_limit: usize,
) -> Vec<TextEdit> {
    if source_text == formatted_text {
        return Vec::new();
    }

    let source_lines: Vec<&str> = source_text.lines().collect();
    let formatted_lines: Vec<&str> = formatted_text.lines().collect();

    let line_diff =
        (source_lines.len() as i32 - formatted_lines.len() as i32).unsigned_abs() as usize;
    if line_diff >= replace_all_limit {
        let document_range = document.get_document_lsp_range();
        return vec![TextEdit {
            range: document_range,
            new_text: formatted_text.to_string(),
        }];
    }

    let diffs = compute_line_diff_ultra_fast(&source_lines, &formatted_lines);

    let change_count = count_changes(&diffs);

    if change_count >= replace_all_limit {
        let document_range = document.get_document_lsp_range();
        return vec![TextEdit {
            range: document_range,
            new_text: formatted_text.to_string(),
        }];
    }

    generate_text_edits(&diffs, &source_lines, &formatted_lines, document)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_correctness() {
        let source = "line1\nline2\nline3\nline4";
        let formatted = "line1\nline2_modified\nline3\nline5";

        let source_lines: Vec<&str> = source.lines().collect();
        let formatted_lines: Vec<&str> = formatted.lines().collect();
        let diffs = compute_line_diff_ultra_fast(&source_lines, &formatted_lines);

        let change_count = diffs
            .iter()
            .filter(|d| !matches!(d, LineDiff::Unchanged(_)))
            .count();
        assert!(change_count >= 2); // At least 2 changes (line2_modified, line5 replaces line4)
    }
}
