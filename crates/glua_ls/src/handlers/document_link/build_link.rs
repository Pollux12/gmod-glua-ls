use std::path::PathBuf;

use glua_code_analysis::{DbIndex, FileId, LuaDependencyKind, LuaDocument, file_path_to_uri};
use glua_parser::{LuaAstToken, LuaStringToken, LuaSyntaxNode};
use lsp_types::DocumentLink;

pub fn build_links(
    db: &DbIndex,
    root: LuaSyntaxNode,
    document: &LuaDocument,
) -> Option<Vec<DocumentLink>> {
    let string_tokens = root
        .descendants_with_tokens()
        .filter_map(|it| it.into_token())
        .filter_map(LuaStringToken::cast);

    let mut result = vec![];
    for token in string_tokens {
        try_build_file_link(db, token, document, &mut result);
    }

    Some(result)
}

fn try_build_file_link(
    db: &DbIndex,
    token: LuaStringToken,
    document: &LuaDocument,
    result: &mut Vec<DocumentLink>,
) -> Option<()> {
    if let Some(load_target) = tracked_load_target(db, document.get_file_id(), &token) {
        // Only ordinary resource strings may fall back to searching other
        // workspace roots. A tracked load already has a resolution decision.
        if let Some(target_file_id) = load_target {
            result.push(DocumentLink {
                target: Some(db.get_vfs().get_uri(&target_file_id)?.clone()),
                range: document.to_lsp_range(token.get_range())?,
                tooltip: None,
                data: None,
            });
        }
        return Some(());
    }

    let file_path = token.get_value();
    if file_path.find(['\\', '/']).is_some() && has_linkable_path_component(&file_path) {
        let suffix_path = PathBuf::from(file_path);
        if suffix_path.exists() {
            if let Some(uri) = file_path_to_uri(&suffix_path) {
                let document_link = DocumentLink {
                    target: Some(uri),
                    range: document.to_lsp_range(token.get_range())?,
                    tooltip: None,
                    data: None,
                };

                result.push(document_link);
            }
            return Some(());
        }

        let resource_paths = db.get_effective_resource_paths();
        for resource_path in resource_paths {
            let full_path = resource_path.join(&suffix_path);
            if full_path.exists() {
                if let Some(uri) = file_path_to_uri(&full_path) {
                    let document_link = DocumentLink {
                        target: Some(uri),
                        range: document.to_lsp_range(token.get_range())?,
                        tooltip: None,
                        data: None,
                    };

                    result.push(document_link);
                }
                return Some(());
            }
        }
    }

    Some(())
}

fn has_linkable_path_component(path: &str) -> bool {
    path.split(['\\', '/'])
        .any(|component| !component.is_empty() && component != "." && component != "..")
}

/// The file a load path opens: the dependency site's resolved target, or the
/// module a `require` path names. Sites sharing the range must agree on one
/// file; disagreement means the path is ambiguous, so nothing is linked.
pub fn linked_file(db: &DbIndex, file_id: FileId, token: &LuaStringToken) -> Option<FileId> {
    tracked_load_target(db, file_id, token).flatten()
}

// None means this string is not a tracked load argument. Some(None) means
// it is tracked but unresolved or ambiguous.
fn tracked_load_target(
    db: &DbIndex,
    file_id: FileId,
    token: &LuaStringToken,
) -> Option<Option<FileId>> {
    let range = token.get_range();
    let sites = db
        .get_file_dependencies_index()
        .get_dependency_sites(&file_id)?
        .iter()
        .filter(|site| site.range == range);
    let mut agreed: Option<Option<FileId>> = None;
    for site in sites {
        let target = site.target_file_id.or_else(|| {
            (site.kind == LuaDependencyKind::Require)
                .then(|| db.get_module_index().find_module(&token.get_value()))
                .flatten()
                .map(|module| module.file_id)
        });
        match agreed {
            None => agreed = Some(target),
            Some(prev) if prev == target => {}
            Some(_) => return Some(None),
        }
    }
    agreed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::handlers::test_lib::{ProviderVirtualWorkspace, check};
    use glua_parser::LuaAstNode;
    use googletest::prelude::*;

    #[gtest]
    fn separator_only_paths_are_not_linkable() {
        for path in [r"\", r"\\", "/"] {
            expect_that!(has_linkable_path_component(path), eq(false));
        }
    }

    #[gtest]
    fn paths_with_real_components_are_linkable() {
        for path in ["materials/icon.png", r"materials\icon.png", "/lua/autorun"] {
            expect_that!(has_linkable_path_component(path), eq(true));
        }
    }

    #[gtest]
    fn escaped_backslash_string_does_not_create_document_link() -> Result<()> {
        let mut ws = ProviderVirtualWorkspace::new();
        let file_id = ws.def(r#"local value = "\\\\""#);
        let semantic_model = check!(ws.analysis.compilation.get_semantic_model(file_id));
        let links = check!(build_links(
            semantic_model.get_db(),
            semantic_model.get_root().syntax().clone(),
            &semantic_model.get_document(),
        ));

        expect_that!(links, is_empty());
        Ok(())
    }
}
