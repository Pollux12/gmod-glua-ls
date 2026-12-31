use glua_code_analysis::{EmmyLuaAnalysis, SemanticModel, file_path_to_uri};
use glua_parser::{LuaAstToken, LuaStringToken, LuaSyntaxToken};
use lsp_types::{Hover, HoverContents, MarkupContent, MarkupKind};

use crate::handlers::gmod_registry::{RegistryDefinition, registry_definitions, registry_name_at};

use super::net_hover::render_location_links;

pub fn hover_gmod_registry_string(
    analysis: &EmmyLuaAnalysis,
    semantic_model: &SemanticModel,
    token: &LuaSyntaxToken,
) -> Option<Hover> {
    if !semantic_model.get_emmyrc().gmod.enabled {
        return None;
    }
    let string_token = LuaStringToken::cast(token.clone())?;
    let named = registry_name_at(semantic_model, &string_token)?;
    let definitions = registry_definitions(semantic_model.get_db(), named.registry, &named.name);

    let mut markdown = format!("**{}** `{}`", named.registry.label, named.name);
    for definition in &definitions {
        markdown.push_str("\n\n");
        match definition {
            RegistryDefinition::Call(site) => {
                markdown.push_str(&render_location_links(
                    analysis,
                    &[(site.file_id, site.name_range)],
                ));
                for (heading, text) in crate::handlers::gmod_registry::definition_details(
                    analysis,
                    named.registry,
                    site,
                ) {
                    markdown.push_str(&format!("\n- {heading}:{}", detail_markdown(&text)));
                }
            }
            RegistryDefinition::File(phrase) => {
                let label = phrase
                    .path
                    .file_name()
                    .map(|name| name.to_string_lossy().to_string())
                    .unwrap_or_default();
                let line = phrase.line + 1;
                let link = file_path_to_uri(&phrase.path).map_or_else(
                    || format!("`{label}:{line}`"),
                    |uri| format!("[`{label}:{line}`]({}#L{line})", uri.as_str()),
                );
                markdown.push_str(&format!(
                    "`{}`{}: {link}",
                    phrase.language,
                    detail_markdown(&phrase.text)
                ));
            }
        }
    }
    Some(Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::Markdown,
            value: markdown,
        }),
        range: semantic_model
            .get_document()
            .to_lsp_range(token.text_range()),
    })
}

/// A detail on one line as inline code after a space, or several as a Lua
/// block on lines of their own, dedented to the block's last line.
fn detail_markdown(text: &str) -> String {
    let text = text.trim();
    let Some(last_line) = text.lines().last().filter(|_| text.contains('\n')) else {
        return format!(" `{}`", text.replace('`', "'"));
    };
    let indent = &last_line[..last_line.len() - last_line.trim_start().len()];
    let lines = text
        .lines()
        .map(|line| line.strip_prefix(indent).unwrap_or(line))
        .collect::<Vec<_>>();
    format!("\n```lua\n{}\n```", lines.join("\n"))
}
