//! Strings naming what a GMod string registry holds: convars, console
//! commands, timers, fonts and localization phrases. One annotated role table
//! (`GMOD_STRING_REGISTRIES`) drives hover, go-to-definition, references and
//! completion for all of them.

use glua_code_analysis::{
    DbIndex, EmmyLuaAnalysis, GMOD_DOMAIN_LOCALIZATION, GMOD_STRING_REGISTRIES,
    GmodRegistryDefinition, GmodStringRegistry, LocalizationFilePhrase, LuaCompilation,
    SemanticModel, file_path_to_uri, gmod_string_registry, visit_call_arg_roles_from_type,
};
use glua_parser::{
    LuaAstNode, LuaAstToken, LuaCallArgList, LuaCallExpr, LuaExpr, LuaLiteralExpr, LuaLiteralToken,
    LuaParenExpr, LuaStringToken,
};
use lsp_types::{Location, Position, Range};

use crate::handlers::gmod_string_context::{
    call_arg_to_param_idx_for_type, find_call_arg_roles, is_hook_name_string_context,
    is_net_message_string_context,
};

/// A name a string registry holds, as a string in the source names it.
pub(crate) struct RegistryName {
    pub registry: &'static GmodStringRegistry,
    pub name: String,
}

/// Where a registry name is registered: a registering call, or a line of a
/// localization file.
pub(crate) enum RegistryDefinition<'a> {
    Call(&'a GmodRegistryDefinition),
    File(&'a LocalizationFilePhrase),
}

/// The registered name `string_token` names: the string an argument with one
/// of a registry's name roles takes, or a `#phrase` string. Names nothing in
/// the workspace registers, such as the engine's own fonts and convars, are
/// not registry names.
pub(crate) fn registry_name_at(
    semantic_model: &SemanticModel,
    string_token: &LuaStringToken,
) -> Option<RegistryName> {
    let db = semantic_model.get_db();
    let value = string_token.get_value();
    let registered = |registry, name: &str| {
        (!name.is_empty() && has_definitions(db, registry, name)).then(|| RegistryName {
            registry,
            name: name.to_string(),
        })
    };
    let in_call = string_call_arg(string_token).and_then(|(call_expr, arg_index)| {
        arg_registries(semantic_model, &call_expr, arg_index, true)
            .into_iter()
            .find_map(|registry| registered(registry, &registry.key(&value)))
    });
    let indexed = || {
        let aggregate = db.get_gmod_infer_index().get_system_aggregate();
        let file = semantic_model.get_file_id();
        let range = string_token.get_range();
        GMOD_STRING_REGISTRIES.iter().find_map(|registry| {
            let name = registry.key(&value);
            let matches = aggregate
                .registry_definitions(registry.domain)
                .and_then(|names| names.get(name.as_ref()))
                .is_some_and(|definitions| {
                    definitions
                        .iter()
                        .any(|site| site.file_id == file && site.name_range == range)
                })
                || aggregate
                    .registry_references(registry, &value)
                    .iter()
                    .any(|site| site.file_id == file && site.value == range);
            if matches {
                registered(registry, &name)
            } else {
                None
            }
        })
    };
    in_call.or_else(indexed).or_else(|| {
        let key = value.strip_prefix('#')?.trim();
        if has_non_phrase_role(semantic_model, string_token) {
            return None;
        }
        registered(gmod_string_registry(GMOD_DOMAIN_LOCALIZATION)?, key)
    })
}

/// The registries whose names the argument at `arg_index` of `call_expr`
/// refers to, or also registers when `with_defines` is set.
pub(crate) fn arg_registries(
    semantic_model: &SemanticModel,
    call_expr: &LuaCallExpr,
    arg_index: usize,
    with_defines: bool,
) -> Vec<&'static GmodStringRegistry> {
    let mut registries = Vec::new();
    let Some(callable) = call_expr
        .get_prefix_expr()
        .and_then(|prefix| semantic_model.infer_expr(prefix).ok())
    else {
        return registries;
    };
    let db = semantic_model.get_db();
    let Some(param) =
        call_arg_to_param_idx_for_type(db, &callable, arg_index, call_expr.is_colon_call())
    else {
        return registries;
    };
    visit_call_arg_roles_from_type(db, &callable, param, &mut |role| {
        if role.is_direct_arg()
            && let Some(registry) = gmod_string_registry(&role.domain)
            && (registry.reference_roles.contains(&role.role.as_str())
                || (with_defines && registry.is_define_role(&role.role)))
            && !registries
                .iter()
                .any(|other: &&GmodStringRegistry| other.domain == registry.domain)
        {
            registries.push(registry);
        }
    });
    registries
}

/// The call `string_token` is an argument of, with the argument's index.
pub(crate) fn string_call_arg(string_token: &LuaStringToken) -> Option<(LuaCallExpr, usize)> {
    let mut expr = LuaExpr::LiteralExpr(string_token.get_parent::<LuaLiteralExpr>()?);
    while let Some(paren) = expr.get_parent::<LuaParenExpr>() {
        expr = LuaExpr::ParenExpr(paren);
    }
    let args = expr.get_parent::<LuaCallArgList>()?;
    let index = args
        .get_args()
        .position(|arg| arg.get_range() == expr.get_range())?;
    Some((args.get_parent::<LuaCallExpr>()?, index))
}

pub(crate) fn has_non_phrase_role(model: &SemanticModel, token: &LuaStringToken) -> bool {
    string_call_arg(token).is_some_and(|(call, index)| {
        is_net_message_string_context(model, &call, index)
            || is_hook_name_string_context(model, &call, index)
            || arg_registries(model, &call, index, true)
                .iter()
                .any(|registry| registry.domain != GMOD_DOMAIN_LOCALIZATION)
    })
}

/// Where `name` is registered in `registry`, calls first, sorted.
pub(crate) fn registry_definitions<'a>(
    db: &'a DbIndex,
    registry: &GmodStringRegistry,
    name: &str,
) -> Vec<RegistryDefinition<'a>> {
    let mut definitions = Vec::new();
    if let Some(sites) = db
        .get_gmod_infer_index()
        .get_system_aggregate()
        .registry_definitions(registry.domain)
        .and_then(|names| names.get(name))
    {
        definitions.extend(sites.iter().map(RegistryDefinition::Call));
    }
    if registry.domain == GMOD_DOMAIN_LOCALIZATION {
        definitions.extend(
            db.get_localization_files()
                .phrases(name)
                .iter()
                .map(RegistryDefinition::File),
        );
    }
    definitions
}

fn has_definitions(db: &DbIndex, registry: &GmodStringRegistry, name: &str) -> bool {
    db.get_gmod_infer_index()
        .get_system_aggregate()
        .registry_definitions(registry.domain)
        .is_some_and(|names| names.contains_key(name))
        || (registry.domain == GMOD_DOMAIN_LOCALIZATION
            && !db.get_localization_files().phrases(name).is_empty())
}

/// Every name `registry` holds, sorted, with how many places register it.
pub(crate) fn registry_names(db: &DbIndex, registry: &GmodStringRegistry) -> Vec<(String, usize)> {
    let mut names = std::collections::BTreeMap::<String, usize>::new();
    if let Some(registered) = db
        .get_gmod_infer_index()
        .get_system_aggregate()
        .registry_definitions(registry.domain)
    {
        for (key, sites) in registered {
            if let Some(first) = sites.first() {
                let name = if registry.domain == GMOD_DOMAIN_LOCALIZATION {
                    key.as_str()
                } else {
                    first.spelling.as_str()
                };
                names.insert(name.to_owned(), sites.len());
            }
        }
    }
    if registry.domain == GMOD_DOMAIN_LOCALIZATION {
        for (name, phrases) in db.get_localization_files().iter() {
            *names.entry(name.to_string()).or_default() += phrases.len();
        }
    }
    names.into_iter().collect()
}

pub(crate) fn definition_location(
    db: &DbIndex,
    definition: &RegistryDefinition,
) -> Option<Location> {
    match definition {
        RegistryDefinition::Call(site) => db
            .get_vfs()
            .get_document(&site.file_id)?
            .to_lsp_location(site.name_range),
        RegistryDefinition::File(phrase) => {
            let position = Position::new(phrase.line, 0);
            Some(Location::new(
                file_path_to_uri(&phrase.path)?,
                Range::new(position, position),
            ))
        }
    }
}

/// Where the name `string_token` names is registered, and every string that
/// names it: an argument taking a name of the same registry, or a `#phrase`
/// string for a phrase.
pub(crate) fn registry_references(
    compilation: &LuaCompilation,
    semantic_model: &SemanticModel,
    string_token: &LuaStringToken,
    include_declaration: bool,
) -> Option<Vec<Location>> {
    let named = registry_name_at(semantic_model, string_token)?;
    let db = semantic_model.get_db();
    let mut locations = Vec::new();
    if include_declaration {
        locations.extend(
            registry_definitions(db, named.registry, &named.name)
                .iter()
                .filter_map(|definition| definition_location(db, definition)),
        );
    }
    let references = db
        .get_gmod_infer_index()
        .get_system_aggregate()
        .registry_references(named.registry, &named.name);
    let phrases = if named.registry.domain == GMOD_DOMAIN_LOCALIZATION {
        let mut candidates = db
            .get_reference_index()
            .get_string_references(&format!("#{}", named.name));
        if !include_declaration
            && let Some(definitions) = db
                .get_gmod_infer_index()
                .get_system_aggregate()
                .registry_definitions(named.registry.domain)
                .and_then(|names| names.get(&named.name))
        {
            candidates.retain(|site| {
                !definitions
                    .iter()
                    .any(|def| def.file_id == site.file_id && def.name_range == site.value)
            });
        }
        let mut models = std::collections::HashMap::new();
        candidates.retain(|site| {
            let Some(model) = models
                .entry(site.file_id)
                .or_insert_with(|| compilation.get_semantic_model(site.file_id))
            else {
                return false;
            };
            let Some(token) = model
                .get_root()
                .syntax()
                .token_at_offset(site.value.start())
                .right_biased()
                .and_then(LuaStringToken::cast)
            else {
                return false;
            };
            registry_name_at(model, &token)
                .is_some_and(|name| name.registry.domain == GMOD_DOMAIN_LOCALIZATION)
        });
        candidates
    } else {
        Vec::new()
    };
    locations.extend(references.iter().chain(&phrases).filter_map(|site| {
        db.get_vfs()
            .get_document(&site.file_id)?
            .to_lsp_location(site.value)
    }));

    locations.sort_by(|a, b| {
        (a.uri.as_str(), a.range.start.line, a.range.start.character).cmp(&(
            b.uri.as_str(),
            b.range.start.line,
            b.range.start.character,
        ))
    });
    locations.dedup();
    Some(locations)
}

/// The text of each argument of the registering call `site` shows in a hover,
/// with its heading.
pub(crate) fn definition_details(
    analysis: &EmmyLuaAnalysis,
    registry: &GmodStringRegistry,
    site: &GmodRegistryDefinition,
) -> Vec<(&'static str, String)> {
    let Some(semantic_model) = analysis.compilation.get_semantic_model(site.file_id) else {
        return Vec::new();
    };
    let Some(call_expr) = site
        .call
        .to_node_from_root(semantic_model.get_root().syntax())
        .and_then(LuaCallExpr::cast)
    else {
        return Vec::new();
    };
    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();
    registry
        .detail_roles
        .iter()
        .filter_map(|(role, heading)| {
            let (arg_index, _) = find_call_arg_roles(
                &semantic_model,
                &call_expr,
                args.len(),
                registry.domain,
                &[role],
            )
            .into_iter()
            .next()?;
            Some((*heading, argument_text(args.get(arg_index)?)))
        })
        .collect()
}

fn argument_text(arg: &LuaExpr) -> String {
    if let LuaExpr::LiteralExpr(literal) = arg
        && let Some(LuaLiteralToken::String(string)) = literal.get_literal()
    {
        return string.get_value();
    }
    arg.syntax().text().to_string()
}
