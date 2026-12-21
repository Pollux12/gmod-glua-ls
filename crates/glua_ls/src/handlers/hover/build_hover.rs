use std::collections::HashSet;

use glua_code_analysis::{
    DbIndex, LuaCompilation, LuaDeclExtra, LuaDeclId, LuaDocument, LuaInferCache,
    LuaInferenceProvenanceKind, LuaMemberId, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId,
    LuaSignatureId, LuaType, LuaTypeDeclId, RenderLevel, SemanticDeclLevel, SemanticInfo,
    SemanticModel, explicit_param_string_default_reaches_flow, get_member_value_expr,
    inferred_string_default_reaches_flow,
};
use glua_code_analysis::{humanize_member_key_name, humanize_type};
use glua_parser::{
    LuaAssignStat, LuaAstNode, LuaAstToken, LuaCallArgList, LuaChunk, LuaExpr, LuaFuncStat,
    LuaIndexExpr, LuaIndexKey, LuaSyntaxId, LuaSyntaxKind, LuaSyntaxToken, LuaTableExpr,
    LuaTableField, LuaTokenKind, LuaVarExpr, PathTrait,
};
use lsp_types::{Hover, HoverContents, MarkedString, MarkupContent};
use rowan::{TextRange, TextSize};

use crate::handlers::completion::{color_info_from_expr, color_info_from_type, is_color_type};
use crate::handlers::hover::function::{
    build_function_hover, format_doc_default_value, is_function,
};
use crate::handlers::hover::humanize_type_decl::build_type_decl_hover;
use crate::handlers::hover::humanize_types::{hover_humanize_type, infer_property_owner_realm};

use super::{
    color_swatch::color_swatch_markdown,
    find_origin::{find_decl_origin_owners, find_member_origin_owners},
    hover_builder::{HoverBuilder, HoverTypeLabel},
    humanize_types::hover_const_type,
};

pub fn build_semantic_info_hover(
    compilation: &LuaCompilation,
    semantic_model: &SemanticModel,
    db: &DbIndex,
    document: &LuaDocument,
    token: LuaSyntaxToken,
    semantic_info: SemanticInfo,
    range: TextRange,
    render_level: Option<RenderLevel>,
) -> Option<Hover> {
    let assignment_type = get_assignment_target_type(&token, semantic_model);
    let type_before_unguarded_child_inference = if assignment_type.is_none() {
        semantic_info
            .inference_fact()
            .provenance()
            .iter()
            .find(|step| step.event.kind == LuaInferenceProvenanceKind::UnguardedChild)
            .and_then(|step| step.found_type.as_deref())
            .cloned()
    } else {
        None
    };
    let typ = assignment_type.unwrap_or_else(|| semantic_info.display_typ().clone());
    let type_label = HoverTypeLabel::from_semantic_origin(semantic_info.origin);
    let Some(semantic_decl) = semantic_info.semantic_decl else {
        if let Some(hover) = build_subtype_member_hover(
            compilation,
            semantic_model,
            db,
            document,
            &token,
            range,
            render_level,
        ) {
            return Some(hover);
        }
        return build_hover_without_property(db, semantic_model, document, token, typ, type_label);
    };
    let typ = other_realm_member_type(semantic_model, &token, &semantic_decl, typ);
    let hover_builder = build_hover_content(
        compilation,
        semantic_model,
        db,
        Some(typ),
        semantic_decl,
        false,
        Some(token.clone()),
        render_level,
        type_label,
    );
    if let Some(mut hover_builder) = hover_builder {
        if let Some(found_type) = type_before_unguarded_child_inference {
            let detail_render_level = hover_builder.detail_render_level;
            let found_type =
                hover_humanize_type(&mut hover_builder, &found_type, Some(detail_render_level));
            hover_builder.add_annotation_description(format!(
                "Inferred from unguarded member usage. Type before usage inference: `{found_type}`."
            ));
        }
        hover_builder.build_hover_result(document.to_lsp_range(range))
    } else {
        None
    }
}

/// The hover for a member its receiver's class lacks but subtypes define:
/// the first subtype's member, with the classes that define it.
fn build_subtype_member_hover(
    compilation: &LuaCompilation,
    semantic_model: &SemanticModel,
    db: &DbIndex,
    document: &LuaDocument,
    token: &LuaSyntaxToken,
    range: TextRange,
    render_level: Option<RenderLevel>,
) -> Option<Hover> {
    let index_expr = token.parent().and_then(LuaIndexExpr::cast)?;
    if index_expr.get_index_name_token()?.text_range() != token.text_range() {
        return None;
    }
    let (LuaType::Ref(type_id) | LuaType::Def(type_id)) = semantic_model
        .infer_expr(index_expr.get_prefix_expr()?)
        .ok()?
    else {
        return None;
    };
    let key = LuaMemberKey::name(token.text());
    let members = semantic_model.get_subtype_members_for_key(&type_id, &key);
    let (_, member_id) = members.first()?;
    let mut hover_builder = build_hover_content(
        compilation,
        semantic_model,
        db,
        Some(semantic_model.get_type((*member_id).into())),
        LuaSemanticDeclId::Member(*member_id),
        false,
        Some(token.clone()),
        render_level,
        HoverTypeLabel::Plain,
    )?;
    let owners = members
        .iter()
        .map(|(owner, _)| format!("`{}`", owner.get_name()))
        .collect::<Vec<_>>()
        .join(", ");
    hover_builder.add_annotation_description(format!(
        "`{}` is not defined on `{}`. Defined on {owners}.",
        token.text(),
        type_id.get_name()
    ));
    hover_builder.build_hover_result(document.to_lsp_range(range))
}

/// The type to show for a member access that reads `typ`. An access whose
/// realm cannot reach the member's only definition reads `nil`, yet it names
/// that definition, so the hover shows the definition's type.
fn other_realm_member_type(
    semantic_model: &SemanticModel,
    token: &LuaSyntaxToken,
    semantic_decl: &LuaSemanticDeclId,
    typ: LuaType,
) -> LuaType {
    let LuaSemanticDeclId::Member(member_id) = semantic_decl else {
        return typ;
    };
    if !typ.is_nil() {
        return typ;
    }
    let access_realm = semantic_model
        .get_db()
        .get_gmod_infer_index()
        .get_realm_at_offset(&semantic_model.get_file_id(), token.text_range().start());
    let reachable = infer_property_owner_realm(semantic_model, semantic_decl)
        .is_none_or(|member_realm| access_realm.is_compatible_with(member_realm));
    if reachable {
        typ
    } else {
        semantic_model.get_type((*member_id).into())
    }
}

pub fn build_assignment_target_hover(
    compilation: &LuaCompilation,
    semantic_model: &SemanticModel,
    db: &DbIndex,
    document: &LuaDocument,
    token: LuaSyntaxToken,
    render_level: Option<RenderLevel>,
) -> Option<Hover> {
    let typ = get_assignment_target_type(&token, semantic_model)?;
    let range = token.text_range();
    if let Some(semantic_decl) = get_assignment_target_semantic_decl(db, semantic_model, &token) {
        let hover_builder = build_hover_content(
            compilation,
            semantic_model,
            db,
            Some(typ),
            semantic_decl,
            false,
            Some(token.clone()),
            render_level,
            HoverTypeLabel::Plain,
        )?;
        return hover_builder.build_hover_result(document.to_lsp_range(range));
    }

    build_hover_without_property(
        db,
        semantic_model,
        document,
        token,
        typ,
        HoverTypeLabel::Plain,
    )
}

fn build_hover_without_property(
    db: &DbIndex,
    semantic_model: &SemanticModel,
    document: &LuaDocument,
    token: LuaSyntaxToken,
    typ: LuaType,
    type_label: HoverTypeLabel,
) -> Option<Hover> {
    if let Some(hover) =
        build_dynamic_field_hover_without_property(db, semantic_model, &token, &typ)
    {
        return Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: lsp_types::MarkupKind::Markdown,
                value: hover,
            }),
            range: document.to_lsp_range(token.text_range()),
        });
    }

    let render_level = RenderLevel::Detailed;

    let type_text = humanize_type(db, &typ, render_level);
    let hover = if token.kind() == LuaTokenKind::TkName.into() {
        format!(
            "```lua\n{}: {type_text}\n```",
            type_label.format(token.text().to_string())
        )
    } else {
        format_type_label_hover(type_label, type_text)
    };
    Some(Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: lsp_types::MarkupKind::Markdown,
            value: hover,
        }),
        range: document.to_lsp_range(token.text_range()),
    })
}

fn format_type_label_hover(type_label: HoverTypeLabel, type_text: String) -> String {
    match type_label {
        HoverTypeLabel::Plain if type_text.contains('\n') => {
            format!("```lua\n{type_text}\n```")
        }
        HoverTypeLabel::Plain => type_text,
        HoverTypeLabel::Inferred => format!("```lua\n{}\n```", type_label.format(type_text)),
    }
}

fn build_dynamic_field_hover_without_property(
    db: &DbIndex,
    semantic_model: &SemanticModel,
    token: &LuaSyntaxToken,
    typ: &LuaType,
) -> Option<String> {
    let index_expr = token.parent()?.ancestors().find_map(LuaIndexExpr::cast)?;
    let index_key = index_expr.get_index_key()?;
    let key_range = index_key.get_range()?;
    if !key_range.contains_range(token.text_range()) {
        return None;
    }

    let field_name = index_key.get_path_part();
    if field_name.is_empty() {
        return None;
    }
    let display_field_name = humanize_member_key_name(&field_name);

    let prefix_type = semantic_model
        .infer_expr(index_expr.get_prefix_expr()?)
        .ok()?;
    if !is_dynamic_field_for_type(
        db,
        semantic_model,
        &prefix_type,
        &field_name,
        index_expr.get_position(),
    ) {
        return None;
    }

    let hover_type = if matches!(typ, LuaType::Nil | LuaType::Unknown) {
        LuaType::Any
    } else {
        typ.clone()
    };

    let type_humanize_text = if hover_type.is_const() {
        hover_const_type(db, &hover_type, RenderLevel::Detailed)
    } else {
        humanize_type(db, &hover_type, RenderLevel::Simple)
    };

    Some(format!(
        "```lua\n{}: {}\n```",
        HoverTypeLabel::Inferred.format(display_field_name),
        type_humanize_text
    ))
}

fn is_dynamic_field_for_type(
    db: &DbIndex,
    semantic_model: &SemanticModel,
    typ: &LuaType,
    field_name: &str,
    position_offset: TextSize,
) -> bool {
    let emmyrc = db.get_emmyrc();
    if !emmyrc.gmod.enabled || !emmyrc.gmod.infer_dynamic_fields {
        return false;
    }

    let key = LuaMemberKey::name(field_name);
    semantic_model
        .get_member_info_with_key_at_offset(typ, key, true, position_offset)
        .is_some_and(|members| {
            members
                .iter()
                .any(|member| member.property_owner_id.is_none())
        })
}

pub fn build_hover_content_for_completion<'a>(
    compilation: &'a LuaCompilation,
    semantic_model: &'a SemanticModel,
    db: &DbIndex,
    property_id: LuaSemanticDeclId,
) -> Option<HoverBuilder<'a>> {
    let typ = match property_id {
        LuaSemanticDeclId::LuaDecl(decl_id) => {
            Some(semantic_model.get_type(decl_id.into()).clone())
        }
        LuaSemanticDeclId::Member(member_id) => {
            Some(semantic_model.get_type(member_id.into()).clone())
        }
        _ => None,
    };
    build_hover_content(
        compilation,
        semantic_model,
        db,
        typ,
        property_id,
        true,
        None,
        None,
        HoverTypeLabel::Plain,
    )
}

fn build_hover_content<'a>(
    compilation: &'a LuaCompilation,
    semantic_model: &'a SemanticModel,
    db: &DbIndex,
    typ: Option<LuaType>,
    property_id: LuaSemanticDeclId,
    is_completion: bool,
    token: Option<LuaSyntaxToken>,
    render_level: Option<RenderLevel>,
    type_label: HoverTypeLabel,
) -> Option<HoverBuilder<'a>> {
    let mut builder = match render_level {
        Some(level) => HoverBuilder::new_with_level(
            compilation,
            semantic_model,
            token,
            is_completion,
            Some(level),
        ),
        None => HoverBuilder::new(compilation, semantic_model, token, is_completion),
    };
    builder.set_type_label(type_label);
    match property_id {
        LuaSemanticDeclId::LuaDecl(decl_id) => {
            let typ = typ?;
            build_decl_hover(&mut builder, db, typ, decl_id, is_completion)?;
        }
        LuaSemanticDeclId::Member(member_id) => {
            let typ = typ?;
            build_member_hover(&mut builder, db, typ, member_id, is_completion);
        }
        LuaSemanticDeclId::TypeDecl(type_decl_id) => {
            build_type_decl_hover(&mut builder, db, type_decl_id);
        }
        _ => return None,
    }
    Some(builder)
}

fn build_decl_hover(
    builder: &mut HoverBuilder,
    db: &DbIndex,
    typ: LuaType,
    decl_id: LuaDeclId,
    is_completion: bool,
) -> Option<()> {
    let decl = db.get_decl_index().get_decl(&decl_id)?;

    let mut semantic_decls =
        find_decl_origin_owners(builder.compilation, builder.semantic_model, decl_id)
            .get_types(builder.semantic_model);

    if is_function(&typ) && !builder.type_label().is_inferred() {
        adjust_semantic_decls(
            builder,
            &mut semantic_decls,
            &LuaSemanticDeclId::LuaDecl(decl_id),
            &typ,
        );

        build_function_hover(builder, db, &semantic_decls);

        if let Some((LuaSemanticDeclId::Member(member_id), _)) = semantic_decls
            .iter()
            .find(|(decl, _)| matches!(decl, LuaSemanticDeclId::Member(_)))
        {
            let member = db.get_member_index().get_member(member_id);
            builder.set_location_path(member);
        }

        // `typ` may be a generic-instantiated type here, so the original type must be fetched from member
        builder
            .add_signature_params_rets_description(builder.semantic_model.get_type(decl_id.into()));
    } else {
        if typ.is_const() {
            let const_value = hover_const_type(db, &typ, builder.detail_render_level);
            let prefix = if decl.is_local() {
                "local "
            } else {
                "(global) "
            };
            let description = format!("{}{}: {}", prefix, decl.get_name(), const_value);
            builder.set_type_description(builder.format_type_description(description));
        } else {
            let decl_hover_type = typ.clone();
            let type_humanize_text =
                hover_humanize_type(builder, &decl_hover_type, Some(builder.detail_render_level));
            let prefix = if decl.is_local() {
                "local "
            } else {
                "(global) "
            };

            // Append default value when available (explicit param default or
            // inferred `x = x or "literal"` default), using the same syntax
            // as function-hover default params/returns.
            let default_suffix = resolve_decl_default_display(builder, decl_id);
            let description = format!(
                "{}{}: {}{}",
                prefix,
                decl.get_name(),
                type_humanize_text,
                default_suffix,
            );
            builder.set_type_description(builder.format_type_description(description));
        }

        let mut semantic_decl_set = HashSet::new();
        let decl_decl = LuaSemanticDeclId::LuaDecl(decl_id);
        semantic_decl_set.insert(&decl_decl);
        if !is_completion {
            semantic_decl_set.extend(semantic_decls.iter().map(|(decl, _)| decl));
        }
        for semantic_decl in semantic_decl_set {
            builder.add_description(semantic_decl);
        }
    }

    if let Some(desc) = get_gmod_class_description(db, &typ) {
        builder.add_annotation_description(desc);
    }
    if !is_completion {
        add_decl_color_preview(builder, db, &typ, decl_id);
    }

    if let LuaDeclExtra::Param {
        idx, signature_id, ..
    } = &decl.extra
    {
        if let Some(signature) = db.get_signature_index().get(signature_id)
            && let Some(param_info) = signature.get_param_info_by_id(*idx)
            && let Some(description) = &param_info.description
        {
            builder.add_annotation_description(description.clone());
        }
    }

    Some(())
}

/// Resolve a displayable default suffix for a declaration at the hover site.
///
/// Checks for an explicit param default first (from `---@param x type="default"`),
/// then for an inferred default (from `x = x or "literal"`).
/// Returns a string like ` = "value"` or ` = 3` (empty string if no default).
///
/// Uses flow-validity checking to ensure the default is still live at the
/// hover site (not killed by a later reassignment).
fn resolve_decl_default_display(builder: &HoverBuilder, decl_id: LuaDeclId) -> String {
    let Some(trigger_token) = builder.get_trigger_token() else {
        return String::new();
    };

    let file_id = builder.semantic_model.get_file_id();
    let db = builder.semantic_model.get_db();
    let flow_tree = db.get_flow_index().get_flow_tree(&file_id);
    let root = flow_tree.and_then(|_| {
        db.get_vfs()
            .get_syntax_tree(&file_id)
            .and_then(|tree| LuaChunk::cast(tree.get_red_root()))
    });

    let Some((flow_tree, root)) = flow_tree.zip(root) else {
        return String::new();
    };

    // Walk up ancestors to find a node with a flow binding.
    // This handles declaration sites (LocalName), assignment LHS,
    // and reference sites (NameExpr) uniformly.
    let mut use_flow_id = None;

    let token_syntax_id = LuaSyntaxId::from_token(&trigger_token);
    if let Some(flow_id) = flow_tree.get_flow_id(token_syntax_id) {
        use_flow_id = Some(flow_id);
    }

    if use_flow_id.is_none() {
        let mut current = trigger_token.parent();
        while let Some(node) = current {
            let syntax_id = LuaSyntaxId::from_node(&node);
            if let Some(flow_id) = flow_tree.get_flow_id(syntax_id) {
                use_flow_id = Some(flow_id);
                break;
            }
            current = node.parent();
        }
    }

    let mut cache = LuaInferCache::new(file_id, Default::default());

    // Seed the cache with the use-site realm so that flow-reachability
    // checks evaluate from the correct realm context (not the declaration
    // position fallback).
    let use_site_realm = db
        .get_gmod_infer_index()
        .get_realm_at_offset(&file_id, trigger_token.text_range().start());
    cache.set_query_realm(Some(use_site_realm));

    if let Some(decl) = db.get_decl_index().get_decl(&decl_id) {
        if let LuaDeclExtra::Param {
            idx, signature_id, ..
        } = &decl.extra
        {
            if let Some(default_val) = db
                .get_signature_index()
                .get(signature_id)
                .and_then(|sig| sig.get_param_info_by_id(*idx))
                .and_then(|info| info.default_value.as_ref())
            {
                // At the declaration site itself (hovering the param name in
                // the function signature), the explicit default is always valid.
                // For use sites, check flow-validity.
                let flow_valid = match use_flow_id {
                    Some(use_flow_id) => explicit_param_string_default_reaches_flow(
                        db,
                        flow_tree,
                        &mut cache,
                        &root,
                        decl_id,
                        use_flow_id,
                    ),
                    // No flow binding found — this is likely the declaration
                    // site. Show the explicit default.
                    None => true,
                };

                if flow_valid {
                    return format!(" = {}", format_doc_default_value(default_val));
                }
            }
        }
    }

    // Only show if we have a flow ID to validate against.
    let Some(use_flow_id) = use_flow_id else {
        return String::new();
    };

    if let Some(candidates) = db
        .get_property_index()
        .get_inferred_string_defaults(&decl_id)
    {
        let trigger_range = trigger_token.text_range();
        for candidate in candidates {
            // If the trigger token is the LHS variable of the self-coalescing
            // assignment (e.g. hovering the LHS `x` of `x = x or "literal"`),
            // the default is being established here, so it's always valid.
            // Narrow check: only the matching LHS variable range — NOT the
            // entire assignment statement — so that hovering the RHS read
            // (e.g. the `x` in `x = <here>x or "literal"`) does not inherit
            // the default.
            let at_assignment_site = candidate.source_range.contains_range(trigger_range)
                && trigger_token.parent().is_some_and(|parent| {
                    parent
                        .ancestors()
                        .find_map(LuaAssignStat::cast)
                        .is_some_and(|assign| {
                            assign.get_range() == candidate.source_range
                                && assign.get_var_and_expr_list().0.iter().any(|var| {
                                    var.syntax().text_range().contains_range(trigger_range)
                                })
                        })
                });

            let reaches = at_assignment_site
                || inferred_string_default_reaches_flow(
                    db,
                    flow_tree,
                    &mut cache,
                    &root,
                    decl_id,
                    use_flow_id,
                    candidate.source_range,
                );
            if reaches {
                return format!(" = {:?}", candidate.value);
            }
        }
    }

    String::new()
}

fn build_member_hover(
    builder: &mut HoverBuilder,
    db: &DbIndex,
    typ: LuaType,
    member_id: LuaMemberId,
    is_completion: bool,
) -> Option<()> {
    let member = db.get_member_index().get_member(&member_id)?;
    let mut semantic_decls = find_member_origin_owners(
        builder.compilation,
        builder.semantic_model,
        member_id,
        true,
        builder
            .get_trigger_token()
            .map(|token| token.text_range().start()),
    )
    .get_types(builder.semantic_model);
    let should_render_as_function = is_function(&typ)
        || semantic_decls
            .iter()
            .any(|(_, semantic_typ)| is_function(semantic_typ));

    let member_name = match member.get_key() {
        LuaMemberKey::Name(name) => humanize_member_key_name(name.as_str()),
        LuaMemberKey::Integer(i) => format!("[{}]", i),
        _ => return None,
    };

    if should_render_as_function {
        extend_gmod_hook_semantic_decls(builder, db, member, &mut semantic_decls);

        adjust_semantic_decls(
            builder,
            &mut semantic_decls,
            &LuaSemanticDeclId::Member(member_id),
            &typ,
        );

        build_function_hover(builder, db, &semantic_decls);

        builder.set_location_path(Some(member));

        // `typ` may be a generic-instantiated type here, so the original type must be fetched from member
        let mut has_signature_docs = false;
        let current_signature_type = builder.semantic_model.get_type(member.get_id().into());
        let before_len = builder.annotation_description.len();
        builder.add_signature_params_rets_description(current_signature_type);
        if builder.annotation_description.len() > before_len {
            has_signature_docs = true;
        }

        if !has_signature_docs {
            for (_, signature_type) in &semantic_decls {
                let before_len = builder.annotation_description.len();
                builder.add_signature_params_rets_description(signature_type.clone());
                if builder.annotation_description.len() > before_len {
                    break;
                }
            }
        }
    } else {
        if typ.is_const() {
            let const_value = hover_const_type(db, &typ, builder.detail_render_level);
            let description = format!("(field) {}: {}", member_name, const_value);
            builder.set_type_description(builder.format_type_description(description));
            builder.set_location_path(Some(member));
        } else {
            // Assignment sites describe the value being written; ordinary
            // read sites retain the accumulated member type.
            //
            // Resolution order:
            //   1. At a plain assignment target, retain the already-projected `typ`.
            //   2. At a read with multiple distinct origins, union them.
            //   3. Otherwise, preserve the semantic type selected by the caller.
            let unique_origin_types: Vec<LuaType> = {
                let mut seen: Vec<LuaType> = Vec::new();
                for (_, t) in &semantic_decls {
                    if !seen.iter().any(|s| s == t) {
                        seen.push(t.clone());
                    }
                }
                seen
            };
            let is_plain_assignment_target = builder
                .get_trigger_token()
                .and_then(|token| get_plain_assignment_target_for_token(&token))
                .is_some();
            // A loader's default and an authored field are both real
            // definitions, but their union omits ordinary runtime writes.
            // Keep the actual access type without changing navigation.
            let loader_default_origin = !is_completion
                && unique_origin_types.len() > 1
                && (member.is_loader_default()
                    || semantic_decls.iter().any(|(decl, _)| {
                        let LuaSemanticDeclId::Member(id) = decl else {
                            return false;
                        };
                        db.get_member_index()
                            .get_member(id)
                            .is_some_and(glua_code_analysis::LuaMember::is_loader_default)
                    }));
            let member_hover_type = if is_plain_assignment_target || loader_default_origin {
                typ.clone()
            } else if unique_origin_types.len() > 1 {
                let mut acc = unique_origin_types[0].clone();
                for t in &unique_origin_types[1..] {
                    acc = glua_code_analysis::TypeOps::Union.apply(db, &acc, t);
                }
                acc
            } else {
                typ.clone()
            };
            let level = if member_hover_type.is_module_ref() {
                builder.detail_render_level
            } else {
                RenderLevel::Simple
            };
            let type_humanize_text = hover_humanize_type(builder, &member_hover_type, Some(level));
            let description = format!("(field) {}: {}", member_name, type_humanize_text);
            builder.set_type_description(builder.format_type_description(description));
            builder.set_location_path(Some(member));
        }

        let mut semantic_decl_set = HashSet::new();
        let member_decl = LuaSemanticDeclId::Member(member.get_id());
        semantic_decl_set.insert(&member_decl);
        if !is_completion {
            semantic_decl_set.extend(semantic_decls.iter().map(|(decl, _)| decl));
        }
        for semantic_decl in semantic_decl_set {
            builder.add_description(semantic_decl);
        }
    }

    if let Some(desc) = get_gmod_class_description(db, &typ) {
        builder.add_annotation_description(desc);
    }
    if !is_completion {
        add_member_color_preview(builder, db, &typ, member_id);
    }

    Some(())
}

fn add_decl_color_preview(
    builder: &mut HoverBuilder,
    db: &DbIndex,
    typ: &LuaType,
    decl_id: LuaDeclId,
) -> Option<()> {
    if !db.get_emmyrc().document_color.enable {
        return None;
    }
    let color = color_info_from_type(typ).or_else(|| {
        if !is_color_type(typ) && !matches!(typ, LuaType::Unknown) {
            return None;
        }
        let decl = db.get_decl_index().get_decl(&decl_id)?;
        let value_syntax_id = decl.get_value_syntax_id()?;
        if !can_hover_value_expr_be_color(value_syntax_id.get_kind()) {
            return None;
        }
        let tree = db.get_vfs().get_syntax_tree(&decl_id.file_id)?;
        let value_node = value_syntax_id.to_node_from_root(&tree.get_red_root())?;
        LuaExpr::cast(value_node).and_then(|expr| color_info_from_expr(&expr))
    })?;
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    let prefix = if decl.is_local() {
        "local "
    } else {
        "(global) "
    };
    let description = format!("{}{}: {}", prefix, decl.get_name(), color.gmod_display);
    builder.set_type_description(builder.format_type_description(description));
    builder.add_annotation_description(color_swatch_markdown(
        color.red,
        color.green,
        color.blue,
        color.alpha,
        &color.gmod_display,
    ));
    Some(())
}

fn add_member_color_preview(
    builder: &mut HoverBuilder,
    db: &DbIndex,
    typ: &LuaType,
    member_id: LuaMemberId,
) -> Option<()> {
    if !db.get_emmyrc().document_color.enable {
        return None;
    }
    let color = color_info_from_type(typ).or_else(|| {
        if !is_color_type(typ) && !matches!(typ, LuaType::Unknown) {
            return None;
        }
        get_member_value_expr(db, member_id).and_then(|expr| color_info_from_expr(&expr))
    })?;
    let member = db.get_member_index().get_member(&member_id)?;
    let member_name = match member.get_key() {
        LuaMemberKey::Name(name) => humanize_member_key_name(name.as_str()),
        _ => return None,
    };
    let description = format!("(field) {}: {}", member_name, color.gmod_display);
    builder.set_type_description(builder.format_type_description(description));
    builder.add_annotation_description(color_swatch_markdown(
        color.red,
        color.green,
        color.blue,
        color.alpha,
        &color.gmod_display,
    ));
    Some(())
}

fn can_hover_value_expr_be_color(kind: LuaSyntaxKind) -> bool {
    matches!(kind, LuaSyntaxKind::CallExpr | LuaSyntaxKind::LiteralExpr)
}

fn get_gmod_class_description(db: &DbIndex, typ: &LuaType) -> Option<String> {
    if !db.get_emmyrc().gmod.enabled {
        return None;
    }

    // Check VGUI panels first
    if let Some((panel_name, base_name)) = get_vgui_panel_name(db, typ) {
        return Some(match base_name {
            Some(base) => format!("---\n**VGUI Panel:** `{panel_name}` (Base: `{base}`)"),
            None => format!("---\n**VGUI Panel:** `{panel_name}`"),
        });
    }

    let type_id = match typ {
        LuaType::Ref(id) | LuaType::Def(id) => id,
        _ => return None,
    };

    let supers = db.get_type_index().get_super_types(type_id)?;
    for super_type in supers {
        let super_name = match &super_type {
            LuaType::Def(id) | LuaType::Ref(id) => id.get_simple_name(),
            _ => continue,
        };

        let label = match super_name {
            "Entity" => "Scripted Entity",
            "Weapon" => "Scripted Weapon",
            "CEffect" => "Scripted Effect",
            "Tool" => "Tool",
            "Plugin" => "Plugin",
            "Gamemode" => "Gamemode",
            _ => continue,
        };

        return Some(format!(
            "---\n**{label}:** `{}` (Base: `{super_name}`)",
            type_id.get_simple_name()
        ));
    }

    None
}

fn get_vgui_panel_name(db: &DbIndex, typ: &LuaType) -> Option<(String, Option<String>)> {
    match typ {
        LuaType::Ref(type_decl_id) | LuaType::Def(type_decl_id) => {
            let type_name = type_decl_id.get_simple_name();
            let base_name = db
                .get_gmod_class_metadata_index()
                .get_vgui_panel_base(db.get_vfs(), type_name)?;
            Some((type_name.to_string(), base_name))
        }
        LuaType::Generic(generic) => {
            let type_decl_id = generic.get_base_type_id_ref();
            let type_name = type_decl_id.get_simple_name();
            let base_name = db
                .get_gmod_class_metadata_index()
                .get_vgui_panel_base(db.get_vfs(), type_name)?;
            Some((type_name.to_string(), base_name))
        }
        LuaType::Instance(instance) => get_vgui_panel_name(db, instance.get_base()),
        LuaType::Union(union_type) => {
            for union_member in union_type.types() {
                if let Some(panel_info) = get_vgui_panel_name(db, union_member) {
                    return Some(panel_info);
                }
            }

            None
        }
        _ => None,
    }
}

fn extend_gmod_hook_semantic_decls(
    builder: &HoverBuilder,
    db: &DbIndex,
    member: &glua_code_analysis::LuaMember,
    semantic_decls: &mut Vec<(LuaSemanticDeclId, LuaType)>,
) {
    if !builder.semantic_model.get_emmyrc().gmod.enabled {
        return;
    }

    let Some(LuaMemberOwner::Type(owner_type_decl_id)) =
        db.get_member_index().get_current_owner(&member.get_id())
    else {
        return;
    };

    let owner_name = owner_type_decl_id.get_simple_name();
    let hook_owners = glua_code_analysis::gmod_hook_owner_group_of(db, owner_type_decl_id);
    if hook_owners.is_empty() {
        return;
    }

    let member_key = member.get_key().clone();
    let trigger_position = builder
        .get_trigger_token()
        .map(|token| token.text_range().start());
    extend_gmod_hook_same_owner_semantic_decls(
        builder,
        db,
        owner_type_decl_id,
        &member_key,
        trigger_position,
        semantic_decls,
    );

    // The owner's own definitions are the same-owner ones above.
    for fallback_owner_name in hook_owners
        .iter()
        .filter(|name| !name.eq_ignore_ascii_case(owner_name))
    {
        let fallback_type = LuaType::Ref(
            builder
                .semantic_model
                .resolve_global_class(fallback_owner_name),
        );
        let member_infos = match trigger_position {
            Some(trigger_position) => builder.semantic_model.get_member_info_with_key_at_offset(
                &fallback_type,
                member_key.clone(),
                true,
                trigger_position,
            ),
            None => builder.semantic_model.get_member_info_with_key(
                &fallback_type,
                member_key.clone(),
                true,
            ),
        };
        let Some(member_infos) = member_infos else {
            continue;
        };

        for member_info in member_infos {
            let Some(property_owner_id) = member_info.property_owner_id else {
                continue;
            };

            if semantic_decls
                .iter()
                .any(|(decl_id, _)| decl_id == &property_owner_id)
            {
                continue;
            }

            let owner_type = match property_owner_id {
                LuaSemanticDeclId::LuaDecl(decl_id) => {
                    builder.semantic_model.get_type(decl_id.into())
                }
                LuaSemanticDeclId::Member(member_id) => {
                    builder.semantic_model.get_type(member_id.into())
                }
                _ => continue,
            };

            if !is_function(&owner_type) {
                continue;
            }

            semantic_decls.push((property_owner_id, owner_type));
        }
    }
}

fn extend_gmod_hook_same_owner_semantic_decls(
    builder: &HoverBuilder,
    db: &DbIndex,
    owner_type_decl_id: &LuaTypeDeclId,
    member_key: &LuaMemberKey,
    trigger_position: Option<rowan::TextSize>,
    semantic_decls: &mut Vec<(LuaSemanticDeclId, LuaType)>,
) {
    let LuaMemberKey::Name(hook_name) = member_key else {
        return;
    };

    let module_index = db.get_module_index();
    let caller_file_id = builder.semantic_model.get_file_id();
    let caller_workspace_id = module_index.get_workspace_id(caller_file_id);
    let infer_index = db.get_gmod_infer_index();
    let caller_mask = infer_index.get_state_mask_at_offset(
        &caller_file_id,
        trigger_position.unwrap_or_else(|| TextSize::new(0)),
    );
    let target_access_path = format!("{}.{}", owner_type_decl_id.get_simple_name(), hook_name);
    let mut same_owner_candidates = Vec::new();
    for file_id in db.get_vfs().get_all_file_ids() {
        let workspace_priority = if let Some(caller_workspace_id) = caller_workspace_id {
            let Some(candidate_workspace_id) = module_index.get_workspace_id(file_id) else {
                continue;
            };
            let Some(priority) = module_index
                .workspace_resolution_priority(caller_workspace_id, candidate_workspace_id)
            else {
                continue;
            };
            priority
        } else {
            0
        };

        let Some(semantic_model) = builder.compilation.get_semantic_model(file_id) else {
            continue;
        };
        let Some(tree) = semantic_model.get_db().get_vfs().get_syntax_tree(&file_id) else {
            continue;
        };
        let root = tree.get_red_root();

        for func_stat in tree.get_chunk_node().descendants::<LuaFuncStat>() {
            let Some(func_name) = func_stat.get_func_name() else {
                continue;
            };
            if func_name.get_access_path().as_deref() != Some(target_access_path.as_str()) {
                continue;
            }

            let Some(node) = func_stat.get_syntax_id().to_node_from_root(&root) else {
                continue;
            };
            let Some(func_stat) = LuaFuncStat::cast(node) else {
                continue;
            };
            let Some(func_name) = func_stat.get_func_name() else {
                continue;
            };
            let Some(LuaSemanticDeclId::Member(member_id)) = semantic_model.find_decl(
                func_name.syntax().clone().into(),
                SemanticDeclLevel::default(),
            ) else {
                continue;
            };
            let Some(LuaMemberOwner::Type(candidate_owner)) =
                db.get_member_index().get_current_owner(&member_id)
            else {
                continue;
            };
            if *candidate_owner != *owner_type_decl_id {
                continue;
            }
            let candidate_mask =
                infer_index.get_state_mask_at_offset(&member_id.file_id, member_id.get_position());
            if !caller_mask.is_compatible_with(candidate_mask) {
                continue;
            }

            let same_owner_decl = LuaSemanticDeclId::Member(member_id);
            if semantic_decls
                .iter()
                .any(|(decl_id, _)| decl_id == &same_owner_decl)
            {
                continue;
            }

            let owner_type = semantic_model.get_type(member_id.into());
            if !is_function(&owner_type) {
                continue;
            }

            same_owner_candidates.push((workspace_priority, same_owner_decl, owner_type));
        }
    }

    let Some(best_priority) = same_owner_candidates
        .iter()
        .map(|(priority, _, _)| *priority)
        .min()
    else {
        return;
    };

    for (_, same_owner_decl, owner_type) in same_owner_candidates
        .into_iter()
        .filter(|(priority, _, _)| *priority == best_priority)
    {
        semantic_decls.push((same_owner_decl, owner_type));
    }
}

pub fn add_signature_param_description(
    db: &DbIndex,
    marked_strings: &mut Vec<MarkedString>,
    signature_id: LuaSignatureId,
) -> Option<()> {
    let signature = db.get_signature_index().get(&signature_id)?;
    let param_count = signature.params.len();
    let mut s = String::new();
    for i in 0..param_count {
        let param_info = match signature.get_param_info_by_id(i) {
            Some(info) => info,
            None => continue,
        };

        if let Some(description) = &param_info.description {
            s.push_str(&format!(
                "@*param* `{}` — {}\n\n",
                param_info.name, description
            ));
        }
    }

    if !s.is_empty() {
        marked_strings.push(MarkedString::from_markdown(s));
    }
    Some(())
}

pub fn add_signature_ret_description(
    db: &DbIndex,
    marked_strings: &mut Vec<MarkedString>,
    signature_id: LuaSignatureId,
) -> Option<()> {
    let signature = db.get_signature_index().get(&signature_id)?;
    let mut s = String::new();
    for ret_info in &signature.return_docs {
        if let Some(description) = &ret_info.description {
            s.push_str(&format!(
                "@*return* {} — {}\n\n",
                match &ret_info.name {
                    Some(name) if !name.is_empty() => format!("`{}` ", name),
                    _ => "".to_string(),
                },
                description
            ));
        }
    }
    if !s.is_empty() {
        marked_strings.push(MarkedString::from_markdown(s));
    }
    Some(())
}

fn get_plain_assignment_target_for_token(trigger_token: &LuaSyntaxToken) -> Option<LuaVarExpr> {
    let target = get_assignment_target_for_token(trigger_token)?;
    let assign_stat = LuaAssignStat::cast(target.syntax().parent()?)?;
    (assign_stat.get_assign_op()?.get_token_kind() == LuaTokenKind::TkAssign).then_some(target)
}

fn get_assignment_target_type(
    trigger_token: &LuaSyntaxToken,
    semantic_model: &SemanticModel,
) -> Option<LuaType> {
    let target = get_plain_assignment_target_for_token(trigger_token)?;
    // A doc tag on the assignment statement (e.g. `---@type T` on
    // `ENT.Foo = nil`) owns the target's type; keep it instead of the raw
    // assigned value, which is `nil` for an annotation-only delete.
    if let Some(doc_type) = semantic_model.plain_assignment_target_doc_type(&target) {
        return Some(doc_type);
    }
    semantic_model.infer_plain_assignment_target_value(&target)
}

fn get_assignment_target_semantic_decl(
    db: &DbIndex,
    semantic_model: &SemanticModel,
    trigger_token: &LuaSyntaxToken,
) -> Option<LuaSemanticDeclId> {
    let target = get_assignment_target_for_token(trigger_token)?;
    let file_id = semantic_model.get_file_id();
    match target {
        LuaVarExpr::NameExpr(name_expr) => {
            let decl_id = db
                .get_reference_index()
                .get_var_reference_decl(&file_id, name_expr.get_range())?;
            Some(LuaSemanticDeclId::LuaDecl(decl_id))
        }
        LuaVarExpr::IndexExpr(index_expr) => Some(LuaSemanticDeclId::Member(LuaMemberId::new(
            index_expr.get_syntax_id(),
            file_id,
        ))),
    }
}

fn get_assignment_target_for_token(trigger_token: &LuaSyntaxToken) -> Option<LuaVarExpr> {
    let assign_stat = trigger_token
        .parent_ancestors()
        .find_map(LuaAssignStat::cast)?;
    assign_stat
        .get_var_and_expr_list()
        .0
        .into_iter()
        .find(|target| token_is_assignment_target(target, trigger_token))
}

fn token_is_assignment_target(target: &LuaVarExpr, trigger_token: &LuaSyntaxToken) -> bool {
    let trigger_range = trigger_token.text_range();
    match target {
        LuaVarExpr::NameExpr(name_expr) => name_expr
            .get_name_token()
            .is_some_and(|name| name.get_range().contains_range(trigger_range)),
        LuaVarExpr::IndexExpr(index_expr) => match index_expr.get_index_key() {
            Some(LuaIndexKey::Name(key)) => key.get_range().contains_range(trigger_range),
            Some(
                LuaIndexKey::String(_)
                | LuaIndexKey::Integer(_)
                | LuaIndexKey::Expr(_)
                | LuaIndexKey::Idx(_),
            )
            | None => false,
        },
    }
}

#[allow(unused)]
fn adjust_semantic_decls(
    builder: &mut HoverBuilder,
    semantic_decls: &mut Vec<(LuaSemanticDeclId, LuaType)>,
    current_semantic_decl_id: &LuaSemanticDeclId,
    current_type: &LuaType,
) -> Option<()> {
    if let Some(pos) = semantic_decls
        .iter()
        .position(|(decl, typ)| decl == current_semantic_decl_id && current_type == typ)
    {
        let item = semantic_decls.remove(pos);
        semantic_decls.push(item);
        return Some(());
    }

    if let Some(pos) = semantic_decls
        .iter()
        .position(|(_, typ)| current_type == typ)
    {
        let should_preserve_current_member = matches!(
            current_semantic_decl_id,
            LuaSemanticDeclId::Member(member_id)
                if builder
                    .semantic_model
                    .get_db()
                    .get_member_index()
                    .get_member(member_id)
                    .is_some_and(|member| {
                        member.get_syntax_id().get_kind() == LuaSyntaxKind::IndexExpr
                    })
        ) && semantic_decls
            .get(pos)
            .is_some_and(|(decl, _)| decl != current_semantic_decl_id);

        if should_preserve_current_member
            && has_add_to_semantic_decls(builder, current_semantic_decl_id).unwrap_or(true)
        {
            semantic_decls.push((current_semantic_decl_id.clone(), current_type.clone()));
        } else {
            let item = semantic_decls.remove(pos);
            semantic_decls.push(item);
        }
        return Some(());
    }

    // semantic_decls is the result of tracing the original definition and does not include the current content
    let current_len = semantic_decls.len();
    if current_len == 0 {
        semantic_decls.push((current_semantic_decl_id.clone(), current_type.clone()));
        return Some(());
    }
    // With an original definition, the current content is derived or a union of all instantiated items, which is hard to tell apart
    // If the current definition is a LuaDecl and the original definition was traced, it need not be added
    if let LuaSemanticDeclId::LuaDecl(_) = current_semantic_decl_id {
        return Some(());
    }

    // If the current definition exists in the original definition group, it also need not be added.
    // There is a hard problem: when the returned `current_semantic_decl_id` is a member, it is not necessarily what the current token points to, so another check is needed;
    // if it has an actual definition, it still needs to be added, e.g. signature.
    // Also exclude Unknown types: a legacy-module `NameExpr` member has its type bound to the
    // LuaDecl owner (not the Member owner), so the member's cached type is Unknown. In that case
    // we must still add the current Signature type so hover can render the function properly.
    if semantic_decls.iter().any(|(decl, typ)| {
        decl == current_semantic_decl_id && !typ.is_signature() && !typ.is_unknown()
    }) {
        return Some(());
    }

    if has_add_to_semantic_decls(builder, current_semantic_decl_id).unwrap_or(true) {
        semantic_decls.push((current_semantic_decl_id.clone(), current_type.clone()));
    };

    Some(())
}

fn has_add_to_semantic_decls(
    builder: &mut HoverBuilder,
    semantic_decl_id: &LuaSemanticDeclId,
) -> Option<bool> {
    if let LuaSemanticDeclId::Member(member_id) = semantic_decl_id {
        let semantic_model = if member_id.file_id == builder.semantic_model.get_file_id() {
            builder.semantic_model
        } else {
            &builder.compilation.get_semantic_model(member_id.file_id)?
        };

        let root = semantic_model.get_root().syntax();
        let current_node = member_id.get_syntax_id().to_node_from_root(root)?;
        if member_id.get_syntax_id().get_kind() == LuaSyntaxKind::TableFieldAssign {
            if LuaTableField::can_cast(current_node.kind().into()) {
                let table_field = LuaTableField::cast(current_node.clone())?;
                let parent = table_field.syntax().parent()?;
                let table_expr = LuaTableExpr::cast(parent)?;
                let table_type = semantic_model.infer_table_should_be(table_expr.clone())?;
                if matches!(table_type, LuaType::Ref(_) | LuaType::Generic(_)) {
                    // Not added when inside a function call
                    let is_in_call = table_expr.ancestors::<LuaCallArgList>().next().is_some();
                    return Some(!is_in_call);
                }
            }
        };
    }

    Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_multiline_type_hover_is_fenced_for_markdown() {
        let rendered = format_type_label_hover(
            HoverTypeLabel::Plain,
            "Entity {\n    IsValid: function,\n}".to_string(),
        );

        assert_eq!(rendered, "```lua\nEntity {\n    IsValid: function,\n}\n```");
    }
}
