use glua_parser::{
    LuaAssignStat, LuaAst, LuaAstNode, LuaAstToken, LuaBlock, LuaClosureExpr,
    LuaDocDescriptionOwner, LuaDocOpType, LuaDocTag, LuaDocTagAs, LuaDocTagCast, LuaDocTagModule,
    LuaDocTagOther, LuaDocTagOutparam, LuaDocTagOverload, LuaDocTagParam, LuaDocTagReturn,
    LuaDocTagReturnCast, LuaDocTagSchema, LuaDocTagSee, LuaDocTagType, LuaDocTypeFlag, LuaExpr,
    LuaFuncStat, LuaIndexExpr, LuaIndexKey, LuaLocalName, LuaNameExpr, LuaTokenKind, LuaVarExpr,
};
use std::sync::Arc;

use super::{
    DocAnalyzer, apply_nullable_doc_default, convert_doc_default_value,
    infer_type::infer_type,
    preprocess_description,
    tags::{declared_value, documents_function_alias, find_owner_closure, get_owner_id_or_report},
};
use crate::{
    AnalyzeError, AsyncState, DiagnosticCode, LuaAttributeUse, LuaFunctionType, VariadicType,
    compilation::analyzer::doc::{
        attribute_tags::{find_attach_attribute, infer_attribute_uses},
        tags::{find_owner_closure_or_report, get_owner_id, report_orphan_tag},
    },
};
use crate::{
    InFiled, JsonSchemaFile, LuaCallArgRole, LuaCastOp, LuaOperatorMetaMethod, LuaSignatureCast,
    LuaTypeCache, LuaTypeOwner, OVERLOAD_CALL_ARG_ATTRIBUTE, OperatorFunction, ReturnTypeKind,
    SignatureReturnStatus,
    compilation::analyzer::common::{TypeCacheWriteMode, bind_type, write_type_cache},
    db_index::{
        AccessorFuncAnnotation, AccessorOwner, AccessorPrefix, AccessorTemplate, LuaDeclId,
        LuaDocParamInfo, LuaDocReturnInfo, LuaInstanceType, LuaMemberId, LuaOperator,
        LuaOutParamInfo, LuaOutParamRoot, LuaSemanticDeclId, LuaSignatureId, LuaType,
    },
};

pub fn analyze_type(analyzer: &mut DocAnalyzer, tag: LuaDocTagType) -> Option<()> {
    let description = tag
        .get_description()
        .map(|des| preprocess_description(&des.get_description_text(), None));

    let type_kind = get_return_type_kind(tag.get_type_flag());

    let mut type_list = Vec::new();
    for lua_doc_type in tag.get_type_list() {
        let mut type_ref = infer_type(analyzer, lua_doc_type);
        match type_kind {
            ReturnTypeKind::Instance => {
                let range = InFiled::new(analyzer.file_id, tag.syntax().text_range());
                type_ref = LuaType::Instance(LuaInstanceType::new(type_ref, range).into());
            }
            ReturnTypeKind::Definition => {
                if let LuaType::Ref(ref_id) = type_ref {
                    type_ref = LuaType::Def(ref_id);
                }
            }
            ReturnTypeKind::Reference => {}
        }
        type_list.push(type_ref);
    }

    bind_type_to_owner(analyzer, &tag, &type_list, description);
    Some(())
}

fn bind_type_to_owner(
    analyzer: &mut DocAnalyzer,
    tag: &impl LuaAstNode,
    type_list: &[LuaType],
    description: Option<String>,
) -> Option<()> {
    let Some(owner) = analyzer.comment.get_owner() else {
        report_orphan_tag(analyzer, tag);
        return None;
    };
    match owner {
        LuaAst::LuaAssignStat(assign_stat) => {
            let (vars, _) = assign_stat.get_var_and_expr_list();
            let min_len = vars.len().min(type_list.len());
            for i in 0..min_len {
                let var_expr = vars.get(i)?;
                let type_ref = type_list.get(i)?;
                match var_expr {
                    LuaVarExpr::NameExpr(name_expr) => {
                        let name_token = name_expr.get_name_token()?;
                        let position = name_token.get_position();
                        let file_id = analyzer.file_id;
                        let decl_id = LuaDeclId::new(file_id, position);
                        write_type_cache(
                            analyzer.db,
                            decl_id.into(),
                            LuaTypeCache::DocType(type_ref.clone()),
                            TypeCacheWriteMode::InsertOnly,
                        );

                        if let Some(ref desc) = description
                            && !desc.is_empty()
                        {
                            analyzer.db.get_property_index_mut().add_description(
                                analyzer.file_id,
                                LuaSemanticDeclId::LuaDecl(decl_id),
                                desc.clone(),
                            );
                        }
                    }
                    LuaVarExpr::IndexExpr(index_expr) => {
                        let member_id =
                            LuaMemberId::new(index_expr.get_syntax_id(), analyzer.file_id);
                        write_type_cache(
                            analyzer.db,
                            member_id.into(),
                            LuaTypeCache::DocType(type_ref.clone()),
                            TypeCacheWriteMode::InsertOnly,
                        );

                        if let Some(ref desc) = description
                            && !desc.is_empty()
                        {
                            analyzer.db.get_property_index_mut().add_description(
                                analyzer.file_id,
                                LuaSemanticDeclId::Member(member_id),
                                desc.clone(),
                            );
                        }
                    }
                }
            }
        }
        LuaAst::LuaLocalStat(local_assign_stat) => {
            let local_list: Vec<LuaLocalName> = local_assign_stat.get_local_name_list().collect();
            let min_len = local_list.len().min(type_list.len());
            for i in 0..min_len {
                let local_name = local_list.get(i)?;
                let type_ref = type_list.get(i)?;
                let name_token = local_name.get_name_token()?;
                let position = name_token.get_position();
                let file_id = analyzer.file_id;
                let decl_id = LuaDeclId::new(file_id, position);

                write_type_cache(
                    analyzer.db,
                    decl_id.into(),
                    LuaTypeCache::DocType(type_ref.clone()),
                    TypeCacheWriteMode::InsertOnly,
                );

                if let Some(ref desc) = description
                    && !desc.is_empty()
                {
                    analyzer.db.get_property_index_mut().add_description(
                        analyzer.file_id,
                        LuaSemanticDeclId::LuaDecl(decl_id),
                        desc.clone(),
                    );
                }
            }
        }
        LuaAst::LuaTableField(table_field) => {
            if let Some(first_type) = type_list.first() {
                let member_id = LuaMemberId::new(table_field.get_syntax_id(), analyzer.file_id);

                write_type_cache(
                    analyzer.db,
                    member_id.into(),
                    LuaTypeCache::DocType(first_type.clone()),
                    TypeCacheWriteMode::InsertOnly,
                );

                if let Some(ref desc) = description
                    && !desc.is_empty()
                {
                    analyzer.db.get_property_index_mut().add_description(
                        analyzer.file_id,
                        LuaSemanticDeclId::Member(member_id),
                        desc.clone(),
                    );
                }
            }
        }
        LuaAst::LuaReturnStat(return_stat) => {
            if let Some(first_type) = type_list.first() {
                let file_id = analyzer.file_id;
                let syntax_id = return_stat.get_syntax_id();
                let in_file_syntax_id = InFiled::new(file_id, syntax_id);
                write_type_cache(
                    analyzer.db,
                    in_file_syntax_id.into(),
                    LuaTypeCache::DocType(first_type.clone()),
                    TypeCacheWriteMode::InsertOnly,
                );
            }
        }
        _ => {
            report_orphan_tag(analyzer, tag);
        }
    }

    Some(())
}

pub fn analyze_param(analyzer: &mut DocAnalyzer, tag: LuaDocTagParam) -> Option<()> {
    let name = if let Some(name) = tag.get_name_token() {
        name.get_name_text().to_string()
    } else if tag.is_vararg() {
        "...".to_string()
    } else {
        return None;
    };

    let nullable = tag.is_nullable();
    let type_ref = infer_type(analyzer, tag.get_type()?);
    let default_value = tag.get_default_value().map(convert_doc_default_value);
    let type_ref = apply_nullable_doc_default(analyzer, type_ref, nullable, default_value.as_ref());

    let description = tag
        .get_description()
        .map(|des| preprocess_description(&des.get_description_text(), None));

    // bind type ref to signature and param
    if let Some(closure) = find_owner_closure(analyzer) {
        let id = LuaSignatureId::from_closure(analyzer.file_id, &closure);
        let attributes =
            find_attach_attribute(LuaAst::LuaDocTagParam(tag)).and_then(|tag_attribute_uses| {
                let result: Vec<LuaAttributeUse> = tag_attribute_uses
                    .into_iter()
                    .filter_map(|tag_use| infer_attribute_uses(analyzer, tag_use))
                    .flatten()
                    .collect();
                (!result.is_empty()).then_some(result)
            });

        let signature = analyzer.db.get_signature_index_mut().get_or_create(id);
        let param_info = LuaDocParamInfo {
            name: name.clone(),
            type_ref: type_ref.clone(),
            default_value,
            nullable,
            description,
            attributes,
        };

        let idx = signature.find_param_idx(&name)?;

        signature.param_docs.insert(idx, param_info);
        if let Some(param_token) = closure
            .get_params_list()
            .into_iter()
            .flat_map(|params| params.get_params())
            .filter_map(|param| param.get_name_token())
            .find(|token| token.get_name_text() == name)
        {
            write_type_cache(
                analyzer.db,
                LuaDeclId::new(analyzer.file_id, param_token.get_position()).into(),
                LuaTypeCache::DocType(type_ref),
                TypeCacheWriteMode::ForceOverwrite,
            );
        }
    } else if let Some(LuaAst::LuaForRangeStat(for_range)) = analyzer.comment.get_owner() {
        // `for in` supports the @param syntax
        for it_name_token in for_range.get_var_name_list() {
            let it_name = it_name_token.get_name_text();
            if it_name == name {
                let decl_id = LuaDeclId::new(analyzer.file_id, it_name_token.get_position());

                write_type_cache(
                    analyzer.db,
                    decl_id.into(),
                    LuaTypeCache::DocType(type_ref),
                    TypeCacheWriteMode::InsertOnly,
                );
                break;
            }
        }
    } else if !documents_function_alias(analyzer) {
        report_orphan_tag(analyzer, &tag);
    }

    Some(())
}

/// Types `name = other_function` from the `@param` and `@return` above it, as
/// there is no signature here to hold them.
pub fn analyze_function_alias(analyzer: &mut DocAnalyzer) -> Option<()> {
    let tags: Vec<LuaDocTag> = analyzer.comment.get_doc_tags().collect();
    if !tags
        .iter()
        .any(|tag| matches!(tag, LuaDocTag::Param(_) | LuaDocTag::Return(_)))
        || !documents_function_alias(analyzer)
        || find_owner_closure(analyzer).is_some()
    {
        return None;
    }

    let mut params = Vec::new();
    let mut optional_params = Vec::new();
    let mut returns = Vec::new();
    let mut is_variadic = false;
    for tag in tags {
        match tag {
            LuaDocTag::Param(param) => {
                let name = match param.get_name_token() {
                    Some(name) => name.get_name_text().to_string(),
                    None if param.is_vararg() => "...".to_string(),
                    None => continue,
                };
                let type_ref = infer_type(analyzer, param.get_type()?);
                is_variadic |= name == "...";
                optional_params.push(param.is_nullable() || param.get_default_value().is_some());
                params.push((name, Some(type_ref)));
            }
            LuaDocTag::Return(return_tag) => {
                for (doc_type, _, _) in return_tag.get_info_list_with_default() {
                    returns.push(infer_type(analyzer, doc_type));
                }
            }
            _ => {}
        }
    }

    // Undocumented parameters stay unchecked rather than becoming none.
    if params.is_empty() {
        params.push(("...".to_string(), Some(LuaType::Any)));
        optional_params.push(true);
        is_variadic = true;
    }
    let return_type = match returns.len() {
        0 => LuaType::Unknown,
        1 => returns.swap_remove(0),
        _ => LuaType::Variadic(VariadicType::Multi(returns).into()),
    };
    let func = LuaFunctionType::new(AsyncState::None, false, is_variadic, params, return_type)
        .with_optional_params(optional_params);

    let type_cache = LuaTypeCache::DocType(LuaType::DocFunction(func.into()));
    match get_owner_id(analyzer, None, false)? {
        LuaSemanticDeclId::LuaDecl(decl_id) => write_type_cache(
            analyzer.db,
            decl_id.into(),
            type_cache,
            TypeCacheWriteMode::InsertOnly,
        ),
        LuaSemanticDeclId::Member(member_id) => write_type_cache(
            analyzer.db,
            member_id.into(),
            type_cache,
            TypeCacheWriteMode::InsertOnly,
        ),
        _ => return None,
    };

    Some(())
}

pub fn analyze_outparam(analyzer: &mut DocAnalyzer, tag: LuaDocTagOutparam) -> Option<()> {
    let path = tag.get_path()?;
    let mut path_segments = path
        .split('.')
        .filter(|segment| !segment.is_empty())
        .map(ToString::to_string);
    let Some(param_name) = path_segments.next() else {
        report_invalid_outparam(
            analyzer,
            &tag,
            "outparam path must start with a parameter name",
        );
        return None;
    };
    let field_path = path_segments.collect::<Vec<_>>();

    let type_ref = tag
        .get_type()
        .map(|lua_doc_type| infer_type(analyzer, lua_doc_type))?;
    let closure = find_owner_closure_or_report(analyzer, &tag)?;
    let signature_id = LuaSignatureId::from_closure(analyzer.file_id, &closure);
    let signature = analyzer
        .db
        .get_signature_index_mut()
        .get_or_create(signature_id);
    let root = if param_name == "self" && signature.is_colon_define {
        LuaOutParamRoot::SelfReceiver
    } else {
        let Some(param_idx) = signature.find_param_idx(&param_name) else {
            report_invalid_outparam(
                analyzer,
                &tag,
                format!("outparam root `{param_name}` does not match any parameter"),
            );
            return None;
        };
        LuaOutParamRoot::Param(param_idx)
    };

    signature.upsert_out_param(LuaOutParamInfo {
        root: root.clone(),
        field_path,
        type_ref,
    });
    if matches!(root, LuaOutParamRoot::SelfReceiver)
        && let Some(member_name) = receiver_member_name_for_closure(&closure)
    {
        analyzer
            .db
            .get_signature_index_mut()
            .add_receiver_out_param_member_name(analyzer.file_id, member_name);
    }
    Some(())
}

fn receiver_member_name_for_closure(closure: &LuaClosureExpr) -> Option<String> {
    if let Some(func_stat) = closure.get_parent::<LuaFuncStat>() {
        let Some(LuaVarExpr::IndexExpr(index_expr)) = func_stat.get_func_name() else {
            return None;
        };
        return static_member_name(&index_expr);
    }

    let assign_stat = closure.get_parent::<LuaAssignStat>()?;
    let (vars, value_exprs) = assign_stat.get_var_and_expr_list();
    let value_idx = value_exprs
        .iter()
        .position(|expr| expr.get_position() == closure.get_position())?;
    let Some(LuaVarExpr::IndexExpr(index_expr)) = vars.get(value_idx) else {
        return None;
    };
    static_member_name(index_expr)
}

fn static_member_name(index_expr: &LuaIndexExpr) -> Option<String> {
    match index_expr.get_index_key()? {
        LuaIndexKey::Name(name) => Some(name.get_name_text().to_string()),
        LuaIndexKey::String(name) => Some(name.get_value().to_string()),
        _ => None,
    }
}

fn report_invalid_outparam(
    analyzer: &mut DocAnalyzer,
    tag: &LuaDocTagOutparam,
    message: impl Into<String>,
) {
    analyzer.db.get_diagnostic_index_mut().add_diagnostic(
        analyzer.file_id,
        AnalyzeError {
            kind: DiagnosticCode::AnnotationUsageError,
            message: message.into(),
            range: tag.get_range(),
        },
    );
}

fn get_return_type_kind(flag: Option<LuaDocTypeFlag>) -> ReturnTypeKind {
    if let Some(flag) = flag {
        for token in flag.get_attrib_tokens() {
            match token.get_name_text() {
                "instance" => return ReturnTypeKind::Instance,
                "definition" => return ReturnTypeKind::Definition,
                _ => {}
            }
        }
    }
    ReturnTypeKind::Reference
}

pub fn analyze_return(analyzer: &mut DocAnalyzer, tag: LuaDocTagReturn) -> Option<()> {
    let description = tag
        .get_description()
        .map(|des| preprocess_description(&des.get_description_text(), None));

    let return_kind = get_return_type_kind(tag.get_type_flag());

    if let Some(closure) = find_owner_closure_or_report(analyzer, &tag) {
        let signature_id = LuaSignatureId::from_closure(analyzer.file_id, &closure);
        let returns = tag.get_info_list_with_default();
        for (doc_type, name_token, default) in returns {
            let name = name_token.map(|name| name.get_name_text().to_string());

            let default_value = default.map(convert_doc_default_value);
            let inferred_type = infer_type(analyzer, doc_type);
            let mut type_ref =
                apply_nullable_doc_default(analyzer, inferred_type, false, default_value.as_ref());
            match return_kind {
                ReturnTypeKind::Instance => {
                    let range = InFiled::new(analyzer.file_id, tag.syntax().text_range());
                    type_ref = LuaType::Instance(LuaInstanceType::new(type_ref, range).into());
                }
                ReturnTypeKind::Definition => {
                    if let LuaType::Ref(ref_id) = type_ref {
                        type_ref = LuaType::Def(ref_id);
                    }
                }
                ReturnTypeKind::Reference => {}
            }
            let return_info = LuaDocReturnInfo {
                name,
                type_ref,
                default_value,
                description: description.clone(),
                attributes: None,
                return_kind,
            };

            let signature = analyzer
                .db
                .get_signature_index_mut()
                .get_or_create(signature_id);
            signature.return_docs.push(return_info);
            signature.resolve_return = SignatureReturnStatus::DocResolve;
        }
    }
    Some(())
}

/// Resolves one cast operation, binding its doc type's type as for any doc type.
fn resolve_cast_op(analyzer: &mut DocAnalyzer, op_type: &LuaDocOpType) -> LuaCastOp {
    let typ = op_type.get_type().map(|node_type| {
        let typ = infer_type(analyzer, node_type.clone());
        let type_owner =
            LuaTypeOwner::SyntaxId(InFiled::new(analyzer.file_id, node_type.get_syntax_id()));
        bind_type(analyzer.db, type_owner, LuaTypeCache::DocType(typ.clone()));
        typ
    });
    LuaCastOp::new(op_type, typ)
}

pub fn analyze_return_cast(analyzer: &mut DocAnalyzer, tag: LuaDocTagReturnCast) -> Option<()> {
    if let Some(LuaSemanticDeclId::Signature(signature_id)) = get_owner_id(analyzer, None, false) {
        let name_token = tag.get_name_token()?;
        let name = name_token.get_name_text();

        let mut ops = tag
            .get_op_types()
            .map(|op_type| resolve_cast_op(analyzer, &op_type));
        let cast = ops.next()?;
        let fallback_cast = ops.next();
        analyzer
            .db
            .get_signature_index_mut()
            .get_or_create(signature_id)
            .return_cast = Some(Box::new(LuaSignatureCast {
            name: name.to_string(),
            cast,
            fallback_cast,
        }));
    } else {
        report_orphan_tag(analyzer, &tag);
    }

    Some(())
}

pub fn analyze_overload(analyzer: &mut DocAnalyzer, tag: LuaDocTagOverload) -> Option<()> {
    if let Some(decl_id) = analyzer.current_type_id.clone() {
        let type_ref = infer_type(analyzer, tag.get_type()?);
        if let LuaType::DocFunction(func) = type_ref {
            let operator = LuaOperator::new(
                decl_id.clone().into(),
                LuaOperatorMetaMethod::Call,
                analyzer.file_id,
                tag.get_range(),
                OperatorFunction::Func(func.clone()),
            );
            analyzer.db.add_operator(operator);
        }
    } else if !matches!(declared_value(analyzer), Some(LuaExpr::TableExpr(_)))
        && let Some(closure) = find_owner_closure_or_report(analyzer, &tag)
    {
        let type_ref = infer_type(analyzer, tag.get_type()?);
        if let LuaType::DocFunction(func) = type_ref {
            let func = if let Some(call_arg_roles) = overload_call_arg_roles(analyzer, &tag)
                && !call_arg_roles.is_empty()
            {
                Arc::new(func.as_ref().clone().with_call_arg_roles(call_arg_roles))
            } else {
                func
            };
            let id = LuaSignatureId::from_closure(analyzer.file_id, &closure);
            let signature = analyzer.db.get_signature_index_mut().get_or_create(id);
            signature.push_overload(func);
        }
    }
    Some(())
}

fn overload_call_arg_roles(
    analyzer: &mut DocAnalyzer,
    tag: &LuaDocTagOverload,
) -> Option<Vec<LuaCallArgRole>> {
    let mut roles = Vec::new();
    let attributes = find_attach_attribute(LuaAst::LuaDocTagOverload(tag.clone()))?;
    for tag_use in attributes {
        for attribute_use in infer_attribute_uses(analyzer, tag_use)? {
            let attribute_name = attribute_use.id.get_name();
            let field_path = match attribute_name {
                OVERLOAD_CALL_ARG_ATTRIBUTE => Vec::new(),
                crate::db_index::OVERLOAD_CALL_ARG_FIELD_ATTRIBUTE => {
                    let Some(field_path) = attribute_field_path_param(&attribute_use, "field_path")
                    else {
                        continue;
                    };
                    field_path
                }
                _ => continue,
            };
            let Some(LuaType::DocIntegerConst(param_idx) | LuaType::IntegerConst(param_idx)) =
                attribute_use.get_param_by_name("param")
            else {
                continue;
            };
            let Some(domain) = attribute_string_param(&attribute_use, "domain") else {
                continue;
            };
            let Some(role) = attribute_string_param(&attribute_use, "role") else {
                continue;
            };
            let priority = match attribute_use.get_param_by_name("priority") {
                Some(LuaType::DocIntegerConst(value) | LuaType::IntegerConst(value)) => {
                    Some(*value)
                }
                _ => None,
            };

            let Ok(param_idx) = usize::try_from(*param_idx) else {
                continue;
            };

            roles.push(LuaCallArgRole {
                param_idx,
                domain,
                role,
                field_path,
                priority,
            });
        }
    }

    Some(roles)
}

fn attribute_string_param(attribute_use: &LuaAttributeUse, name: &str) -> Option<String> {
    match attribute_use.get_param_by_name(name)? {
        LuaType::DocStringConst(value) | LuaType::StringConst(value) => Some(value.to_string()),
        _ => None,
    }
}

fn attribute_field_path_param(attribute_use: &LuaAttributeUse, name: &str) -> Option<Vec<String>> {
    let path = attribute_string_param(attribute_use, name)?;
    let field_path = path
        .split('.')
        .filter(|segment| !segment.is_empty())
        .map(ToString::to_string)
        .collect::<Vec<_>>();
    (!field_path.is_empty()).then_some(field_path)
}

pub fn analyze_module(analyzer: &mut DocAnalyzer, tag: LuaDocTagModule) -> Option<()> {
    let module_path = tag.get_module_path()?;
    let module_info = analyzer
        .db
        .get_module_index()
        .find_module_for_file(&module_path, analyzer.file_id)?;
    let module_file_id = module_info.file_id;
    let owner_id = get_owner_id(analyzer, None, true).or_else(|| {
        report_orphan_tag(analyzer, &tag);
        None
    })?;
    let module_ref = LuaType::ModuleRef(module_file_id);
    match &owner_id {
        LuaSemanticDeclId::LuaDecl(decl_id) => {
            write_type_cache(
                analyzer.db,
                (*decl_id).into(),
                LuaTypeCache::DocType(module_ref),
                TypeCacheWriteMode::InsertOnly,
            );
        }
        LuaSemanticDeclId::Member(member_id) => {
            write_type_cache(
                analyzer.db,
                (*member_id).into(),
                LuaTypeCache::DocType(module_ref),
                TypeCacheWriteMode::InsertOnly,
            );
        }
        _ => {}
    }

    Some(())
}

pub fn analyze_as(analyzer: &mut DocAnalyzer, tag: LuaDocTagAs) -> Option<()> {
    let as_type = tag.get_type()?;
    let type_ref = infer_type(analyzer, as_type);
    let comment = analyzer.comment.clone();
    let mut left_token = comment.syntax().first_token()?.prev_token()?;
    if left_token.kind() == LuaTokenKind::TkWhitespace.into() {
        left_token = left_token.prev_token()?;
    }

    let mut ast_node = left_token.parent()?;
    loop {
        if LuaExpr::can_cast(ast_node.kind().into()) {
            break;
        } else if LuaBlock::can_cast(ast_node.kind().into()) {
            return None;
        }
        ast_node = ast_node.parent()?;
    }
    let expr = LuaExpr::cast(ast_node)?;

    let file_id = analyzer.file_id;
    let in_filed_syntax_id = InFiled::new(file_id, expr.get_syntax_id());
    bind_type(
        analyzer.db,
        in_filed_syntax_id.into(),
        LuaTypeCache::DocType(type_ref),
    );

    Some(())
}

pub fn analyze_cast(analyzer: &mut DocAnalyzer, tag: LuaDocTagCast) -> Option<()> {
    for op in tag.get_op_types() {
        if let Some(doc_type) = op.get_type() {
            let typ = infer_type(analyzer, doc_type.clone());
            let type_owner =
                LuaTypeOwner::SyntaxId(InFiled::new(analyzer.file_id, doc_type.get_syntax_id()));
            write_type_cache(
                analyzer.db,
                type_owner,
                LuaTypeCache::DocType(typ),
                TypeCacheWriteMode::InsertOnly,
            );
        }
    }
    Some(())
}

pub fn analyze_see(analyzer: &mut DocAnalyzer, tag: LuaDocTagSee) -> Option<()> {
    let owner = get_owner_id_or_report(analyzer, &tag)?;
    let content = tag.get_see_content()?;
    let text = content.get_text();
    let descriptions = tag
        .get_description()
        .map(|description| description.get_description_text());

    analyzer.db.get_property_index_mut().add_see(
        analyzer.file_id,
        owner,
        text.to_string(),
        descriptions,
    );

    Some(())
}

pub fn analyze_other(analyzer: &mut DocAnalyzer, other: LuaDocTagOther) -> Option<()> {
    let owner = get_owner_id(analyzer, None, false)?;
    let tag_name = other.get_tag_name()?;
    let description = if let Some(des) = other.get_description() {
        preprocess_description(&des.get_description_text(), None)
    } else {
        "".to_string()
    };

    if tag_name == "accessorfunc"
        && let Some(owner_ast) = analyzer.comment.get_owner()
        && let Some(name) = extract_func_name_from_ast(&owner_ast)
    {
        let name_param_index = parse_accessorfunc_param_index(&description);
        let closure = match &owner_ast {
            LuaAst::LuaFuncStat(func) => func.get_closure(),
            LuaAst::LuaLocalFuncStat(func) => func.get_closure(),
            _ => None,
        };
        let file_order_key = analyzer.db.get_vfs().file_order_key(&analyzer.file_id);
        analyzer.db.get_accessor_func_index_mut().register(
            name.into(),
            AccessorFuncAnnotation {
                name_param_index,
                file_id: analyzer.file_id,
                accessors: AccessorTemplate::receiver_get_set_pair(),
                signature_id: closure
                    .map(|closure| LuaSignatureId::from_closure(analyzer.file_id, &closure)),
                inferred: false,
            },
            file_order_key,
        );
    }

    analyzer
        .db
        .get_property_index_mut()
        .add_other(analyzer.file_id, owner, tag_name, description);

    Some(())
}

fn extract_func_name_from_ast(ast: &LuaAst) -> Option<String> {
    match ast {
        LuaAst::LuaFuncStat(func) => {
            let var_expr = func.get_func_name()?;
            match var_expr {
                LuaVarExpr::IndexExpr(index_expr) => match index_expr.get_index_key()? {
                    LuaIndexKey::Name(name) => Some(name.get_name_text().to_string()),
                    LuaIndexKey::String(string_token) => Some(string_token.get_value()),
                    _ => None,
                },
                LuaVarExpr::NameExpr(name_expr) => name_expr.get_name_text().map(Into::into),
            }
        }
        LuaAst::LuaLocalFuncStat(local_func) => local_func
            .get_local_name()?
            .get_name_token()
            .map(|token| token.get_name_text().to_string()),
        _ => None,
    }
}

/// The prefixes a generator's own literals may put before an accessor's name.
const ACCESSOR_PREFIXES: [&str; 4] = ["Get", "Set", "Is", "Has"];

/// The file whose generators are being read.
struct GeneratorScan<'a> {
    db: &'a crate::DbIndex,
    file_id: crate::FileId,
}

/// A function of a file that may make accessors from a name it is given.
struct GeneratorCandidate {
    name: String,
    closure: LuaClosureExpr,
    is_method: bool,
    /// Where the name that holds the function is declared: a local function's name, or
    /// the plain global name of `function Name()`.
    decl_position: Option<rowan::TextSize>,
}

/// The accessors a function makes, each with the parameter it is named after.
type AccessorPairs = std::collections::BTreeSet<(usize, AccessorTemplate)>;

/// Registers each function of `root` that makes methods on a table from a name,
/// `tbl["Get" .. name] = function ... end`, as an accessor generator, as
/// `@accessorfunc` marks one, together with each function that passes its name on
/// to one of them.
pub(crate) fn register_inferred_accessor_generators(
    scan_db: &mut crate::DbIndex,
    file_id: crate::FileId,
    root: &glua_parser::LuaChunk,
) {
    let db = &*scan_db;
    let candidates = root
        .syntax()
        .descendants_matching(|kind| {
            matches!(
                kind,
                glua_parser::LuaKind::Syntax(
                    glua_parser::LuaSyntaxKind::FuncStat
                        | glua_parser::LuaSyntaxKind::LocalFuncStat
                )
            )
        })
        .filter_map(|node| LuaAst::cast(node).and_then(|ast| generator_candidate(&ast)))
        .collect::<Vec<_>>();
    if candidates.is_empty() {
        return;
    }
    let scan = GeneratorScan { db, file_id };
    // Forwarding only adds pairs, of which a file's functions can name finitely many,
    // so this reaches the least fixed point whatever order the functions come in.
    let mut made = candidates
        .iter()
        .map(|candidate| direct_accessor_pairs(&scan, candidate))
        .collect::<Vec<_>>();
    if made.iter().all(|pairs| pairs.is_empty()) {
        return;
    }
    loop {
        let mut changed = false;
        for index in 0..candidates.len() {
            let forwarded = forwarded_accessor_pairs(&scan, &candidates, &made, &candidates[index]);
            for pair in forwarded {
                changed |= made[index].insert(pair);
            }
        }
        if !changed {
            break;
        }
    }
    for (candidate, pairs) in candidates.iter().zip(made) {
        // One name argument describes a generator only when every accessor is named
        // after the same parameter.
        let mut name_params = pairs.iter().map(|(name_param, _)| *name_param);
        let Some(name_param_index) = name_params.next() else {
            continue;
        };
        if name_params.any(|name_param| name_param != name_param_index) {
            continue;
        }
        let file_order_key = scan_db.get_vfs().file_order_key(&file_id);
        scan_db.get_accessor_func_index_mut().register(
            candidate.name.as_str().into(),
            AccessorFuncAnnotation {
                name_param_index,
                file_id,
                accessors: pairs.into_iter().map(|(_, template)| template).collect(),
                signature_id: Some(LuaSignatureId::from_closure(file_id, &candidate.closure)),
                inferred: true,
            },
            file_order_key,
        );
    }
}

fn generator_candidate(ast: &LuaAst) -> Option<GeneratorCandidate> {
    let (closure, is_method, decl_position) = match ast {
        LuaAst::LuaFuncStat(func) => (
            func.get_closure()?,
            matches!(func.get_func_name(), Some(LuaVarExpr::IndexExpr(index))
                if index.get_index_token().is_some_and(|token| token.is_colon())),
            match func.get_func_name() {
                Some(LuaVarExpr::NameExpr(name)) => Some(name.get_position()),
                _ => None,
            },
        ),
        LuaAst::LuaLocalFuncStat(func) => (
            func.get_closure()?,
            false,
            Some(func.get_local_name()?.get_position()),
        ),
        _ => return None,
    };
    Some(GeneratorCandidate {
        name: extract_func_name_from_ast(ast)?,
        closure,
        is_method,
        decl_position,
    })
}

/// The accessors a function makes by assigning a function to `owner[prefix .. name]`,
/// through locals, where the owner is `self` for a method, the first parameter
/// otherwise, or a local holding a call that names a class.
fn direct_accessor_pairs(scan: &GeneratorScan, candidate: &GeneratorCandidate) -> AccessorPairs {
    let mut pairs = AccessorPairs::new();
    for assign in candidate.closure.descendants::<LuaAssignStat>() {
        if !in_own_body(assign.syntax(), &candidate.closure) {
            continue;
        }
        let (vars, values) = assign.get_var_and_expr_list();
        for (var, value) in vars.iter().zip(values.iter()) {
            let (LuaVarExpr::IndexExpr(index), LuaExpr::ClosureExpr(_)) = (var, value) else {
                continue;
            };
            let Some(LuaExpr::NameExpr(owner_expr)) = index.get_prefix_expr() else {
                continue;
            };
            let Some(owner) = accessor_owner(scan, candidate, &owner_expr) else {
                continue;
            };
            let Some(LuaIndexKey::Expr(key)) = index.get_index_key() else {
                continue;
            };
            let Some((prefix, name, capitalized)) = accessor_key(scan, candidate, key) else {
                continue;
            };
            pairs.extend(accessor_pair(candidate, owner, prefix, name, capitalized));
        }
    }
    pairs
}

/// The accessors a function makes by passing one of its parameters as the name to a
/// function of `candidates` that makes the accessors `made` holds for it.
fn forwarded_accessor_pairs(
    scan: &GeneratorScan,
    candidates: &[GeneratorCandidate],
    made: &[AccessorPairs],
    candidate: &GeneratorCandidate,
) -> AccessorPairs {
    let mut pairs = AccessorPairs::new();
    for call in candidate.closure.descendants::<glua_parser::LuaCallExpr>() {
        if !in_own_body(call.syntax(), &candidate.closure) {
            continue;
        }
        let Some(LuaExpr::NameExpr(callee)) = call.get_prefix_expr() else {
            continue;
        };
        let Some(callee_name) = callee.get_name_text() else {
            continue;
        };
        // The callee is the function a local name declares, or the global one when
        // no local binds the name.
        let callee_decl = match read_decl(scan, &callee) {
            Some((decl_id, decl)) if !decl.is_global() => {
                if !never_reassigned(scan, decl_id) {
                    continue;
                }
                Some(decl_id)
            }
            _ => {
                let Some([decl_id]) = scan
                    .db
                    .get_global_index()
                    .get_global_decl_ids(&callee_name)
                    .map(Vec::as_slice)
                else {
                    continue;
                };
                if !never_reassigned(scan, *decl_id) {
                    continue;
                }
                Some(*decl_id)
            }
        };
        let Some(callee_pairs) = candidates
            .iter()
            .position(|other| {
                callee_decl.is_some_and(|decl_id| {
                    decl_id.file_id == scan.file_id && other.decl_position == Some(decl_id.position)
                })
            })
            .map(|callee_index| &made[callee_index])
        else {
            continue;
        };
        let args = call
            .get_args_list()
            .map(|args| args.get_args().collect::<Vec<_>>())
            .unwrap_or_default();
        for (callee_name_param, template) in callee_pairs {
            let Some(name) = args
                .get(*callee_name_param)
                .and_then(|arg| passed_param(scan, candidate, arg))
            else {
                continue;
            };
            let owner = match &template.owner {
                AccessorOwner::Receiver => {
                    let Some(LuaExpr::NameExpr(receiver)) = args.first() else {
                        continue;
                    };
                    let Some(owner) = accessor_owner(scan, candidate, receiver) else {
                        continue;
                    };
                    owner
                }
                named_class => named_class.clone(),
            };
            let prefix = match &template.prefix {
                AccessorPrefix::Literal(prefix) => AccessorPrefix::Literal(prefix.clone()),
                AccessorPrefix::ParamOr(index, default) => match args.get(*index) {
                    None => AccessorPrefix::Literal(default.clone()),
                    Some(arg) if crate::compilation::analyzer::is_falsy_literal_expr(arg) => {
                        AccessorPrefix::Literal(default.clone())
                    }
                    Some(arg) => {
                        if let Some(param) = passed_param(scan, candidate, arg) {
                            AccessorPrefix::ParamOr(param, default.clone())
                        } else if let Some(prefix) = string_literal(arg) {
                            AccessorPrefix::Literal(prefix.into())
                        } else {
                            continue;
                        }
                    }
                },
            };
            pairs.extend(accessor_pair(
                candidate,
                owner,
                prefix,
                name,
                template.capitalized,
            ));
        }
    }
    pairs
}

/// The accessor named after parameter `name`; none when the owner is the receiver a
/// plain function takes first, which cannot also be the name.
fn accessor_pair(
    candidate: &GeneratorCandidate,
    owner: AccessorOwner,
    prefix: AccessorPrefix,
    name: usize,
    capitalized: bool,
) -> Option<(usize, AccessorTemplate)> {
    (owner != AccessorOwner::Receiver || candidate.is_method || name != 0).then_some((
        name,
        AccessorTemplate {
            owner,
            prefix,
            capitalized,
        },
    ))
}

fn accessor_owner(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    owner: &LuaNameExpr,
) -> Option<AccessorOwner> {
    let (decl_id, decl) = read_decl(scan, owner)?;
    match &decl.extra {
        crate::LuaDeclExtra::ImplicitSelf { .. }
            if candidate.is_method && never_reassigned(scan, decl_id) =>
        {
            return Some(AccessorOwner::Receiver);
        }
        crate::LuaDeclExtra::Param { idx: 0, .. }
            if !candidate.is_method
                && passed_param_decl(scan, candidate, decl_id, decl).is_some() =>
        {
            return Some(AccessorOwner::Receiver);
        }
        crate::LuaDeclExtra::Local { .. } => {
            if let Some(table) = closed_over_table(scan, candidate, decl_id, decl) {
                return Some(AccessorOwner::Table(table));
            }
        }
        _ => {}
    }
    let LuaExpr::CallExpr(call) = local_value(scan, candidate, owner)? else {
        return None;
    };
    let Some(LuaExpr::NameExpr(callee)) = call.get_prefix_expr() else {
        return None;
    };
    if read_decl(scan, &callee).is_some_and(|(_, decl)| !decl.is_global()) {
        return None;
    }
    let class_name = string_literal(&call.get_args_list()?.get_args().next()?)?;
    Some(AccessorOwner::NamedClass {
        callee: callee.get_name_text()?,
        class_name: class_name.into(),
    })
}

/// The table literal a never reassigned local declared outside `candidate` holds.
fn closed_over_table(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    decl_id: LuaDeclId,
    decl: &crate::LuaDecl,
) -> Option<crate::InFiled<rowan::TextRange>> {
    if !never_reassigned(scan, decl_id) {
        return None;
    }
    let root = candidate.closure.syntax().ancestors().last()?;
    let value = LuaExpr::cast(decl.get_value_syntax_id()?.to_node_from_root(&root)?)?;
    if candidate
        .closure
        .syntax()
        .text_range()
        .contains_range(value.syntax().text_range())
    {
        return None;
    }
    crate::semantic::table_backing_range_from_expr(scan.file_id, &value)
}

/// The prefix and name parameter of an accessor key `prefix .. name`, and whether the
/// name is capitalised, read through the local the key is held in; the prefix is a
/// literal or `(param or literal)`.
fn accessor_key(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    key: LuaExpr,
) -> Option<(AccessorPrefix, usize, bool)> {
    let key = match key {
        LuaExpr::NameExpr(local) => local_value(scan, candidate, &local)?,
        key => key,
    };
    let LuaExpr::BinaryExpr(concat) = unparenthesized(key) else {
        return None;
    };
    if concat.get_op_token()?.get_op() != glua_parser::BinaryOperator::OpConcat {
        return None;
    }
    let (prefix, name) = concat.get_exprs()?;
    let (name, capitalized) = accessor_name_param(scan, candidate, &name)?;
    let accessor_prefix = |expr: &LuaExpr| {
        string_literal(expr).filter(|prefix| ACCESSOR_PREFIXES.contains(&prefix.as_str()))
    };
    let prefix = match unparenthesized(prefix) {
        LuaExpr::BinaryExpr(or)
            if or.get_op_token()?.get_op() == glua_parser::BinaryOperator::OpOr =>
        {
            let (param, default) = or.get_exprs()?;
            AccessorPrefix::ParamOr(
                passed_param(scan, candidate, &param)?,
                accessor_prefix(&default)?.into(),
            )
        }
        prefix => AccessorPrefix::Literal(accessor_prefix(&prefix)?.into()),
    };
    Some((prefix, name, capitalized))
}

/// The parameter an accessor's name is, and whether it is capitalised first, read
/// through the local the name is held in.
fn accessor_name_param(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    name: &LuaExpr,
) -> Option<(usize, bool)> {
    if let Some(param) = passed_param(scan, candidate, name) {
        return Some((param, false));
    }
    let name = match name {
        LuaExpr::NameExpr(local) => local_value(scan, candidate, local)?,
        name => name.clone(),
    };
    capitalized_param(scan, candidate, name).map(|param| (param, true))
}

/// The parameter `expr` capitalises, as `p:sub(1, 1):upper() .. p:sub(2)` does, or
/// the same through `string.upper` and `string.sub`.
fn capitalized_param(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    expr: LuaExpr,
) -> Option<usize> {
    let LuaExpr::BinaryExpr(concat) = unparenthesized(expr) else {
        return None;
    };
    if concat.get_op_token()?.get_op() != glua_parser::BinaryOperator::OpConcat {
        return None;
    }
    let (first, rest) = concat.get_exprs()?;
    let (upper_subject, upper_args) = string_call(scan, first, "upper")?;
    let (first_subject, first_args) = string_call(scan, upper_subject, "sub")?;
    let (rest_subject, rest_args) = string_call(scan, rest, "sub")?;
    if !upper_args.is_empty()
        || !int_literals(&first_args, &[1, 1])
        || !int_literals(&rest_args, &[2])
    {
        return None;
    }
    let param = passed_param(scan, candidate, &first_subject)?;
    (passed_param(scan, candidate, &rest_subject)? == param).then_some(param)
}

/// The string `expr` calls the string library's `method` on, as `s:method(...)` or
/// `string.method(s, ...)`, with the arguments after it.
fn string_call(
    scan: &GeneratorScan,
    expr: LuaExpr,
    method: &str,
) -> Option<(LuaExpr, Vec<LuaExpr>)> {
    let LuaExpr::CallExpr(call) = unparenthesized(expr) else {
        return None;
    };
    let Some(LuaExpr::IndexExpr(callee)) = call.get_prefix_expr() else {
        return None;
    };
    let Some(LuaIndexKey::Name(key)) = callee.get_index_key() else {
        return None;
    };
    if key.get_name_text() != method {
        return None;
    }
    let mut args = call.get_args_list()?.get_args().collect::<Vec<_>>();
    if call.is_colon_call() {
        return Some((callee.get_prefix_expr()?, args));
    }
    let Some(LuaExpr::NameExpr(library)) = callee.get_prefix_expr() else {
        return None;
    };
    if library.get_name_text()? != "string"
        || read_decl(scan, &library).is_some_and(|(_, decl)| !decl.is_global())
        || args.is_empty()
    {
        return None;
    }
    let subject = args.remove(0);
    Some((subject, args))
}

fn int_literals(args: &[LuaExpr], expected: &[i64]) -> bool {
    args.len() == expected.len()
        && args.iter().zip(expected).all(|(arg, expected)| {
            let LuaExpr::LiteralExpr(literal) = arg else {
                return false;
            };
            matches!(
                literal.get_literal(),
                Some(glua_parser::LuaLiteralToken::Number(number))
                    if number.get_number_value() == glua_parser::NumberResult::Int(*expected)
            )
        })
}

/// The declaration `name_expr` reads.
fn read_decl<'a>(
    scan: &GeneratorScan<'a>,
    name_expr: &LuaNameExpr,
) -> Option<(LuaDeclId, &'a crate::LuaDecl)> {
    let decl_id = scan
        .db
        .get_reference_index()
        .get_var_reference_decl(&scan.file_id, name_expr.get_range())?;
    Some((decl_id, scan.db.get_decl_index().get_decl(&decl_id)?))
}

/// Whether nothing assigns the declaration after it takes its value.
fn never_reassigned(scan: &GeneratorScan, decl_id: LuaDeclId) -> bool {
    !scan
        .db
        .get_reference_index()
        .get_decl_references(&scan.file_id, &decl_id)
        .is_some_and(|references| references.mutable)
}

/// The parameter of `candidate` that `expr` passes unchanged: one of its own that
/// nothing reassigns.
fn passed_param(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    expr: &LuaExpr,
) -> Option<usize> {
    let LuaExpr::NameExpr(name_expr) = expr else {
        return None;
    };
    let (decl_id, decl) = read_decl(scan, name_expr)?;
    passed_param_decl(scan, candidate, decl_id, decl)
}

fn passed_param_decl(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    decl_id: LuaDeclId,
    decl: &crate::LuaDecl,
) -> Option<usize> {
    let crate::LuaDeclExtra::Param {
        idx, signature_id, ..
    } = &decl.extra
    else {
        return None;
    };
    (*signature_id == LuaSignatureId::from_closure(scan.file_id, &candidate.closure)
        && never_reassigned(scan, decl_id))
    .then_some(*idx)
}

/// The value of the never reassigned local, declared in `candidate`'s own body, that
/// `name_expr` reads.
fn local_value(
    scan: &GeneratorScan,
    candidate: &GeneratorCandidate,
    name_expr: &LuaNameExpr,
) -> Option<LuaExpr> {
    let (decl_id, decl) = read_decl(scan, name_expr)?;
    if !matches!(decl.extra, crate::LuaDeclExtra::Local { .. }) || !never_reassigned(scan, decl_id)
    {
        return None;
    }
    let root = candidate.closure.syntax().ancestors().last()?;
    let value = LuaExpr::cast(decl.get_value_syntax_id()?.to_node_from_root(&root)?)?;
    in_own_body(value.syntax(), &candidate.closure).then_some(value)
}

fn in_own_body(node: &glua_parser::LuaSyntaxNode, closure: &LuaClosureExpr) -> bool {
    node.ancestors()
        .find_map(LuaClosureExpr::cast)
        .is_some_and(|enclosing| enclosing.syntax() == closure.syntax())
}

fn unparenthesized(expr: LuaExpr) -> LuaExpr {
    match expr {
        LuaExpr::ParenExpr(paren) => match paren.get_expr() {
            Some(inner) => unparenthesized(inner),
            None => LuaExpr::ParenExpr(paren),
        },
        expr => expr,
    }
}

fn string_literal(expr: &LuaExpr) -> Option<String> {
    let LuaExpr::LiteralExpr(literal) = expr else {
        return None;
    };
    match literal.get_literal()? {
        glua_parser::LuaLiteralToken::String(string) => Some(string.get_value()),
        _ => None,
    }
}

fn parse_accessorfunc_param_index(description: &str) -> usize {
    let trimmed = description.trim();
    if trimmed.is_empty() {
        return 0;
    }

    trimmed
        .parse::<usize>()
        .ok()
        .and_then(|n| n.checked_sub(1))
        .unwrap_or(0)
}

pub fn analyze_doc_tag_schema(analyzer: &mut DocAnalyzer, tag: LuaDocTagSchema) -> Option<()> {
    if analyzer.is_meta
        || !analyzer
            .db
            .get_module_index()
            .is_main_workspace_id(analyzer.workspace_id)
    {
        return Some(());
    }

    let path = tag.get_path_token()?;
    let path_str = path.get_path();
    if !path_str.ends_with(".json") {
        return Some(());
    }

    let url = match url::Url::parse(path_str) {
        Ok(url) => url,
        Err(e) => {
            log::error!("Invalid URL in @schema tag: {}, error: {}", path_str, e);
            return Some(());
        }
    };

    let schema_index = analyzer.db.get_json_schema_index_mut();
    schema_index.add_user(&url, analyzer.file_id);
    if let Some(schema_file) = schema_index.get_schema_file(&url) {
        if let JsonSchemaFile::Resolved(type_id) = schema_file {
            let types = vec![LuaType::Ref(type_id.clone())];
            bind_type_to_owner(analyzer, &tag, &types, None);
        }
    } else {
        schema_index.add_schema_file(url, JsonSchemaFile::NeedResolve);
    }

    Some(())
}
