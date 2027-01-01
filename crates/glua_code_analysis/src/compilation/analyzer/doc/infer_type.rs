use std::sync::Arc;

use glua_parser::{
    LuaAst, LuaAstNode, LuaDocAttributeType, LuaDocBinaryType, LuaDocConditionalType,
    LuaDocDescriptionOwner, LuaDocFuncType, LuaDocGenericDecl, LuaDocGenericDeclList,
    LuaDocGenericType, LuaDocIndexAccessType, LuaDocInferType, LuaDocMappedType,
    LuaDocMultiLineUnionType, LuaDocObjectFieldKey, LuaDocObjectType, LuaDocStrTplType, LuaDocType,
    LuaDocUnaryType, LuaDocVariadicType, LuaLiteralToken, LuaSyntaxKind, LuaTypeBinaryOperator,
    LuaTypeUnaryOperator, LuaVarExpr, NumberResult,
};
use rowan::TextRange;
use smol_str::SmolStr;

use crate::{
    AsyncState, DiagnosticCode, GenericParam, GenericTpl, InFiled, LuaAliasCallKind, LuaArrayLen,
    LuaArrayType, LuaAttributeType, LuaMultiLineUnion, LuaTupleStatus, LuaTypeDeclId, TypeOps,
    VariadicType, analysis_stack_exhausted,
    db_index::{
        AnalyzeError, LuaAliasCallType, LuaConditionalType, LuaFunctionType, LuaGenericType,
        LuaIndexAccessKey, LuaIntersectionType, LuaMappedType, LuaObjectType, LuaStringTplType,
        LuaTableGenericType, LuaTupleType, LuaType,
    },
};

use super::{DocAnalyzer, normalize_doc_string_const, preprocess_description};

pub fn infer_type(analyzer: &mut DocAnalyzer, node: LuaDocType) -> LuaType {
    if analysis_stack_exhausted() {
        return LuaType::Unknown;
    }
    match &node {
        LuaDocType::Name(name_type) => {
            if let Some(name) = name_type.get_name_text() {
                return infer_buildin_or_ref_type(analyzer, &name, name_type.get_range(), &node);
            }
        }
        LuaDocType::Nullable(nullable_type) => {
            if let Some(inner_type) = nullable_type.get_type() {
                let t = infer_type(analyzer, inner_type);
                if t.is_unknown() {
                    return LuaType::Unknown;
                }

                if !t.is_nullable() {
                    return TypeOps::nullable_source(analyzer.db, &t);
                }

                return t;
            }
        }
        LuaDocType::Array(array_type) => {
            if let Some(inner_type) = array_type.get_type() {
                let t = infer_type(analyzer, inner_type);
                if t.is_unknown() {
                    return LuaType::Unknown;
                }
                return LuaType::Array(LuaArrayType::new(t, LuaArrayLen::None).into());
            }
        }
        LuaDocType::Literal(literal) => {
            if let Some(literal_token) = literal.get_literal() {
                match literal_token {
                    LuaLiteralToken::String(str_token) => {
                        let value = normalize_doc_string_const(str_token.get_value());
                        return LuaType::DocStringConst(SmolStr::new(value).into());
                    }
                    LuaLiteralToken::Number(number_token) => {
                        if let NumberResult::Int(i) = number_token.get_number_value() {
                            return LuaType::DocIntegerConst(i);
                        } else {
                            return LuaType::Number;
                        }
                    }
                    LuaLiteralToken::Bool(bool_token) => {
                        return LuaType::DocBooleanConst(bool_token.is_true());
                    }
                    LuaLiteralToken::Nil(_) => return LuaType::Nil,
                    // todo
                    LuaLiteralToken::Dots(_) => return LuaType::Any,
                    LuaLiteralToken::Question(_) => return LuaType::Nil,
                }
            }
        }
        LuaDocType::Tuple(tuple_type) => {
            let mut types = Vec::new();
            for type_node in tuple_type.get_types() {
                let t = infer_type(analyzer, type_node);
                if t.is_unknown() {
                    return LuaType::Unknown;
                }
                types.push(t);
            }
            return LuaType::Tuple(LuaTupleType::new(types, LuaTupleStatus::DocResolve).into());
        }
        LuaDocType::Generic(generic_type) => {
            return infer_generic_type(analyzer, generic_type);
        }
        LuaDocType::Binary(binary_type) => {
            return infer_binary_type(analyzer, binary_type);
        }
        LuaDocType::Unary(unary_type) => {
            return infer_unary_type(analyzer, unary_type);
        }
        LuaDocType::Func(func) => {
            return infer_func_type(analyzer, func);
        }
        LuaDocType::Object(object_type) => {
            return infer_object_type(analyzer, object_type);
        }
        LuaDocType::StrTpl(str_tpl) => {
            return infer_str_tpl(analyzer, str_tpl, &node);
        }
        LuaDocType::Variadic(variadic_type) => {
            return infer_variadic_type(analyzer, variadic_type).unwrap_or(LuaType::Unknown);
        }
        LuaDocType::MultiLineUnion(multi_union) => {
            return infer_multi_line_union_type(analyzer, multi_union);
        }
        LuaDocType::Attribute(attribute_type) => {
            return infer_attribute_type(analyzer, attribute_type);
        }
        LuaDocType::Conditional(cond_type) => {
            return infer_conditional_type(analyzer, cond_type);
        }
        LuaDocType::Infer(infer_type) => {
            if let Some(name) = infer_type.get_generic_decl_name_text() {
                return LuaType::ConditionalInfer(crate::db_index::intern_smol_str(&name));
            }
        }
        LuaDocType::Mapped(mapped_type) => {
            return infer_mapped_type(analyzer, mapped_type).unwrap_or(LuaType::Unknown);
        }
        LuaDocType::IndexAccess(index_access) => {
            return infer_index_access_type(analyzer, index_access);
        }
    }
    LuaType::Unknown
}

fn infer_buildin_or_ref_type(
    analyzer: &mut DocAnalyzer,
    name: &str,
    range: TextRange,
    node: &LuaDocType,
) -> LuaType {
    let position = range.start();
    match name {
        "unknown" => LuaType::Unknown,
        "never" => LuaType::Never,
        "nil" | "void" => LuaType::Nil,
        "any" => LuaType::Any,
        "userdata" => LuaType::Userdata,
        "thread" => LuaType::Thread,
        "boolean" | "bool" => LuaType::Boolean,
        "string" => LuaType::String,
        "integer" | "int" => LuaType::Integer,
        "number" => LuaType::Number,
        "io" => LuaType::Io,
        "self" => LuaType::SelfInfer,
        "global" => LuaType::Global,
        "function" => LuaType::Function,
        "table" => {
            if let Some(inst) = infer_special_table_type(analyzer, node) {
                return inst;
            }

            LuaType::Table
        }
        _ => {
            if let Some((tpl_id, constraint)) = analyzer.generic_index.find_generic(position, name)
            {
                return LuaType::TplRef(Arc::new(GenericTpl::new(
                    tpl_id,
                    SmolStr::new(name).into(),
                    constraint,
                )));
            }

            let mut founded = false;
            let type_id = if let Some(name_type_decl) = analyzer
                .db
                .get_type_index_mut()
                .find_source_type_decl(analyzer.file_id, name)
            {
                founded = true;
                name_type_decl.get_id()
            } else {
                LuaTypeDeclId::global(name)
            };

            if !founded {
                analyzer.db.get_diagnostic_index_mut().add_diagnostic(
                    analyzer.file_id,
                    AnalyzeError::new(
                        DiagnosticCode::TypeNotFound,
                        &format!("Type '{name}' not found", name = name),
                        range,
                    ),
                );
            }

            analyzer.db.get_reference_index_mut().add_type_reference(
                analyzer.file_id,
                type_id.clone(),
                range,
            );

            LuaType::Ref(type_id)
        }
    }
}

fn infer_special_table_type(analyzer: &DocAnalyzer, table_type: &LuaDocType) -> Option<LuaType> {
    let parent = table_type.syntax().parent()?;
    if matches!(
        parent.kind().into(),
        LuaSyntaxKind::DocTagAs | LuaSyntaxKind::DocTagType
    ) {
        return Some(LuaType::TableConst(InFiled::new(
            analyzer.file_id,
            table_type.get_range(),
        )));
    }

    None
}

fn infer_generic_type(analyzer: &mut DocAnalyzer, generic_type: &LuaDocGenericType) -> LuaType {
    if let Some(name_type) = generic_type.get_name_type()
        && let Some(name) = name_type.get_name_text()
    {
        if let Some(typ) = infer_special_generic_type(analyzer, &name, generic_type) {
            return typ;
        }

        let id = if let Some(name_type_decl) = analyzer
            .db
            .get_type_index_mut()
            .find_source_type_decl(analyzer.file_id, &name)
        {
            name_type_decl.get_id()
        } else {
            let type_id = LuaTypeDeclId::global(&name);
            analyzer.db.get_diagnostic_index_mut().add_diagnostic(
                analyzer.file_id,
                AnalyzeError::new(
                    DiagnosticCode::TypeNotFound,
                    &format!("Type '{name}' not found", name = name),
                    generic_type.get_range(),
                ),
            );
            analyzer.db.get_reference_index_mut().add_type_reference(
                analyzer.file_id,
                type_id,
                name_type.get_range(),
            );
            return LuaType::Unknown;
        };

        let mut generic_params = Vec::new();
        if let Some(generic_decl_list) = generic_type.get_generic_types() {
            for param in generic_decl_list.get_types() {
                let param_type = infer_type(analyzer, param);
                if param_type.is_unknown() {
                    return LuaType::Unknown;
                }
                generic_params.push(param_type);
            }
        }
        if let Some(name_type) = generic_type.get_name_type() {
            analyzer.db.get_reference_index_mut().add_type_reference(
                analyzer.file_id,
                id.clone(),
                name_type.get_range(),
            );
        }

        return LuaType::Generic(LuaGenericType::new(id, generic_params).into());
    }

    LuaType::Unknown
}

fn infer_special_generic_type(
    analyzer: &mut DocAnalyzer,
    name: &str,
    generic_type: &LuaDocGenericType,
) -> Option<LuaType> {
    match name {
        "table" => {
            let mut types = Vec::new();
            if let Some(generic_decl_list) = generic_type.get_generic_types() {
                for param in generic_decl_list.get_types() {
                    let param_type = infer_type(analyzer, param);
                    types.push(param_type);
                }
            }
            return Some(LuaTableGenericType::new(types).into());
        }
        "namespace" => {
            let first_doc_param_type = generic_type.get_generic_types()?.get_types().next()?;
            let first_param = infer_type(analyzer, first_doc_param_type);
            if let LuaType::DocStringConst(ns_str) = first_param {
                return Some(LuaType::Namespace(ns_str));
            }
        }
        "std.Select" => {
            let mut params = Vec::new();
            for param in generic_type.get_generic_types()?.get_types() {
                let param_type = infer_type(analyzer, param);
                params.push(param_type);
            }
            return Some(LuaType::Call(
                LuaAliasCallType::new(LuaAliasCallKind::Select, params).into(),
            ));
        }
        "std.Unpack" => {
            let mut params = Vec::new();
            for param in generic_type.get_generic_types()?.get_types() {
                let param_type = infer_type(analyzer, param);
                params.push(param_type);
            }
            return Some(LuaType::Call(
                LuaAliasCallType::new(LuaAliasCallKind::Unpack, params).into(),
            ));
        }
        "std.RawGet" => {
            let mut params = Vec::new();
            for param in generic_type.get_generic_types()?.get_types() {
                let param_type = infer_type(analyzer, param);
                params.push(param_type);
            }
            return Some(LuaType::Call(
                LuaAliasCallType::new(LuaAliasCallKind::RawGet, params).into(),
            ));
        }
        "std.Split" => {
            let mut params = Vec::new();
            for param in generic_type.get_generic_types()?.get_types() {
                let param_type = infer_type(analyzer, param);
                params.push(param_type);
            }
            return Some(LuaType::Call(
                LuaAliasCallType::new(LuaAliasCallKind::Split, params).into(),
            ));
        }
        "TypeGuard" => {
            let first_doc_param_type = generic_type.get_generic_types()?.get_types().next()?;
            let first_param = infer_type(analyzer, first_doc_param_type);

            return Some(LuaType::TypeGuard(first_param.into()));
        }
        "tableof" => {
            let first_doc_param_type = generic_type.get_generic_types()?.get_types().next()?;
            let first_param = infer_type(analyzer, first_doc_param_type);

            return Some(LuaType::TableOf(first_param.into()));
        }
        "std.ConstTpl" => {
            let first_doc_param_type = generic_type.get_generic_types()?.get_types().next()?;
            let first_param = infer_type(analyzer, first_doc_param_type);
            if let LuaType::TplRef(tpl) = first_param {
                return Some(LuaType::ConstTplRef(tpl));
            }
        }
        "Language" => {
            let first_doc_param_type = generic_type.get_generic_types()?.get_types().next()?;
            let first_param = infer_type(analyzer, first_doc_param_type);
            if let LuaType::DocStringConst(lang_str) = first_param {
                return Some(LuaType::Language(lang_str));
            }
        }
        "Merge" => {
            let mut params = Vec::new();
            for param in generic_type.get_generic_types()?.get_types() {
                params.push(infer_type(analyzer, param));
            }
            if params.len() != 2 {
                return Some(LuaType::Unknown);
            }
            return Some(LuaType::Call(
                LuaAliasCallType::new(LuaAliasCallKind::Merge, params).into(),
            ));
        }
        _ => {}
    }

    None
}

fn infer_binary_type(analyzer: &mut DocAnalyzer, binary_type: &LuaDocBinaryType) -> LuaType {
    if let Some((left, right)) = binary_type.get_types() {
        let left_type = infer_type(analyzer, left);
        let right_type = infer_type(analyzer, right);

        if let Some(op) = binary_type.get_op_token() {
            match op.get_op() {
                LuaTypeBinaryOperator::Union => match (left_type, right_type) {
                    (LuaType::Union(left_type_union), LuaType::Union(right_type_union)) => {
                        let mut left_type_set = left_type_union.into_vec();
                        let right_types = right_type_union.into_vec();
                        left_type_set.extend(right_types);
                        return LuaType::from_vec(left_type_set);
                    }
                    (LuaType::Union(left_type_union), right) => {
                        let mut left_types = (*left_type_union).into_vec();
                        left_types.push(right);
                        return LuaType::from_vec(left_types);
                    }
                    (left, LuaType::Union(right_type_union)) => {
                        let mut right_types = (*right_type_union).into_vec();
                        right_types.push(left);
                        return LuaType::from_vec(right_types);
                    }
                    (left, right) => {
                        return LuaType::from_vec(vec![left, right]);
                    }
                },
                LuaTypeBinaryOperator::Intersection => match (left_type, right_type) {
                    (
                        LuaType::Intersection(left_type_union),
                        LuaType::Intersection(right_type_union),
                    ) => {
                        let mut left_types = left_type_union.into_types();
                        let right_types = right_type_union.into_types();
                        left_types.extend(right_types);
                        return LuaType::Intersection(LuaIntersectionType::new(left_types).into());
                    }
                    (LuaType::Intersection(left_type_union), right) => {
                        let mut left_types = left_type_union.into_types();
                        left_types.push(right);
                        return LuaType::Intersection(LuaIntersectionType::new(left_types).into());
                    }
                    (left, LuaType::Intersection(right_type_union)) => {
                        let mut right_types = right_type_union.into_types();
                        right_types.push(left);
                        return LuaType::Intersection(LuaIntersectionType::new(right_types).into());
                    }
                    (left, right) => {
                        return LuaType::Intersection(
                            LuaIntersectionType::new(vec![left, right]).into(),
                        );
                    }
                },
                LuaTypeBinaryOperator::Extends => {
                    return LuaType::Call(
                        LuaAliasCallType::new(
                            LuaAliasCallKind::Extends,
                            vec![left_type, right_type],
                        )
                        .into(),
                    );
                }
                LuaTypeBinaryOperator::Add => {
                    return LuaType::Call(
                        LuaAliasCallType::new(LuaAliasCallKind::Add, vec![left_type, right_type])
                            .into(),
                    );
                }
                LuaTypeBinaryOperator::Sub => {
                    return LuaType::Call(
                        LuaAliasCallType::new(LuaAliasCallKind::Sub, vec![left_type, right_type])
                            .into(),
                    );
                }
                _ => {}
            }
        }
    }

    LuaType::Unknown
}

fn infer_unary_type(analyzer: &mut DocAnalyzer, unary_type: &LuaDocUnaryType) -> LuaType {
    if let Some(base_type) = unary_type.get_type() {
        let base = infer_type(analyzer, base_type);
        if base.is_unknown() {
            return LuaType::Unknown;
        }

        if let Some(op) = unary_type.get_op_token() {
            match op.get_op() {
                LuaTypeUnaryOperator::Keyof => {
                    return LuaType::Call(
                        LuaAliasCallType::new(LuaAliasCallKind::KeyOf, vec![base]).into(),
                    );
                }
                LuaTypeUnaryOperator::Neg => {
                    if let LuaType::DocIntegerConst(i) = base {
                        return LuaType::DocIntegerConst(-i);
                    }
                }
                _ => {}
            }
        }
    }

    LuaType::Unknown
}

fn infer_func_type(analyzer: &mut DocAnalyzer, func: &LuaDocFuncType) -> LuaType {
    if let Some(generic_list) = func.get_generic_decl_list() {
        register_inline_func_generics(analyzer, func, generic_list);
    }

    let mut params_result = Vec::new();
    let mut optional_params = Vec::new();
    let mut is_variadic = false;
    for param in func.get_params() {
        let name = if let Some(param) = param.get_name_token() {
            param.get_name_text().to_string()
        } else if param.is_dots() {
            is_variadic = true;
            "...".to_string()
        } else {
            continue;
        };

        let nullable = param.is_nullable();

        let type_ref = if let Some(type_ref) = param.get_type() {
            let mut typ = infer_type(analyzer, type_ref);
            if nullable && !typ.is_nullable() {
                typ = TypeOps::nullable_source(analyzer.db, &typ);
            }
            Some(typ)
        } else {
            None
        };

        optional_params.push(nullable && name != "...");
        params_result.push((name, type_ref));
    }

    let mut return_types = Vec::new();
    if let Some(return_type_list) = func.get_return_type_list() {
        for return_type in return_type_list.get_return_type_list() {
            let (_, typ) = return_type.get_name_and_type();
            if let Some(typ) = typ {
                let t = infer_type(analyzer, typ);
                return_types.push(t);
            } else {
                return_types.push(LuaType::Unknown);
            }
        }
    }

    let async_state = if func.is_async() {
        AsyncState::Async
    } else if func.is_sync() {
        AsyncState::Sync
    } else {
        AsyncState::None
    };

    let mut is_colon = false;
    if let Some(parent) = func.get_parent::<LuaAst>() {
        // old emmylua feature will auto infer colon define
        if parent.syntax().kind() == LuaSyntaxKind::DocTagOverload.into() {
            is_colon = get_colon_define(analyzer).unwrap_or(false);
        }
    }

    // compact luals
    if is_colon
        && let Some(first_param) = params_result.first()
        && first_param.0 == "self"
    {
        is_colon = false
    }

    let return_type = if return_types.len() == 1 {
        return_types[0].clone()
    } else if return_types.len() > 1 {
        LuaType::Variadic(VariadicType::Multi(return_types).into())
    } else {
        LuaType::Nil
    };

    LuaType::DocFunction(
        LuaFunctionType::new(
            async_state,
            is_colon,
            is_variadic,
            params_result,
            return_type,
        )
        .with_optional_params(optional_params)
        .into(),
    )
}

fn register_inline_func_generics(
    analyzer: &mut DocAnalyzer,
    func: &LuaDocFuncType,
    generic_list: LuaDocGenericDeclList,
) {
    let mut generics = Vec::new();
    for param in generic_list.get_generic_decl() {
        let Some(name_token) = param.get_name_token() else {
            continue;
        };

        let constraint = param.get_type().map(|ty| infer_type(analyzer, ty));
        generics.push(GenericParam::new(
            SmolStr::new(name_token.get_name_text()),
            constraint,
            None,
        ));
    }
    if generics.is_empty() {
        return;
    }

    let scope_id = analyzer
        .generic_index
        .add_generic_scope(vec![func.get_range()], true);
    analyzer
        .generic_index
        .append_generic_params(scope_id, generics);
}

fn get_colon_define(analyzer: &mut DocAnalyzer) -> Option<bool> {
    let owner = analyzer.comment.get_owner()?;
    if let LuaAst::LuaFuncStat(func_stat) = owner {
        let func_name = func_stat.get_func_name()?;
        if let LuaVarExpr::IndexExpr(index_expr) = func_name {
            return Some(index_expr.get_index_token()?.is_colon());
        }
    }

    None
}

fn infer_object_type(analyzer: &mut DocAnalyzer, object_type: &LuaDocObjectType) -> LuaType {
    let mut fields = Vec::new();
    for field in object_type.get_fields() {
        let key = if let Some(field_key) = field.get_field_key() {
            match field_key {
                LuaDocObjectFieldKey::Name(name) => {
                    LuaIndexAccessKey::String(name.get_name_text().to_string().into())
                }
                LuaDocObjectFieldKey::Integer(int) => {
                    if let NumberResult::Int(i) = int.get_number_value() {
                        LuaIndexAccessKey::Integer(i)
                    } else {
                        continue;
                    }
                }
                LuaDocObjectFieldKey::String(str) => {
                    LuaIndexAccessKey::String(str.get_value().to_string().into())
                }
                LuaDocObjectFieldKey::Type(t) => LuaIndexAccessKey::Type(infer_type(analyzer, t)),
            }
        } else {
            continue;
        };

        let mut type_ref = if let Some(type_ref) = field.get_type() {
            infer_type(analyzer, type_ref)
        } else {
            LuaType::Unknown
        };

        if field.is_nullable() {
            type_ref = TypeOps::nullable_source(analyzer.db, &type_ref);
        }

        fields.push((key, type_ref));
    }

    LuaType::Object(LuaObjectType::new(fields).into())
}

fn infer_str_tpl(
    analyzer: &mut DocAnalyzer,
    str_tpl: &LuaDocStrTplType,
    node: &LuaDocType,
) -> LuaType {
    let (prefix, tpl_name, suffix) = str_tpl.get_name();
    if let Some(tpl) = tpl_name {
        let typ = infer_buildin_or_ref_type(analyzer, &tpl, str_tpl.get_range(), node);
        if let LuaType::TplRef(tpl) = typ {
            let tpl_id = tpl.get_tpl_id();
            let prefix = prefix.unwrap_or_default();
            let suffix = suffix.unwrap_or_default();
            if tpl_id.is_func() {
                let str_tpl_type = LuaStringTplType::new(
                    &prefix,
                    tpl.get_name(),
                    tpl_id,
                    &suffix,
                    tpl.get_constraint().cloned(),
                );
                return LuaType::StrTplRef(str_tpl_type.into());
            }
        }
    }

    LuaType::Unknown
}

fn infer_variadic_type(
    analyzer: &mut DocAnalyzer,
    variadic_type: &LuaDocVariadicType,
) -> Option<LuaType> {
    let inner_type = variadic_type.get_type()?;
    let base = infer_type(analyzer, inner_type);
    let variadic = VariadicType::Base(base.clone());
    Some(LuaType::Variadic(variadic.into()))
}

fn infer_multi_line_union_type(
    analyzer: &mut DocAnalyzer,
    multi_union: &LuaDocMultiLineUnionType,
) -> LuaType {
    let mut union_members = Vec::new();
    for field in multi_union.get_fields() {
        let alias_member_type = if let Some(field_type) = field.get_type() {
            if let Some(value) = infer_global_value_member(analyzer, &field_type) {
                value
            } else {
                let type_ref = infer_type(analyzer, field_type);
                if type_ref.is_unknown() {
                    continue;
                }
                type_ref
            }
        } else {
            continue;
        };

        let description = if let Some(description) = field.get_description() {
            let description_text =
                preprocess_description(&description.get_description_text(), None);
            if !description_text.is_empty() {
                Some(description_text)
            } else {
                None
            }
        } else {
            None
        };

        union_members.push((alias_member_type, description));
    }

    LuaType::MultiLineUnion(LuaMultiLineUnion::new(union_members).into())
}

/// A backticked name in an alias line that is not a generic stands for the value
/// of that global.
fn infer_global_value_member(analyzer: &DocAnalyzer, member: &LuaDocType) -> Option<LuaType> {
    let LuaDocType::StrTpl(str_tpl) = member else {
        return None;
    };
    let (prefix, name, suffix) = str_tpl.get_name();
    let name = name?;
    if [prefix, suffix]
        .into_iter()
        .flatten()
        .any(|part| !part.is_empty())
        || analyzer
            .generic_index
            .find_generic(str_tpl.get_range().start(), &name)
            .is_some()
    {
        return None;
    }

    Some(LuaType::Call(
        LuaAliasCallType::new(
            LuaAliasCallKind::GlobalValue,
            vec![LuaType::DocStringConst(SmolStr::new(name).into())],
        )
        .into(),
    ))
}

fn infer_attribute_type(
    analyzer: &mut DocAnalyzer,
    attribute_type: &LuaDocAttributeType,
) -> LuaType {
    let mut params_result = Vec::new();
    for param in attribute_type.get_params() {
        let name = if let Some(param) = param.get_name_token() {
            param.get_name_text().to_string()
        } else if param.is_dots() {
            "...".to_string()
        } else {
            continue;
        };

        let nullable = param.is_nullable();

        let type_ref = if let Some(type_ref) = param.get_type() {
            let mut typ = infer_type(analyzer, type_ref);
            if nullable && !typ.is_nullable() {
                typ = TypeOps::nullable_source(analyzer.db, &typ);
            }
            Some(typ)
        } else {
            None
        };

        params_result.push((name, type_ref));
    }

    LuaType::DocAttribute(LuaAttributeType::new(params_result).into())
}

fn infer_conditional_type(
    analyzer: &mut DocAnalyzer,
    cond_type: &LuaDocConditionalType,
) -> LuaType {
    if let Some((condition, when_true, when_false)) = cond_type.get_types() {
        let infer_params = collect_cond_infer_params(&condition);
        if !infer_params.is_empty() {
            // Type parameters declared by infer in the condition may only be used in the `true` branch
            let true_range = when_true.get_range();
            let scope_id = analyzer
                .generic_index
                .add_generic_scope(vec![true_range], false);
            analyzer
                .generic_index
                .append_generic_params(scope_id, infer_params.clone());
        }

        let condition_type = infer_type(analyzer, condition);
        let true_type = infer_type(analyzer, when_true);
        let false_type = infer_type(analyzer, when_false);

        return LuaConditionalType::new(
            condition_type,
            true_type,
            false_type,
            infer_params,
            cond_type.has_new().unwrap_or(false),
        )
        .into();
    }

    LuaType::Unknown
}

/// Collects all infer declarations in the condition expression of a conditional type
fn collect_cond_infer_params(doc_type: &LuaDocType) -> Vec<GenericParam> {
    let mut params = Vec::new();
    let doc_infer_types = doc_type.descendants::<LuaDocInferType>();
    for infer_type in doc_infer_types {
        if let Some(name) = infer_type.get_generic_decl_name_text() {
            params.push(GenericParam::new(SmolStr::new(&name), None, None));
        }
    }
    params
}

fn infer_mapped_type(
    analyzer: &mut DocAnalyzer,
    mapped_type: &LuaDocMappedType,
) -> Option<LuaType> {
    // [P in K]
    let mapped_key = mapped_type.get_key()?;
    let generic_decl = mapped_key.child::<LuaDocGenericDecl>()?;
    let name_token = generic_decl.get_name_token()?;
    let name = name_token.get_name_text();
    let constraint = generic_decl
        .get_type()
        .map(|constraint| infer_type(analyzer, constraint));
    let param = GenericParam::new(SmolStr::new(name), constraint, None);

    let scope_id = analyzer
        .generic_index
        .add_generic_scope(vec![mapped_type.get_range()], false);
    analyzer
        .generic_index
        .append_generic_param(scope_id, param.clone());
    let position = mapped_type.get_range().start();
    let (id, _) = analyzer.generic_index.find_generic(position, name)?;

    let doc_type = mapped_type.get_value_type()?;
    let value_type = infer_type(analyzer, doc_type);

    Some(LuaType::Mapped(
        LuaMappedType::new(
            (id, param),
            value_type,
            mapped_type.is_readonly(),
            mapped_type.is_optional(),
        )
        .into(),
    ))
}

fn infer_index_access_type(
    analyzer: &mut DocAnalyzer,
    index_access: &LuaDocIndexAccessType,
) -> LuaType {
    let mut types_iter = index_access.children::<LuaDocType>();
    let Some(source_doc) = types_iter.next() else {
        return LuaType::Unknown;
    };
    let Some(key_doc) = types_iter.next() else {
        return LuaType::Unknown;
    };

    let source_type = infer_type(analyzer, source_doc);
    let key_type = infer_type(analyzer, key_doc);

    LuaType::Call(
        LuaAliasCallType::new(LuaAliasCallKind::Index, vec![source_type, key_type]).into(),
    )
}

#[cfg(test)]
mod test {
    // The analyzer doc walker shares the analysis stack reserve with
    // expression inference: suffixed `[]` types parse in a loop (zero parse
    // errors on any thread) while `infer_type` recurses per level, so
    // `Unknown` here can only come from this walker's guard.
    use glua_parser::{LuaAstNode, LuaComment, LuaDocTagParam, LuaParser, ParserConfig};

    use crate::{DbIndex, FileId, LuaType, WorkspaceId};

    use super::super::DocAnalyzer;
    use super::super::file_generic_index::FileGenericIndex;
    use super::infer_type;

    const SMALL_STACK: usize = 2 * 1024 * 1024;
    const BIG_STACK: usize = 64 * 1024 * 1024;

    fn array_type_source(depth: usize) -> String {
        let mut body = String::from("---@param x T");
        for _ in 0..depth {
            body.push_str("[]");
        }
        body.push_str("\nlocal dummy = 1\n");
        body
    }

    fn infer_first_param_type(body: &str) -> LuaType {
        let tree = LuaParser::parse(body, ParserConfig::default());
        assert!(
            tree.get_errors().is_empty(),
            "array nesting must parse cleanly, got {:?}",
            tree.get_errors()
                .iter()
                .take(3)
                .map(|e| &e.message)
                .collect::<Vec<_>>()
        );
        let chunk = tree.get_chunk_node();
        let comment = chunk
            .descendants::<LuaComment>()
            .next()
            .expect("comment must exist");
        let doc_type = chunk
            .descendants::<LuaDocTagParam>()
            .next()
            .expect("param tag must exist")
            .get_type()
            .expect("param type must exist");
        let mut db = DbIndex::new();
        let mut generic_index = FileGenericIndex::new();
        let mut analyzer = DocAnalyzer::new(
            &mut db,
            FileId::new(0),
            &mut generic_index,
            comment,
            chunk.syntax().clone(),
            WorkspaceId::MAIN,
        );
        let ty = infer_type(&mut analyzer, doc_type);
        ty
    }

    #[test]
    fn doc_analyzer_bails_via_stack_reserve_not_parse_errors() {
        let body = array_type_source(20000);
        let control_body = body.clone();
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(move || {
                let result = infer_first_param_type(&body);
                assert!(
                    result.is_unknown(),
                    "deep doc nesting must bail to Unknown, got {result:?}"
                );

                let shallow = infer_first_param_type("---@param x T[]\nlocal dummy = 1\n");
                assert!(
                    !shallow.is_unknown(),
                    "shallow doc nesting must infer normally, got {shallow:?}"
                );
            })
            .expect("worker thread should spawn")
            .join()
            .expect("production-sized worker must not overflow its stack");

        // Control: the same deep nesting resolves to a real type with room,
        // so the small-stack `Unknown` comes from stack pressure, not from
        // the shape itself.
        std::thread::Builder::new()
            .stack_size(BIG_STACK)
            .spawn(move || {
                let result = infer_first_param_type(&control_body);
                assert!(
                    !result.is_unknown(),
                    "deep doc nesting must infer normally with room, got {result:?}"
                );
            })
            .expect("worker thread should spawn")
            .join()
            .expect("large-stack inference must not overflow its stack");
    }
}
