use super::{SignatureChange, StatementWrite, stats::is_local_mutable};
use glua_parser::LuaSyntaxNodeExt;
use std::ops::Deref;

use glua_parser::{
    BinaryOperator, LuaAssignStat, LuaAst, LuaAstNode, LuaAstToken, LuaBlock, LuaCallArgList,
    LuaCallExpr, LuaClosureExpr, LuaComment, LuaDocTagReturn, LuaExpr, LuaFuncStat, LuaIfStat,
    LuaIndexExpr, LuaIndexKey, LuaLiteralToken, LuaLocalStat, LuaReturnStat, LuaStat,
    LuaSyntaxKind, LuaTableExpr, LuaVarExpr, PathTrait, UnaryOperator,
};
use rowan::{TextRange, TextSize};

use crate::{
    DbIndex, InferFailReason, LuaDeclId, LuaInferCache, LuaType, ReturnTypeKind,
    SignatureReturnStatus, TypeOps, VariadicType,
    compilation::analyzer::unresolve::{
        UnResolveCallClosureParams, UnResolveClosureReturn, UnResolveParentAst,
        UnResolveParentClosureParams, UnResolveReturn,
    },
    db_index::{
        BodyReturns, IndexFunctionSummary, IndexLookupSource, IndexParentWalk, IndexSourceRoot,
        LuaClassNameReturnAlias, LuaDocReturnInfo, LuaInstanceMetatable, LuaInstanceReturnAlias,
        LuaMemberKey, LuaMemberOwner, LuaReturnCorrelation, LuaSignatureId,
    },
    infer_expr,
    semantic::type_returns_never,
};

use super::{LuaAnalyzer, LuaReturnPoint, func_body::analyze_func_body_returns};

/// The closure's own `return` statements — those not belonging to a closure
/// nested inside it. Cached per closure.
fn closure_own_return_stats(
    analyzer: &mut LuaAnalyzer,
    closure: &LuaClosureExpr,
    block: &LuaBlock,
) -> std::rc::Rc<Vec<LuaReturnStat>> {
    let key = closure.get_syntax_id();
    if let Some(cached) = analyzer.closure_own_returns_cache.get(&key) {
        return cached.clone();
    }
    let returns = std::rc::Rc::new(
        block
            .descendants::<LuaReturnStat>()
            .filter(|return_stat| {
                return_stat.ancestors::<LuaClosureExpr>().next().as_ref() == Some(closure)
            })
            .collect::<Vec<_>>(),
    );
    analyzer
        .closure_own_returns_cache
        .insert(key, returns.clone());
    returns
}

pub fn analyze_closure(analyzer: &mut LuaAnalyzer, closure: LuaClosureExpr) -> Option<()> {
    let signature_id = LuaSignatureId::from_closure(analyzer.file_id, &closure);

    analyze_lambda_params(analyzer, &signature_id, &closure);
    analyze_require_guard_param(analyzer, &signature_id, &closure);
    analyze_nil_return_guard_params(analyzer, &signature_id, &closure);
    analyze_falsy_param_nil_free_return_slots(analyzer, &signature_id, &closure);
    analyze_direct_param_return_alias(analyzer, &signature_id, &closure);
    analyze_class_name_param_return_alias(analyzer, &signature_id, &closure);
    analyze_returns_receiver(analyzer, &signature_id, &closure);
    analyze_instance_return_alias(analyzer, &signature_id, &closure);
    analyze_index_function_summary(analyzer, &signature_id, &closure);
    analyze_fresh_returned_values(analyzer, &signature_id, &closure);
    analyze_return(analyzer, &signature_id, &closure);
    Some(())
}

fn analyze_direct_param_return_alias(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let params = closure
        .get_params_list()?
        .get_params()
        .filter_map(|param| {
            param
                .get_name_token()
                .map(|name| name.get_name_text().to_string())
        })
        .collect::<Vec<_>>();
    let block = closure.get_block()?;
    let LuaStat::ReturnStat(return_stat) = block.get_stats().last()? else {
        return Some(());
    };

    // Keep this identity proof deliberately narrow: a final, sole return of an
    // unshadowed and unassigned parameter, with no nested closure that could
    // capture and replace it before the return executes.
    if block.descendants::<LuaClosureExpr>().next().is_some()
        || closure_own_return_stats(analyzer, closure, &block).len() != 1
    {
        return Some(());
    }
    let exprs = return_stat.get_expr_list().collect::<Vec<_>>();
    let [return_expr] = exprs.as_slice() else {
        return Some(());
    };
    let Some(param_name) = expr_name_text(return_expr) else {
        return Some(());
    };
    let Some(param_idx) = params.iter().position(|param| param == &param_name) else {
        return Some(());
    };
    if block.get_stats().any(|stat| {
        stat.get_range().start() < return_stat.get_range().start()
            && stat_may_write_name(&stat, &param_name)
    }) {
        return Some(());
    }

    // Runtime identity may refine an annotation, but it must not replace a
    // declared transformation such as `Holder<T> -> T`. Overloads can express
    // the same distinction per call shape, so leave them to normal generic and
    // overload resolution as well.
    if let Some(signature) = analyzer.db.get_signature_index().get(signature_id)
        && (!signature.overloads().is_empty()
            || match signature.return_docs.as_slice() {
                [] => false,
                [return_info] => {
                    return_info.return_kind != ReturnTypeKind::Reference
                        || signature
                            .get_param_info_by_id(param_idx)
                            .is_none_or(|param_info| param_info.type_ref != return_info.type_ref)
                }
                _ => true,
            })
    {
        return Some(());
    }

    analyzer.write(StatementWrite::Signature {
        signature_id: *signature_id,
        change: SignatureChange::DirectParamReturnAlias(param_idx),
    });
    Some(())
}

fn analyze_class_name_param_return_alias(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    if analyzer
        .db
        .get_signature_index()
        .get(signature_id)
        .is_some_and(|sig| {
            sig.direct_param_return_alias().is_some()
                || sig.class_name_param_return_alias().is_some()
                || !sig.overloads().is_empty()
        })
    {
        return Some(());
    }

    // Skip only when an explicit doc return describes a non-identity transformation.
    if let Some(signature) = analyzer.db.get_signature_index().get(signature_id)
        && signature.resolve_return == SignatureReturnStatus::DocResolve
        && !signature.return_docs.is_empty()
    {
        // Annotated returns already own specialization (generics / transforms).
        return Some(());
    }

    let params = closure
        .get_params_list()?
        .get_params()
        .filter_map(|param| {
            param
                .get_name_token()
                .map(|name| name.get_name_text().to_string())
        })
        .collect::<Vec<_>>();
    if params.is_empty() {
        return Some(());
    }

    let block = closure.get_block()?;
    if closure_own_return_stats(analyzer, closure, &block).len() != 1 {
        return Some(());
    }
    let LuaStat::ReturnStat(return_stat) = block.get_stats().last()? else {
        return Some(());
    };
    let exprs = return_stat.get_expr_list().collect::<Vec<_>>();
    let [return_expr] = exprs.as_slice() else {
        return Some(());
    };

    let create = find_class_name_create_for_return(&params, &block, return_expr)?;
    let forwarded = create
        .forwarded
        .into_iter()
        .filter(|(param_idx, _, _)| {
            !classname_param_is_tainted(&block, &return_stat, &params[*param_idx])
        })
        .collect::<Vec<_>>();
    if forwarded.is_empty() {
        return Some(());
    }

    let closure_start = closure.get_range().start();
    analyzer.write(StatementWrite::Signature {
        signature_id: *signature_id,
        change: SignatureChange::ClassNameParamReturnAlias(LuaClassNameReturnAlias {
            create_call: create.call_range - closure_start,
            forwarded,
            receiver_call: create.receiver_call.map(|range| range - closure_start),
        }),
    });
    Some(())
}

/// Records that a colon method returns its receiver: its every return is a
/// lone `self`, the body ends in one, and nothing in it rebinds `self`.
fn analyze_returns_receiver(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let signature = analyzer.db.get_signature_index().get(signature_id)?;
    if !signature.is_colon_define
        || !signature.overloads().is_empty()
        || (signature.resolve_return == SignatureReturnStatus::DocResolve
            && !signature.return_docs.is_empty())
    {
        return Some(());
    }

    let block = closure.get_block()?;
    if !matches!(block.get_stats().last(), Some(LuaStat::ReturnStat(_))) {
        return Some(());
    }
    let returns_self = |return_stat: &LuaReturnStat| {
        let exprs = return_stat.get_expr_list().collect::<Vec<_>>();
        matches!(exprs.as_slice(), [expr] if expr_name_text(expr).as_deref() == Some("self"))
    };
    if !closure_own_return_stats(analyzer, closure, &block)
        .iter()
        .all(returns_self)
    {
        return Some(());
    }
    let rebinds_self = block.descendants::<LuaAssignStat>().any(|assign| {
        assign
            .get_var_and_expr_list()
            .0
            .iter()
            .any(|var| var_source_text(var) == "self")
    }) || block.descendants::<LuaLocalStat>().any(|local_stat| {
        local_stat
            .get_local_name_list()
            .filter_map(|local| local.get_name_token())
            .any(|token| token.get_name_text() == "self")
    });
    if rebinds_self {
        return Some(());
    }

    analyzer.write(StatementWrite::Signature {
        signature_id: *signature_id,
        change: SignatureChange::ReturnsReceiver,
    });
    Some(())
}

/// Records which parameter or upvalue a function returns an instance of: each
/// return gives `setmetatable(t, p)` (or `debug.setmetatable(t, p)`), a local
/// given its metatable earlier in the body, or a delegated `p:method(...)`.
fn analyze_instance_return_alias(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let signature = analyzer.db.get_signature_index().get(signature_id)?;
    if !signature.overloads().is_empty()
        || (signature.resolve_return == SignatureReturnStatus::DocResolve
            && !signature.return_docs.is_empty())
    {
        return Some(());
    }
    let params = signature
        .is_colon_define
        .then(|| "self".to_string())
        .into_iter()
        .chain(closure.get_params_list()?.get_params().filter_map(|param| {
            param
                .get_name_token()
                .map(|name| name.get_name_text().to_string())
        }))
        .collect::<Vec<_>>();
    let block = closure.get_block()?;
    let closure_start = closure.get_range().start();
    let mut alias = None;
    for return_stat in closure_own_return_stats(analyzer, closure, &block).iter() {
        let mut exprs = return_stat.get_expr_list();
        let (Some(expr), None) = (exprs.next(), exprs.next()) else {
            return Some(());
        };
        let call = match expr {
            LuaExpr::CallExpr(call) => call,
            LuaExpr::NameExpr(name) => setmetatable_given_to(
                analyzer,
                &block,
                &name.get_name_text()?,
                return_stat.get_position(),
            )?,
            _ => return Some(()),
        };
        let found = match setmetatable_args(analyzer, &call) {
            Some((table, metatable)) => {
                let (named, index_is_metatable_field) = match metatable {
                    LuaExpr::TableExpr(literal) => (metatable_index_field(&literal)?, true),
                    metatable => (metatable, false),
                };
                let LuaExpr::NameExpr(named) = named else {
                    return Some(());
                };
                let name = named.get_name_text()?;
                let metatable = match params.iter().position(|param| *param == name) {
                    Some(_)
                        if index_is_metatable_field && !matches!(table, LuaExpr::TableExpr(_)) =>
                    {
                        return Some(());
                    }
                    Some(param) => LuaInstanceMetatable::Param(param),
                    None if local_table_constructor(&block, &name).is_none() => {
                        let upvalue_table = upvalue_table_constructor_range(analyzer, &named)?;
                        let table_offset = u32::from(upvalue_table.start()) as i64
                            - u32::from(closure_start) as i64;
                        LuaInstanceMetatable::Upvalue {
                            table_offset,
                            table_len: u32::from(upvalue_table.len()),
                        }
                    }
                    None => return Some(()),
                };
                let (table_expr, table_decl) = match table {
                    LuaExpr::TableExpr(table) => (Some(table), None),
                    LuaExpr::NameExpr(name) => {
                        let local = immutable_local_initializer_in_closure(
                            analyzer,
                            closure.get_range(),
                            &name,
                        )
                        .and_then(|init| LuaTableExpr::cast(init.syntax().clone()));
                        let decl = local.as_ref().and_then(|_| name_decl(analyzer, &name));
                        (local, decl)
                    }
                    _ => (None, None),
                };
                let field_params = table_expr
                    .as_ref()
                    .map(|t| {
                        collect_table_field_params(
                            analyzer,
                            t,
                            table_decl,
                            &params,
                            &block,
                            return_stat.get_position(),
                        )
                    })
                    .unwrap_or_default();
                let table = table_expr.map(|t| t.get_range() - closure_start);
                let alias = LuaInstanceReturnAlias {
                    metatable,
                    index_is_metatable_field,
                    table,
                    field_params,
                };
                (alias, name)
            }
            None => {
                let LuaExpr::IndexExpr(callee) = call.get_prefix_expr()? else {
                    return Some(());
                };
                let receiver = expr_name_text(&callee.get_prefix_expr()?)?;
                let method = callee.get_name_token()?.get_name_text().into();
                let forwards_same_slot = call
                    .get_args_list()?
                    .get_args()
                    .enumerate()
                    .take_while(|(idx, arg)| {
                        let idx = idx + usize::from(call.is_colon_call());
                        params.get(idx).is_some_and(|param| {
                            expr_name_text(arg).as_deref() == Some(param.as_str())
                                && !block
                                    .get_stats()
                                    .any(|stat| stat_may_write_name(&stat, param))
                        })
                    })
                    .count();
                let positional_params = forwards_same_slot
                    + usize::from(
                        call.is_colon_call()
                            && params
                                .first()
                                .is_some_and(|param| param == receiver.as_str()),
                    );
                let alias = LuaInstanceReturnAlias {
                    metatable: LuaInstanceMetatable::MadeBy {
                        param: params.iter().position(|param| *param == receiver)?,
                        method,
                        is_colon: call.is_colon_call(),
                        positional_params,
                    },
                    index_is_metatable_field: false,
                    table: None,
                    field_params: Vec::new(),
                };
                (alias, receiver.into())
            }
        };
        if alias.as_ref().is_some_and(|existing| *existing != found) {
            return Some(());
        }
        alias = Some(found);
    }
    let (alias, metatable_name) = alias?;
    if block
        .get_stats()
        .any(|stat| stat_may_write_name(&stat, &metatable_name))
        || analyze_func_body_returns(Some((analyzer.db, analyzer.file_id)), block)
            .iter()
            .any(|point| matches!(point, LuaReturnPoint::Nil))
    {
        return Some(());
    }
    analyzer.write(StatementWrite::Signature {
        signature_id: *signature_id,
        change: SignatureChange::InstanceReturnAlias(alias),
    });
    Some(())
}

fn upvalue_table_constructor_range(
    analyzer: &LuaAnalyzer,
    named: &glua_parser::LuaNameExpr,
) -> Option<TextRange> {
    let decl_id = analyzer
        .db
        .get_reference_index()
        .get_local_reference(&analyzer.file_id)?
        .get_decl_id(&named.get_range())?;
    if is_local_mutable(analyzer, decl_id) {
        return None;
    }
    let initializer = analyzer
        .db
        .get_decl_index()
        .get_decl(&decl_id)?
        .get_initializer()?;
    if initializer.get_ret_idx() != 0 {
        return None;
    }
    let expr_id = initializer.get_expr_syntax_id();
    LuaTableExpr::can_cast(expr_id.get_kind()).then(|| expr_id.get_range())
}

fn collect_table_field_params(
    analyzer: &LuaAnalyzer,
    table: &LuaTableExpr,
    table_decl: Option<LuaDeclId>,
    params: &[String],
    block: &LuaBlock,
    return_position: TextSize,
) -> Vec<(LuaMemberKey, usize)> {
    let mut fields = Vec::new();
    for field in table.get_fields() {
        let Some(field_key) = field.get_field_key() else {
            continue;
        };
        let key = match field_key {
            LuaIndexKey::Name(name) => LuaMemberKey::name(name.get_name_text()),
            LuaIndexKey::String(s) => LuaMemberKey::name(s.get_value()),
            LuaIndexKey::Integer(i) => match i.get_number_value() {
                glua_parser::NumberResult::Int(v) => LuaMemberKey::Integer(v),
                _ => continue,
            },
            _ => continue,
        };
        let Some(LuaExpr::NameExpr(val_name)) = field.get_value_expr() else {
            continue;
        };
        let Some(val_text) = val_name.get_name_text() else {
            continue;
        };
        let Some(param_idx) = params.iter().position(|p| *p == val_text) else {
            continue;
        };
        if block
            .get_stats()
            .any(|stat| stat_may_write_name(&stat, &val_text))
        {
            continue;
        }
        // A definite overwrite in the constructor body supersedes the initializer.
        if let Some(decl) = table_decl
            && block.get_stats().any(|stat| {
                let LuaStat::AssignStat(assign) = stat else {
                    return false;
                };
                let pos = assign.get_position();
                table.get_range().end() <= pos
                    && pos < return_position
                    && assign.get_var_and_expr_list().0.into_iter().any(|var| {
                        let LuaVarExpr::IndexExpr(index) = var else {
                            return false;
                        };
                        let Some(LuaExpr::NameExpr(prefix)) = index.get_prefix_expr() else {
                            return false;
                        };
                        name_decl(analyzer, &prefix) == Some(decl)
                            && index.get_index_key().and_then(literal_index_member)
                                == Some(key.clone())
                    })
            })
        {
            continue;
        }
        fields.push((key, param_idx));
    }
    fields.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    fields
}

fn literal_index_member(key: LuaIndexKey) -> Option<LuaMemberKey> {
    match key {
        LuaIndexKey::Name(name) => Some(LuaMemberKey::name(name.get_name_text())),
        LuaIndexKey::String(string) => Some(LuaMemberKey::name(string.get_value())),
        LuaIndexKey::Integer(integer) => match integer.get_number_value() {
            glua_parser::NumberResult::Int(value) => Some(LuaMemberKey::Integer(value)),
            _ => None,
        },
        _ => None,
    }
}

fn name_decl(analyzer: &LuaAnalyzer, name: &glua_parser::LuaNameExpr) -> Option<LuaDeclId> {
    analyzer
        .db
        .get_reference_index()
        .get_local_reference(&analyzer.file_id)?
        .get_decl_id(&name.get_range())
}

fn setmetatable_given_to(
    analyzer: &LuaAnalyzer,
    block: &LuaBlock,
    name: &str,
    position: TextSize,
) -> Option<LuaCallExpr> {
    let stats = block
        .get_stats()
        .filter(|stat| stat.get_position() < position)
        .collect::<Vec<_>>();
    let (at, call) = stats.iter().enumerate().rev().find_map(|(at, stat)| {
        let call = match stat {
            LuaStat::CallExprStat(call_stat) => {
                let call = call_stat.get_call_expr()?;
                let (table, _) = setmetatable_args(analyzer, &call)?;
                (expr_name_text(&table)?.as_str() == name).then_some(call)?
            }
            LuaStat::LocalStat(local_stat) => {
                let mut names = local_stat.get_local_name_list();
                let (Some(local), None) = (names.next(), names.next()) else {
                    return None;
                };
                if local.get_name_token()?.get_name_text() != name {
                    return None;
                }
                let mut values = local_stat.get_value_exprs();
                let (Some(LuaExpr::CallExpr(call)), None) = (values.next(), values.next()) else {
                    return None;
                };
                setmetatable_args(analyzer, &call)?;
                call
            }
            LuaStat::AssignStat(assign_stat) => {
                let (vars, exprs) = assign_stat.get_var_and_expr_list();
                let (Some(LuaVarExpr::NameExpr(var)), None) = (vars.first(), vars.get(1)) else {
                    return None;
                };
                if var.get_name_text()?.as_str() != name {
                    return None;
                }
                let (Some(LuaExpr::CallExpr(call)), None) = (exprs.first(), exprs.get(1)) else {
                    return None;
                };
                setmetatable_args(analyzer, call)?;
                call.clone()
            }
            _ => return None,
        };
        Some((at, call))
    })?;
    stats[at + 1..]
        .iter()
        .all(|stat| !stat_may_write_name(stat, name))
        .then_some(call)
}

fn metatable_index_field(literal: &LuaTableExpr) -> Option<LuaExpr> {
    literal.get_fields().find_map(|field| {
        let LuaIndexKey::Name(key) = field.get_field_key()? else {
            return None;
        };
        (key.get_name_text() == "__index")
            .then(|| field.get_value_expr())
            .flatten()
    })
}

fn local_table_constructor(block: &LuaBlock, name: &str) -> Option<LuaTableExpr> {
    block.get_stats().find_map(|stat| {
        let LuaStat::LocalStat(local_stat) = stat else {
            return None;
        };
        let mut names = local_stat.get_local_name_list();
        let (Some(local), None) = (names.next(), names.next()) else {
            return None;
        };
        if local.get_name_token()?.get_name_text() != name {
            return None;
        }
        match local_stat.get_value_exprs().next()? {
            LuaExpr::TableExpr(table) => Some(table),
            _ => None,
        }
    })
}

fn setmetatable_args(analyzer: &LuaAnalyzer, call: &LuaCallExpr) -> Option<(LuaExpr, LuaExpr)> {
    if !super::is_bound_setmetatable_call(analyzer.db, analyzer.file_id, call) {
        return None;
    }
    let mut args = call.get_args_list()?.get_args();
    let (Some(table), Some(metatable), None) = (args.next(), args.next(), args.next()) else {
        return None;
    };
    Some((table, metatable))
}

/// Summarizes `__index(self, key)`-shaped functions into shift-invariant
/// delegated lookup sources and parent-walk loops so member reads stay O(1)
/// without opening syntax trees.
fn analyze_index_function_summary(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let signature = analyzer.db.get_signature_index().get(signature_id)?;
    let mut params = closure
        .get_params_list()?
        .get_params()
        .map(|param| LuaDeclId::new(analyzer.file_id, param.get_position()));
    let self_param = if signature.is_colon_define {
        let LuaVarExpr::IndexExpr(method) = closure.get_parent::<LuaFuncStat>()?.get_func_name()?
        else {
            return None;
        };
        LuaDeclId::new(
            analyzer.file_id,
            method.get_index_token()?.get_range().start(),
        )
    } else {
        params.next()?
    };
    let key_param = params.next()?;
    if is_local_mutable(analyzer, key_param) || is_local_mutable(analyzer, self_param) {
        return Some(());
    }
    let block = closure.get_block()?;
    let closure_range = closure.get_range();
    let closure_start = closure_range.start();
    let returns = closure_own_return_stats(analyzer, closure, &block);
    if returns.is_empty() {
        return Some(());
    }

    let mut sources = Vec::new();
    let mut parent_walks = Vec::new();
    let mut has_other_returns = false;

    for return_stat in returns.iter() {
        let Some(expr) = return_stat.get_expr_list().next() else {
            continue;
        };
        collect_index_return_expr(
            analyzer,
            closure_range,
            closure_start,
            self_param,
            key_param,
            expr,
            0,
            &mut sources,
            &mut parent_walks,
            &mut has_other_returns,
        );
    }

    if sources.is_empty() && parent_walks.is_empty() {
        return Some(());
    }

    let mut dedup_sources = Vec::with_capacity(sources.len());
    for s in sources {
        if !dedup_sources.contains(&s) {
            dedup_sources.push(s);
        }
    }
    let mut dedup_walks = Vec::with_capacity(parent_walks.len());
    for w in parent_walks {
        if !dedup_walks.contains(&w) {
            dedup_walks.push(w);
        }
    }

    analyzer.write(StatementWrite::Signature {
        signature_id: *signature_id,
        change: SignatureChange::IndexFunctionSummary(IndexFunctionSummary {
            sources: dedup_sources,
            parent_walks: dedup_walks,
            has_other_returns,
        }),
    });
    Some(())
}

/// Maximum immutable-local initializer hops `collect_index_return_expr`
/// follows; only this recursion can cycle, paren/`or` descent is finite.
const INDEX_LOCAL_INIT_CHAIN_MAX: u8 = 6;

#[allow(clippy::too_many_arguments)]
fn collect_index_return_expr(
    analyzer: &LuaAnalyzer,
    closure_range: TextRange,
    closure_start: TextSize,
    self_param: LuaDeclId,
    key_param: LuaDeclId,
    expr: LuaExpr,
    depth: u8,
    sources: &mut Vec<IndexLookupSource>,
    parent_walks: &mut Vec<IndexParentWalk>,
    has_other_returns: &mut bool,
) {
    match expr {
        LuaExpr::ParenExpr(paren) => {
            if let Some(inner) = paren.get_expr() {
                collect_index_return_expr(
                    analyzer,
                    closure_range,
                    closure_start,
                    self_param,
                    key_param,
                    inner,
                    depth,
                    sources,
                    parent_walks,
                    has_other_returns,
                );
            }
        }
        LuaExpr::BinaryExpr(bin)
            if bin
                .get_op_token()
                .is_some_and(|op| op.get_op() == BinaryOperator::OpOr) =>
        {
            if let Some((left, right)) = bin.get_exprs() {
                collect_index_return_expr(
                    analyzer,
                    closure_range,
                    closure_start,
                    self_param,
                    key_param,
                    left,
                    depth,
                    sources,
                    parent_walks,
                    has_other_returns,
                );
                collect_index_return_expr(
                    analyzer,
                    closure_range,
                    closure_start,
                    self_param,
                    key_param,
                    right,
                    depth,
                    sources,
                    parent_walks,
                    has_other_returns,
                );
            }
        }
        LuaExpr::LiteralExpr(lit) if matches!(lit.get_literal(), Some(LuaLiteralToken::Nil(_))) => {
        }
        other => {
            if let Some((lookup_prefix, raw_index)) =
                index_lookup_source_expr(analyzer, &other, key_param)
            {
                if let Some(walk) = extract_parent_walk(
                    analyzer,
                    closure_range,
                    closure_start,
                    self_param,
                    &lookup_prefix,
                    raw_index,
                ) {
                    parent_walks.push(walk);
                } else if let Some(mut src) =
                    extract_index_lookup_source(analyzer, closure_start, self_param, &lookup_prefix)
                {
                    src.raw_index = raw_index;
                    sources.push(src);
                } else {
                    *has_other_returns = true;
                }
                return;
            }
            // Local-initializer hops can cycle (a = b, b = a), so they alone
            // keep a bound; exceeding it marks the summary incomplete
            // (`has_other_returns`) instead of silently truncating. Paren/`or`
            // descent needs no bound: syntax trees are finite.
            if let LuaExpr::NameExpr(name) = &other
                && let Some(init_expr) =
                    immutable_local_initializer_in_closure(analyzer, closure_range, name)
            {
                if depth >= INDEX_LOCAL_INIT_CHAIN_MAX {
                    *has_other_returns = true;
                    return;
                }
                collect_index_return_expr(
                    analyzer,
                    closure_range,
                    closure_start,
                    self_param,
                    key_param,
                    init_expr,
                    depth + 1,
                    sources,
                    parent_walks,
                    has_other_returns,
                );
                return;
            }
            *has_other_returns = true;
        }
    }
}

fn index_lookup_source_expr(
    analyzer: &LuaAnalyzer,
    expr: &LuaExpr,
    key_param: LuaDeclId,
) -> Option<(LuaExpr, bool)> {
    match expr {
        LuaExpr::IndexExpr(index_expr) => match index_expr.get_index_key()? {
            LuaIndexKey::Expr(LuaExpr::NameExpr(key_name))
                if name_decl(analyzer, &key_name) == Some(key_param) =>
            {
                Some((index_expr.get_prefix_expr()?, false))
            }
            _ => None,
        },
        LuaExpr::CallExpr(call) => {
            let (source, LuaExpr::NameExpr(key_name)) = rawget_args(analyzer, call)? else {
                return None;
            };
            (name_decl(analyzer, &key_name) == Some(key_param)).then_some((source, true))
        }
        _ => None,
    }
}

fn rawget_args(analyzer: &LuaAnalyzer, call: &LuaCallExpr) -> Option<(LuaExpr, LuaExpr)> {
    let LuaExpr::NameExpr(callee) = call.get_prefix_expr()? else {
        return None;
    };
    if callee.get_name_text().as_deref() != Some("rawget") || name_decl(analyzer, &callee).is_some()
    {
        return None;
    }
    let mut args = call.get_args_list()?.get_args();
    let (Some(source), Some(key), None) = (args.next(), args.next(), args.next()) else {
        return None;
    };
    Some((source, key))
}

fn immutable_local_initializer_in_closure(
    analyzer: &LuaAnalyzer,
    closure_range: TextRange,
    name: &glua_parser::LuaNameExpr,
) -> Option<LuaExpr> {
    let decl_id = analyzer
        .db
        .get_reference_index()
        .get_local_reference(&analyzer.file_id)?
        .get_decl_id(&name.get_range())?;
    if !closure_range.contains(decl_id.position) || is_local_mutable(analyzer, decl_id) {
        return None;
    }
    let initializer = analyzer
        .db
        .get_decl_index()
        .get_decl(&decl_id)?
        .get_initializer()?;
    if initializer.get_ret_idx() != 0 {
        return None;
    }
    let root = name.syntax().ancestors().last()?;
    let node = initializer.get_expr_syntax_id().to_node_from_root(&root)?;
    LuaExpr::cast(node)
}

fn extract_index_lookup_source(
    analyzer: &LuaAnalyzer,
    closure_start: TextSize,
    self_param: LuaDeclId,
    expr: &LuaExpr,
) -> Option<IndexLookupSource> {
    let mut fields = Vec::new();
    let mut current = expr.clone();
    loop {
        match current {
            LuaExpr::ParenExpr(paren) => current = paren.get_expr()?,
            LuaExpr::IndexExpr(index_expr) => {
                let field = match index_expr.get_index_key()? {
                    LuaIndexKey::Name(n) => smol_str::SmolStr::new(n.get_name_text()),
                    LuaIndexKey::String(s) => smol_str::SmolStr::new(s.get_value()),
                    _ => return None,
                };
                fields.push(field);
                current = index_expr.get_prefix_expr()?;
            }
            LuaExpr::NameExpr(name) => {
                let text = name.get_name_text()?;
                let root = match name_decl(analyzer, &name) {
                    Some(decl) if decl == self_param => IndexSourceRoot::SelfParam,
                    Some(decl) => {
                        let offset =
                            u32::from(decl.position) as i64 - u32::from(closure_start) as i64;
                        IndexSourceRoot::LocalDecl { offset }
                    }
                    None => IndexSourceRoot::Global(text),
                };
                fields.reverse();
                return Some(IndexLookupSource {
                    root,
                    fields,
                    raw_index: false,
                });
            }
            _ => return None,
        }
    }
}

fn extract_parent_walk(
    analyzer: &LuaAnalyzer,
    closure_range: TextRange,
    closure_start: TextSize,
    self_param: LuaDeclId,
    prefix: &LuaExpr,
    raw_index: bool,
) -> Option<IndexParentWalk> {
    let LuaExpr::NameExpr(var_name) = prefix else {
        return None;
    };
    let walk_loop = var_name.ancestors::<glua_parser::LuaLoopStat>().next()?;
    if !closure_range.contains_range(walk_loop.get_range()) {
        return None;
    }
    let decl_id = name_decl(analyzer, var_name)?;
    if !closure_range.contains(decl_id.position) {
        return None;
    }
    let initializer = analyzer
        .db
        .get_decl_index()
        .get_decl(&decl_id)?
        .get_initializer()?;
    if initializer.get_ret_idx() != 0 {
        return None;
    }
    let root = var_name.syntax().ancestors().last()?;
    let init_expr = LuaExpr::cast(initializer.get_expr_syntax_id().to_node_from_root(&root)?)?;
    let mut start = extract_index_lookup_source(analyzer, closure_start, self_param, &init_expr)?;
    start.raw_index = raw_index;

    let walk_block = match walk_loop {
        glua_parser::LuaLoopStat::WhileStat(stat) => stat.get_block(),
        glua_parser::LuaLoopStat::RepeatStat(stat) => stat.get_block(),
        glua_parser::LuaLoopStat::ForStat(stat) => stat.get_block(),
        glua_parser::LuaLoopStat::ForRangeStat(stat) => stat.get_block(),
    }?;
    let (parent_field, raw_parent) = walk_block.get_stats().find_map(|stat| {
        let LuaStat::AssignStat(assign) = stat else {
            return None;
        };
        let (vars, exprs) = assign.get_var_and_expr_list();
        let ([LuaVarExpr::NameExpr(lhs)], [rhs]) = (vars.as_slice(), exprs.as_slice()) else {
            return None;
        };
        if name_decl(analyzer, lhs) != Some(decl_id) {
            return None;
        }
        let (target, field, raw) = match rhs {
            LuaExpr::IndexExpr(idx) => {
                let field = match idx.get_index_key()? {
                    LuaIndexKey::Name(name) => smol_str::SmolStr::new(name.get_name_text()),
                    LuaIndexKey::String(string) => smol_str::SmolStr::new(string.get_value()),
                    _ => return None,
                };
                (idx.get_prefix_expr()?, field, false)
            }
            LuaExpr::CallExpr(call) => {
                let (target, LuaExpr::LiteralExpr(lit)) = rawget_args(analyzer, call)? else {
                    return None;
                };
                let LuaLiteralToken::String(string) = lit.get_literal()? else {
                    return None;
                };
                (target, smol_str::SmolStr::new(string.get_value()), true)
            }
            _ => return None,
        };
        let LuaExpr::NameExpr(target) = target else {
            return None;
        };
        (name_decl(analyzer, &target) == Some(decl_id)).then_some((field, raw))
    })?;

    Some(IndexParentWalk {
        start,
        parent_field,
        raw_parent,
    })
}

/// Records the table constructors and calls a function returns on its own,
/// which every call of it evaluates anew: the expression of a `return`, or the
/// initializer of a never-reassigned local of the function. A value the
/// function takes from outside its body, such as a module-level local, is one
/// value for every call and is left out.
fn analyze_fresh_returned_values(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let block = closure.get_block()?;
    let closure_range = closure.get_range();
    let mut values = Vec::new();
    for return_stat in closure_own_return_stats(analyzer, closure, &block).iter() {
        let mut exprs = return_stat.get_expr_list();
        let (Some(expr), None) = (exprs.next(), exprs.next()) else {
            continue;
        };
        if let Some(value) = fresh_value_range(analyzer, closure_range, expr) {
            values.push(value - closure_range.start());
        }
    }
    if values.is_empty() {
        return Some(());
    }
    values.sort_by_key(|range| (range.start(), range.end()));
    values.dedup();
    analyzer.write(StatementWrite::Signature {
        signature_id: *signature_id,
        change: SignatureChange::FreshReturnedValues(values),
    });
    Some(())
}

fn fresh_value_range(
    analyzer: &LuaAnalyzer,
    closure_range: TextRange,
    expr: LuaExpr,
) -> Option<TextRange> {
    match expr {
        LuaExpr::TableExpr(table_expr) => Some(table_expr.get_range()),
        LuaExpr::CallExpr(call_expr) => Some(call_expr.get_range()),
        LuaExpr::ParenExpr(paren_expr) => {
            fresh_value_range(analyzer, closure_range, paren_expr.get_expr()?)
        }
        LuaExpr::NameExpr(name_expr) => {
            let decl_id = analyzer
                .db
                .get_reference_index()
                .get_local_reference(&analyzer.file_id)?
                .get_decl_id(&name_expr.get_range())?;
            if !closure_range.contains(decl_id.position) || is_local_mutable(analyzer, decl_id) {
                return None;
            }
            let initializer = analyzer
                .db
                .get_decl_index()
                .get_decl(&decl_id)?
                .get_initializer()?;
            (initializer.get_ret_idx() == 0
                && (LuaTableExpr::can_cast(initializer.get_expr_syntax_id().get_kind())
                    || LuaCallExpr::can_cast(initializer.get_expr_syntax_id().get_kind())))
            .then(|| initializer.get_expr_syntax_id().get_range())
        }
        _ => None,
    }
}

struct ClassNameCreateCall {
    call_range: TextRange,
    forwarded: Vec<(usize, usize, smol_str::SmolStr)>,
    receiver_call: Option<TextRange>,
}

fn find_class_name_create_for_return(
    params: &[String],
    block: &LuaBlock,
    return_expr: &LuaExpr,
) -> Option<ClassNameCreateCall> {
    match return_expr {
        LuaExpr::CallExpr(call) => class_name_create_call_info(params, call)
            .or_else(|| receiver_method_create_call(params, block, call)),
        LuaExpr::NameExpr(name_expr) => {
            let local_name = name_expr.get_name_text()?;
            find_local_init_create(params, block, &local_name)
        }
        LuaExpr::IndexExpr(index_expr) => resolve_index_to_create_call(params, block, index_expr),
        LuaExpr::ParenExpr(paren) => {
            let inner = paren.get_expr()?;
            find_class_name_create_for_return(params, block, &inner)
        }
        _ => None,
    }
}

/// `local pnl = create(c); return pnl:Method()`: the create, kept only at a
/// call site where `Method` returns its receiver.
fn receiver_method_create_call(
    params: &[String],
    block: &LuaBlock,
    call: &LuaCallExpr,
) -> Option<ClassNameCreateCall> {
    if !call.is_colon_call() {
        return None;
    }
    let LuaExpr::IndexExpr(method) = call.get_prefix_expr()? else {
        return None;
    };
    let LuaExpr::NameExpr(receiver) = method.get_prefix_expr()? else {
        return None;
    };
    let local_name = receiver.get_name_text()?;
    let create = find_local_init_create(params, block, &local_name)?;
    Some(ClassNameCreateCall {
        receiver_call: Some(call.get_range()),
        ..create
    })
}

fn find_local_init_create(
    params: &[String],
    block: &LuaBlock,
    local_name: &str,
) -> Option<ClassNameCreateCall> {
    let mut found: Option<ClassNameCreateCall> = None;
    for stat in block.get_stats() {
        let LuaStat::LocalStat(local_stat) = stat else {
            continue;
        };
        let names: Vec<_> = local_stat
            .get_local_name_list()
            .filter_map(|n| n.get_name_token().map(|t| t.get_name_text().to_string()))
            .collect();
        let values: Vec<_> = local_stat.get_value_exprs().collect();
        for (i, name) in names.iter().enumerate() {
            if name != local_name {
                continue;
            }
            let Some(value) = values.get(i) else {
                continue;
            };
            if let LuaExpr::CallExpr(call) = value
                && let Some(info) = class_name_create_call_info(params, call)
            {
                if found.is_some() {
                    return None;
                }
                found = Some(info);
            } else {
                return None;
            }
        }
    }
    found
}

fn resolve_index_to_create_call(
    params: &[String],
    block: &LuaBlock,
    index_expr: &LuaIndexExpr,
) -> Option<ClassNameCreateCall> {
    let prefix = index_expr.get_prefix_expr()?;
    let table_name = expr_name_text(&prefix)?;
    let field_name = index_key_name(index_expr)?;

    let mut found: Option<ClassNameCreateCall> = None;
    for stat in block.get_stats() {
        let LuaStat::AssignStat(assign) = &stat else {
            continue;
        };
        let (vars, values) = assign.get_var_and_expr_list();
        for (i, var) in vars.iter().enumerate() {
            let LuaVarExpr::IndexExpr(var_index) = var else {
                continue;
            };
            let Some(var_prefix) = var_index.get_prefix_expr() else {
                continue;
            };
            if expr_name_text(&var_prefix).as_deref() != Some(table_name.as_str()) {
                continue;
            }
            if index_key_name(var_index).as_deref() != Some(field_name.as_str()) {
                continue;
            }
            let Some(value) = values.get(i) else {
                continue;
            };
            if let LuaExpr::CallExpr(call) = value
                && let Some(info) = class_name_create_call_info(params, call)
            {
                if found.is_some() {
                    return None;
                }
                found = Some(info);
            } else {
                return None;
            }
        }
    }
    found
}

fn index_key_name(index_expr: &LuaIndexExpr) -> Option<String> {
    match index_expr.get_index_key()? {
        LuaIndexKey::Name(name) => Some(name.get_name_text().to_string()),
        LuaIndexKey::String(s) => Some(s.get_value()),
        _ => None,
    }
}

/// A call forwarding parameters as class names, optionally with a literal prefix.
fn class_name_create_call_info(
    params: &[String],
    call: &LuaCallExpr,
) -> Option<ClassNameCreateCall> {
    let forwarded = call
        .get_args_list()?
        .get_args()
        .enumerate()
        .filter_map(|(arg_idx, arg)| {
            let (prefix, name) = match arg {
                LuaExpr::BinaryExpr(binary)
                    if binary.get_op_token()?.get_op() == BinaryOperator::OpConcat =>
                {
                    let (LuaExpr::LiteralExpr(lit), right) = binary.get_exprs()? else {
                        return None;
                    };
                    let LuaLiteralToken::String(prefix) = lit.get_literal()? else {
                        return None;
                    };
                    (prefix.get_value().into(), expr_name_text(&right)?)
                }
                _ => (smol_str::SmolStr::default(), expr_name_text(&arg)?),
            };
            Some((
                params.iter().position(|param| *param == name)?,
                arg_idx,
                prefix,
            ))
        })
        .collect::<Vec<_>>();
    (!forwarded.is_empty()).then(|| ClassNameCreateCall {
        call_range: call.get_range(),
        forwarded,
        receiver_call: None,
    })
}

fn classname_param_is_tainted(
    block: &LuaBlock,
    return_stat: &LuaReturnStat,
    param_name: &str,
) -> bool {
    let return_start = return_stat.get_range().start();
    for stat in block.get_stats() {
        if stat.get_range().start() >= return_start {
            break;
        }
        if let LuaStat::AssignStat(assign) = &stat {
            let (vars, values) = assign.get_var_and_expr_list();
            for (i, var) in vars.iter().enumerate() {
                if var_source_text(var) != param_name {
                    continue;
                }
                let Some(value) = values.get(i) else {
                    return true;
                };
                if !is_or_string_default_assign(value, param_name) {
                    return true;
                }
            }
        } else if let LuaStat::LocalStat(local_stat) = &stat {
            if local_stat
                .get_local_name_list()
                .filter_map(|n| n.get_name_token())
                .any(|t| t.get_name_text() == param_name)
            {
                return true;
            }
        }
    }
    false
}

fn is_or_string_default_assign(expr: &LuaExpr, param_name: &str) -> bool {
    let LuaExpr::BinaryExpr(bin) = expr else {
        return false;
    };
    if bin.get_op_token().map(|t| t.get_op()) != Some(BinaryOperator::OpOr) {
        return false;
    }
    let Some((left, right)) = bin.get_exprs() else {
        return false;
    };
    if expr_name_text(&left).as_deref() != Some(param_name) {
        return false;
    }
    matches!(
        right,
        LuaExpr::LiteralExpr(lit) if matches!(lit.get_literal(), Some(LuaLiteralToken::String(_)))
    )
}

fn analyze_falsy_param_nil_free_return_slots(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let params = closure
        .get_params_list()?
        .get_params()
        .filter_map(|param| {
            param
                .get_name_token()
                .map(|name| name.get_name_text().to_string())
        })
        .collect::<Vec<_>>();
    let block = closure.get_block()?;

    for stat in block.get_stats() {
        let LuaStat::IfStat(if_stat) = stat else {
            continue;
        };
        if let Some((falsy_param_idx, aliased_param_idx, return_slot)) =
            falsy_param_return_alias(&params, &block, &if_stat)
        {
            analyzer.write(StatementWrite::Signature {
                signature_id: *signature_id,
                change: SignatureChange::FalsyParamReturnAlias {
                    falsy_param_idx,
                    aliased_param_idx,
                    return_slot,
                },
            });
        }
        let Some(condition) = if_stat.get_condition_expr() else {
            continue;
        };
        let Some(param_name) = expr_name_text(&condition) else {
            continue;
        };
        let Some(param_idx) = params.iter().position(|param| param == &param_name) else {
            continue;
        };
        if let Some(return_slot) =
            falsy_param_nil_free_return_slot(analyzer, closure, &block, &if_stat, &param_name)
        {
            analyzer.write(StatementWrite::Signature {
                signature_id: *signature_id,
                change: SignatureChange::FalsyParamNilFreeReturnSlot {
                    param_idx,
                    return_slot,
                },
            });
        }
    }

    for (param_idx, param_name) in params.iter().enumerate() {
        if return_call_is_nil_free_when_param_falsy(
            analyzer, &params, &block, param_idx, param_name,
        ) {
            analyzer.write(StatementWrite::Signature {
                signature_id: *signature_id,
                change: SignatureChange::FalsyParamNilFreeReturnSlot {
                    param_idx,
                    return_slot: 0,
                },
            });
        }
    }

    Some(())
}

fn return_call_is_nil_free_when_param_falsy(
    analyzer: &mut LuaAnalyzer,
    params: &[String],
    block: &LuaBlock,
    param_idx: usize,
    param_name: &str,
) -> bool {
    let mut stats = block.get_stats();
    let Some(LuaStat::ReturnStat(return_stat)) = stats.next() else {
        return false;
    };
    if stats.next().is_some() {
        return false;
    }
    let exprs = return_stat.get_expr_list().collect::<Vec<_>>();
    let [LuaExpr::CallExpr(call_expr)] = exprs.as_slice() else {
        return false;
    };
    let Some(prefix) = call_expr.get_prefix_expr() else {
        return false;
    };
    let typ_dbg = infer_expr(
        &analyzer.db,
        analyzer
            .context
            .infer_manager
            .get_infer_cache(analyzer.file_id),
        prefix,
    );
    let Ok(LuaType::Signature(signature_id)) = typ_dbg else {
        return false;
    };
    let Some(signature) = analyzer.db.get_signature_index().get(&signature_id) else {
        return false;
    };
    let is_colon_define = signature.is_colon_define;
    let alias_facts = signature.falsy_param_return_aliases().to_vec();
    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();

    alias_facts.iter().any(|fact| {
        fact.return_slot == 0
            && call_arg_for_param_signature(call_expr, is_colon_define, &args, fact.falsy_param_idx)
                .and_then(|arg| expr_name_text(&arg))
                .is_some_and(|arg_name| {
                    arg_name == param_name && params.get(param_idx) == Some(&arg_name)
                })
            && call_arg_for_param_signature(
                call_expr,
                is_colon_define,
                &args,
                fact.aliased_param_idx,
            )
            .is_some_and(|arg| expr_is_proven_non_nil(analyzer, &arg))
    })
}

fn call_arg_for_param_signature(
    call_expr: &LuaCallExpr,
    is_colon_define: bool,
    args: &[LuaExpr],
    param_idx: usize,
) -> Option<LuaExpr> {
    match (is_colon_define, call_expr.is_colon_call()) {
        (true, false) => args.get(param_idx.checked_add(1)?).cloned(),
        (false, true) if param_idx == 0 => call_expr.get_prefix_expr(),
        (false, true) => args.get(param_idx.checked_sub(1)?).cloned(),
        _ => args.get(param_idx).cloned(),
    }
}

fn falsy_param_return_alias(
    params: &[String],
    block: &LuaBlock,
    if_stat: &LuaIfStat,
) -> Option<(usize, usize, usize)> {
    if if_stat.get_else_if_clause_list().next().is_some() || if_stat.get_else_clause().is_some() {
        return None;
    }
    let condition = if_stat.get_condition_expr()?;
    let LuaExpr::UnaryExpr(unary_expr) = condition else {
        return None;
    };
    if unary_expr.get_op_token()?.get_op() != UnaryOperator::OpNot {
        return None;
    }
    let falsy_param_name = expr_name_text(&unary_expr.get_expr()?)?;
    let falsy_param_idx = params.iter().position(|param| param == &falsy_param_name)?;

    let branch_block = if_stat.get_block()?;
    let mut branch_stats = branch_block.get_stats();
    let Some(LuaStat::ReturnStat(return_stat)) = branch_stats.next() else {
        return None;
    };
    if branch_stats.next().is_some() {
        return None;
    }
    let exprs = return_stat.get_expr_list().collect::<Vec<_>>();
    if exprs.len() != 1 {
        return None;
    }
    let aliased_param_name = expr_name_text(&exprs[0])?;
    let aliased_param_idx = params
        .iter()
        .position(|param| param == &aliased_param_name)?;

    if !pre_guard_statements_are_harmless_for_alias(
        block,
        if_stat.get_range().start(),
        &falsy_param_name,
        &aliased_param_name,
    ) {
        return None;
    }

    Some((falsy_param_idx, aliased_param_idx, 0))
}

fn pre_guard_statements_are_harmless_for_alias(
    block: &LuaBlock,
    before: TextSize,
    falsy_param_name: &str,
    aliased_param_name: &str,
) -> bool {
    block.get_stats().all(|stat| {
        stat.get_range().start() >= before
            || pre_guard_statement_is_harmless_for_alias(
                &stat,
                falsy_param_name,
                aliased_param_name,
            )
    })
}

fn pre_guard_statement_is_harmless_for_alias(
    stat: &LuaStat,
    falsy_param_name: &str,
    aliased_param_name: &str,
) -> bool {
    if stat_may_write_name(stat, falsy_param_name)
        || stat_may_write_name(stat, aliased_param_name)
        || stat_may_define_closure(stat)
        || stat_contains_immediately_executed_call(stat)
    {
        return false;
    }

    matches!(
        stat,
        LuaStat::LocalStat(_) | LuaStat::AssignStat(_) | LuaStat::EmptyStat(_)
    )
}

fn stat_may_define_closure(stat: &LuaStat) -> bool {
    matches!(stat, LuaStat::LocalFuncStat(_) | LuaStat::FuncStat(_))
        || stat.descendants::<LuaClosureExpr>().next().is_some()
}

fn stat_contains_immediately_executed_call(stat: &LuaStat) -> bool {
    if match stat {
        LuaStat::AssignStat(assign) => assign
            .get_var_and_expr_list()
            .1
            .iter()
            .any(expr_contains_immediately_executed_call),
        LuaStat::LocalStat(local_stat) => local_stat
            .get_value_exprs()
            .any(|expr| expr_contains_immediately_executed_call(&expr)),
        LuaStat::CallExprStat(_) => true,
        _ => false,
    } {
        return true;
    }

    let stat_range = stat.get_range();
    stat.descendants::<LuaCallExpr>()
        .any(|call| !node_is_inside_nested_closure(&call, stat_range))
}

fn falsy_param_nil_free_return_slot(
    analyzer: &mut LuaAnalyzer,
    closure: &LuaClosureExpr,
    block: &LuaBlock,
    if_stat: &LuaIfStat,
    param_name: &str,
) -> Option<usize> {
    if if_stat.get_else_if_clause_list().next().is_some() || if_stat.get_else_clause().is_some() {
        return None;
    }
    if param_is_assigned_before(block, param_name, if_stat.get_range().start()) {
        return None;
    }

    let return_stats = closure_own_return_stats(analyzer, closure, block);
    let reachable_returns = return_stats
        .iter()
        .filter(|return_stat| !return_is_inside_stat(return_stat, if_stat))
        .collect::<Vec<_>>();
    if reachable_returns.is_empty() {
        return None;
    }

    let mut proven_slot = None;
    for return_stat in reachable_returns {
        if param_is_assigned_between(
            block,
            param_name,
            if_stat.get_range().start(),
            return_stat.get_range().start(),
        ) {
            return None;
        }
        let exprs = return_stat.get_expr_list().collect::<Vec<_>>();
        let slot = proven_slot.unwrap_or(1);
        let LuaExpr::NameExpr(_) = exprs.get(slot)? else {
            return None;
        };
        let local_name = expr_name_text(&exprs[slot])?;
        if !local_is_proven_non_nil_on_falsy_path(
            analyzer,
            block,
            if_stat,
            return_stat,
            &local_name,
        ) {
            return None;
        }
        proven_slot = Some(slot);
    }

    proven_slot
}

fn return_is_inside_stat(return_stat: &LuaReturnStat, stat: &LuaIfStat) -> bool {
    let return_range = return_stat.get_range();
    let stat_range = stat.get_range();
    return_range.start() >= stat_range.start() && return_range.end() <= stat_range.end()
}

fn param_is_assigned_before(block: &LuaBlock, param_name: &str, before: TextSize) -> bool {
    block
        .get_stats()
        .any(|stat| stat.get_range().start() < before && stat_may_write_name(&stat, param_name))
}

fn param_is_assigned_between(
    block: &LuaBlock,
    param_name: &str,
    after: TextSize,
    before: TextSize,
) -> bool {
    block.get_stats().any(|stat| {
        let start = stat.get_range().start();
        start > after && start < before && stat_may_write_name(&stat, param_name)
    })
}

fn local_is_proven_non_nil_on_falsy_path(
    analyzer: &mut LuaAnalyzer,
    block: &LuaBlock,
    if_stat: &LuaIfStat,
    return_stat: &LuaReturnStat,
    local_name: &str,
) -> bool {
    let mut proven = false;
    for stat in block.get_stats() {
        if stat.get_range().start() >= return_stat.get_range().start() {
            break;
        }
        if stat.get_range().start() >= if_stat.get_range().start()
            && stat.get_range().end() <= if_stat.get_range().end()
        {
            continue;
        }
        if proven
            && (stat_contains_immediately_executed_call(&stat) || stat_may_define_closure(&stat))
        {
            return false;
        }
        if stat_may_write_name(&stat, local_name) && !stat_writes_name(&stat, local_name) {
            return false;
        }
        if stat_writes_name(&stat, local_name) {
            proven = stat_assigns_name_non_nil(analyzer, &stat, local_name);
        }
    }
    proven
}

fn stat_writes_name(stat: &LuaStat, name: &str) -> bool {
    match stat {
        LuaStat::AssignStat(assign) => assign
            .get_var_and_expr_list()
            .0
            .into_iter()
            .any(|var| var_source_text(&var) == name),
        LuaStat::LocalStat(local_stat) => local_stat
            .get_local_name_list()
            .filter_map(|local| local.get_name_token())
            .any(|token| token.get_name_text() == name),
        _ => false,
    }
}

fn stat_may_write_name(stat: &LuaStat, name: &str) -> bool {
    if stat_writes_name(stat, name) {
        return true;
    }

    let stat_range = stat.get_range();
    stat.descendants::<LuaAssignStat>().any(|assign| {
        !node_is_inside_nested_closure(&assign, stat_range)
            && assign
                .get_var_and_expr_list()
                .0
                .into_iter()
                .any(|var| var_source_text(&var) == name)
    }) || stat.descendants::<LuaLocalStat>().any(|local_stat| {
        !node_is_inside_nested_closure(&local_stat, stat_range)
            && local_stat
                .get_local_name_list()
                .filter_map(|local| local.get_name_token())
                .any(|token| token.get_name_text() == name)
    })
}

fn node_is_inside_nested_closure<N: LuaAstNode>(node: &N, outer_range: TextRange) -> bool {
    node.syntax()
        .ancestors()
        .filter_map(LuaClosureExpr::cast)
        .any(|closure| {
            let range = closure.get_range();
            range.start() >= outer_range.start() && range.end() <= outer_range.end()
        })
}

fn stat_assigns_name_non_nil(analyzer: &mut LuaAnalyzer, stat: &LuaStat, name: &str) -> bool {
    match stat {
        LuaStat::AssignStat(assign) => {
            let (vars, exprs) = assign.get_var_and_expr_list();
            vars.into_iter()
                .position(|var| var_source_text(&var) == name)
                .is_some_and(|idx| {
                    exprs
                        .get(idx)
                        .is_some_and(|expr| expr_is_proven_non_nil(analyzer, expr))
                })
        }
        LuaStat::LocalStat(local_stat) => local_stat
            .get_local_name_list()
            .position(|local| {
                local
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == name)
            })
            .is_some_and(|idx| {
                local_stat
                    .get_value_exprs()
                    .nth(idx)
                    .is_some_and(|expr| expr_is_proven_non_nil(analyzer, &expr))
            }),
        _ => false,
    }
}

fn expr_is_proven_non_nil(analyzer: &mut LuaAnalyzer, expr: &LuaExpr) -> bool {
    if let LuaExpr::CallExpr(call_expr) = expr
        && call_expr_is_known_nil_free_for_falsy_args(analyzer, call_expr)
    {
        return true;
    }
    if let LuaExpr::BinaryExpr(binary_expr) = expr
        && binary_expr.get_op_token().map(|op| op.get_op()) == Some(BinaryOperator::OpOr)
        && let Some((_, right)) = binary_expr.get_exprs()
        && expr_is_proven_non_nil(analyzer, &right)
    {
        return true;
    }
    if matches!(expr, LuaExpr::BinaryExpr(_)) {
        return false;
    }
    if matches!(expr, LuaExpr::LiteralExpr(_) | LuaExpr::TableExpr(_)) {
        return expr_is_syntactically_non_nil(expr);
    }
    infer_expr(
        &analyzer.db,
        analyzer
            .context
            .infer_manager
            .get_infer_cache(analyzer.file_id),
        expr.clone(),
    )
    .is_ok_and(|typ| !typ.is_nullable() && !may_hold_unknown(&typ))
}

/// Whether some alternative of `typ` is `unknown`, which proves nothing.
fn may_hold_unknown(typ: &LuaType) -> bool {
    match typ {
        LuaType::Unknown => true,
        LuaType::Union(union) => union.types().any(|typ| typ.is_unknown()),
        _ => false,
    }
}

fn call_expr_is_known_nil_free_for_falsy_args(
    analyzer: &mut LuaAnalyzer,
    call_expr: &LuaCallExpr,
) -> bool {
    let Some(prefix) = call_expr.get_prefix_expr() else {
        return false;
    };
    let Ok(LuaType::Signature(signature_id)) = infer_expr(
        &analyzer.db,
        analyzer
            .context
            .infer_manager
            .get_infer_cache(analyzer.file_id),
        prefix,
    ) else {
        return false;
    };
    let Some(signature) = analyzer.db.get_signature_index().get(&signature_id) else {
        return false;
    };
    let is_colon_define = signature.is_colon_define;
    let facts = signature.falsy_param_nil_free_return_slots().to_vec();
    let args = call_expr
        .get_args_list()
        .map(|args| args.get_args().collect::<Vec<_>>())
        .unwrap_or_default();

    facts.iter().any(|fact| {
        fact.return_slot == 0
            && call_arg_for_param_signature(call_expr, is_colon_define, &args, fact.param_idx)
                .map(|arg| {
                    infer_expr(
                        &analyzer.db,
                        analyzer
                            .context
                            .infer_manager
                            .get_infer_cache(analyzer.file_id),
                        arg,
                    )
                    .is_ok_and(|typ| typ.is_always_falsy())
                })
                .unwrap_or(true)
    })
}

fn analyze_nil_return_guard_params(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let params = closure
        .get_params_list()?
        .get_params()
        .filter_map(|param| {
            param
                .get_name_token()
                .map(|name| name.get_name_text().to_string())
        })
        .collect::<Vec<_>>();
    let block = closure.get_block()?;
    if let Some(indices) = compound_entry_nil_guard(analyzer, &block, &params) {
        for param_idx in indices {
            analyzer.write(StatementWrite::Signature {
                signature_id: *signature_id,
                change: SignatureChange::NilReturnGuardParam(param_idx),
            });
        }
        return Some(());
    }

    let mut guard_param_indices = Vec::new();
    let mut guard_return_ranges = Vec::new();
    for stat in block.get_stats() {
        let LuaStat::IfStat(if_stat) = stat else {
            continue;
        };
        let Some(param_name) = nil_return_guard_param_name(&if_stat) else {
            continue;
        };
        let Some(param_idx) = params.iter().position(|param| param == &param_name) else {
            continue;
        };

        guard_param_indices.push(param_idx);
        if let Some(return_stat) = nil_return_guard_return_stat(&if_stat) {
            guard_return_ranges.push(return_stat.get_range());
        }
    }

    if guard_param_indices.is_empty()
        || !non_guard_returns_are_proven_non_nil(analyzer, closure, &block, &guard_return_ranges)
    {
        return Some(());
    }

    for param_idx in guard_param_indices {
        analyzer.write(StatementWrite::Signature {
            signature_id: *signature_id,
            change: SignatureChange::NilReturnGuardParam(param_idx),
        });
    }

    Some(())
}

/// A wrapper can return nil only when one of several inputs is falsy.
/// Require an entry guard and a direct tail return: no prior writes, shadowing,
/// fallthrough, or alternative exit can invalidate the call-site proof.
fn compound_entry_nil_guard(
    analyzer: &mut LuaAnalyzer,
    block: &LuaBlock,
    params: &[String],
) -> Option<Vec<usize>> {
    let mut stats = block.get_stats();
    let LuaStat::IfStat(guard) = stats.next()? else {
        return None;
    };
    let LuaStat::ReturnStat(tail) = stats.next()? else {
        return None;
    };
    if stats.next().is_some()
        || guard.get_else_if_clause_list().next().is_some()
        || guard.get_else_clause().is_some()
    {
        return None;
    }

    let condition = guard.get_condition_expr()?;
    let LuaExpr::BinaryExpr(_) = &condition else {
        return None;
    };
    let mut indices = Vec::new();
    collect_compound_nil_guard_params(&condition, params, &mut indices)?;

    // Statements on this path run only when the guard fails at the call site.
    let LuaStat::ReturnStat(early) = guard.get_block()?.get_stats().last()? else {
        return None;
    };
    if early.get_expr_list().next().is_some() {
        return None;
    }

    let return_expr = tail.get_expr_list().next()?;
    let typ = infer_expr(
        analyzer.db,
        analyzer
            .context
            .infer_manager
            .get_infer_cache(analyzer.file_id),
        return_expr,
    )
    .ok()?;
    // Unknown or deferred aliases cannot prove the normal return is non-nil.
    let typ = crate::get_real_type(analyzer.db, &typ)?;
    let proven = match typ {
        LuaType::Ref(id) | LuaType::Def(id) => analyzer
            .db
            .get_type_index()
            .get_type_decl(id)
            .is_some_and(|decl| decl.is_class()),
        LuaType::Table | LuaType::TableConst(_) | LuaType::Object(_) => true,
        typ => typ.is_number() || typ.is_string() || typ.is_boolean(),
    };
    proven.then_some(indices)
}

fn collect_compound_nil_guard_params(
    condition: &LuaExpr,
    params: &[String],
    indices: &mut Vec<usize>,
) -> Option<()> {
    match condition {
        LuaExpr::ParenExpr(paren) => {
            collect_compound_nil_guard_params(&paren.get_expr()?, params, indices)
        }
        LuaExpr::BinaryExpr(binary) if binary.get_op_token()?.get_op() == BinaryOperator::OpOr => {
            let (left, right) = binary.get_exprs()?;
            collect_compound_nil_guard_params(&left, params, indices)?;
            collect_compound_nil_guard_params(&right, params, indices)
        }
        LuaExpr::UnaryExpr(unary) if unary.get_op_token()?.get_op() == UnaryOperator::OpNot => {
            let name = expr_name_text(&unary.get_expr()?)?;
            let idx = params.iter().position(|param| *param == name)?;
            if indices.contains(&idx) || params[idx + 1..].contains(&name) {
                return None;
            }
            indices.push(idx);
            Some(())
        }
        _ => None,
    }
}

fn nil_return_guard_param_name(if_stat: &LuaIfStat) -> Option<String> {
    nil_return_guard_return_stat(if_stat)?;

    let LuaExpr::UnaryExpr(unary_expr) = if_stat.get_condition_expr()? else {
        return None;
    };
    if unary_expr.get_op_token()?.get_op() != UnaryOperator::OpNot {
        return None;
    }
    expr_name_text(&unary_expr.get_expr()?)
}

fn nil_return_guard_return_stat(if_stat: &LuaIfStat) -> Option<LuaReturnStat> {
    if if_stat.get_else_if_clause_list().next().is_some() || if_stat.get_else_clause().is_some() {
        return None;
    }

    let block = if_stat.get_block()?;
    let mut stats = block.get_stats();
    let Some(LuaStat::ReturnStat(return_stat)) = stats.next() else {
        return None;
    };

    if stats.next().is_none() && return_stat.get_expr_list().next().is_none() {
        Some(return_stat)
    } else {
        None
    }
}

fn non_guard_returns_are_proven_non_nil(
    analyzer: &mut LuaAnalyzer,
    closure: &LuaClosureExpr,
    block: &LuaBlock,
    guard_return_ranges: &[TextRange],
) -> bool {
    let mut saw_non_guard_return = false;
    let return_stats = closure_own_return_stats(analyzer, closure, block);
    for return_stat in return_stats.iter() {
        if guard_return_ranges.contains(&return_stat.get_range()) {
            continue;
        }

        saw_non_guard_return = true;
        let Some(first_expr) = return_stat.get_expr_list().next() else {
            return false;
        };
        if matches!(
            first_expr.clone(),
            LuaExpr::LiteralExpr(ref literal_expr)
                if matches!(literal_expr.get_literal(), Some(LuaLiteralToken::Nil(_)))
        ) {
            return false;
        }
        if matches!(first_expr, LuaExpr::IndexExpr(_))
            && expr_contains_immediately_executed_call(&first_expr)
        {
            return false;
        }

        if return_index_expr_proven_non_nil_by_prior_branch(
            closure,
            block,
            &return_stat,
            &first_expr,
        ) {
            continue;
        }
        if return_index_expr_has_matching_initializer_branch(
            closure,
            block,
            &return_stat,
            &first_expr,
        ) {
            return false;
        }

        let Ok(ret_type) = infer_expr(
            &analyzer.db,
            analyzer
                .context
                .infer_manager
                .get_infer_cache(analyzer.file_id),
            first_expr.clone(),
        ) else {
            return false;
        };
        if ret_type.is_nullable() {
            return false;
        }
    }

    saw_non_guard_return
}

fn return_index_expr_proven_non_nil_by_prior_branch(
    closure: &LuaClosureExpr,
    block: &LuaBlock,
    return_stat: &LuaReturnStat,
    return_expr: &LuaExpr,
) -> bool {
    if !matches!(return_expr, LuaExpr::IndexExpr(_)) {
        return false;
    }
    if expr_contains_immediately_executed_call(return_expr) {
        return false;
    }

    let return_text = expr_source_text(return_expr);
    for stat in block.get_stats() {
        if stat.get_range().start() >= return_stat.get_range().start() {
            break;
        }

        let LuaStat::IfStat(if_stat) = stat else {
            continue;
        };
        if !if_block_directly_assigns_non_nil_expr(&if_stat, &return_text) {
            continue;
        }

        let Some(condition_expr) = if_stat.get_condition_expr() else {
            continue;
        };
        if negated_condition_proves_index_exists(closure, &condition_expr, &return_text) {
            if intervening_statement_mutates_index(
                block,
                if_stat.get_range().end(),
                return_stat.get_range().start(),
                return_expr,
                &return_text,
            ) {
                continue;
            }

            return true;
        }
    }

    false
}

fn return_index_expr_has_matching_initializer_branch(
    closure: &LuaClosureExpr,
    block: &LuaBlock,
    return_stat: &LuaReturnStat,
    return_expr: &LuaExpr,
) -> bool {
    if !matches!(return_expr, LuaExpr::IndexExpr(_)) {
        return false;
    }

    let return_text = expr_source_text(return_expr);
    for stat in block.get_stats() {
        if stat.get_range().start() >= return_stat.get_range().start() {
            break;
        }

        let LuaStat::IfStat(if_stat) = stat else {
            continue;
        };
        if !if_block_directly_assigns_expr(&if_stat, &return_text) {
            continue;
        }

        let Some(condition_expr) = if_stat.get_condition_expr() else {
            continue;
        };
        if negated_condition_proves_index_exists(closure, &condition_expr, &return_text) {
            return true;
        }
    }

    false
}

fn intervening_statement_mutates_index(
    block: &LuaBlock,
    after: TextSize,
    before: TextSize,
    index_expr: &LuaExpr,
    index_expr_text: &str,
) -> bool {
    let dependency_names = index_expr_dependency_names(index_expr);
    for stat in block.get_stats() {
        let range = stat.get_range();
        if range.start() <= after || range.start() >= before {
            continue;
        }

        match stat {
            LuaStat::AssignStat(assign) => {
                let (_, exprs) = assign.get_var_and_expr_list();
                if exprs.iter().any(expr_contains_immediately_executed_call) {
                    return true;
                }

                let (vars, _) = assign.get_var_and_expr_list();
                if vars.into_iter().any(|var| {
                    written_expr_invalidates_index(
                        &var_source_text(&var),
                        index_expr_text,
                        &dependency_names,
                    )
                }) {
                    return true;
                }
            }
            LuaStat::LocalStat(local_stat) => {
                if local_stat
                    .get_value_exprs()
                    .any(|expr| expr_contains_immediately_executed_call(&expr))
                {
                    return true;
                }

                if local_stat
                    .get_local_name_list()
                    .filter_map(|name| name.get_name_token())
                    .map(|name| name.get_name_text().to_string())
                    .any(|name| dependency_names.iter().any(|dep| dep == &name))
                {
                    return true;
                }
            }
            LuaStat::IfStat(if_stat) => {
                if !if_stat_is_harmless_between_guard_and_return(
                    &if_stat,
                    index_expr_text,
                    &dependency_names,
                ) {
                    return true;
                }
            }
            LuaStat::EmptyStat(_) => {}
            _ => return true,
        }
    }

    false
}

fn if_stat_is_harmless_between_guard_and_return(
    if_stat: &LuaIfStat,
    index_expr_text: &str,
    dependency_names: &[String],
) -> bool {
    if if_stat.get_else_if_clause_list().next().is_some() || if_stat.get_else_clause().is_some() {
        return false;
    }
    if if_stat
        .get_condition_expr()
        .is_none_or(|condition| expr_contains_immediately_executed_call(&condition))
    {
        return false;
    }
    let Some(block) = if_stat.get_block() else {
        return false;
    };

    block.get_stats().all(|stat| {
        direct_stat_is_harmless_between_guard_and_return(&stat, index_expr_text, dependency_names)
    })
}

fn direct_stat_is_harmless_between_guard_and_return(
    stat: &LuaStat,
    index_expr_text: &str,
    dependency_names: &[String],
) -> bool {
    match stat {
        LuaStat::AssignStat(assign) => {
            let (vars, exprs) = assign.get_var_and_expr_list();
            !exprs.iter().any(expr_contains_immediately_executed_call)
                && !vars.into_iter().any(|var| {
                    written_expr_invalidates_index(
                        &var_source_text(&var),
                        index_expr_text,
                        dependency_names,
                    )
                })
        }
        LuaStat::LocalStat(local_stat) => {
            !local_stat
                .get_value_exprs()
                .any(|expr| expr_contains_immediately_executed_call(&expr))
                && !local_stat
                    .get_local_name_list()
                    .filter_map(|name| name.get_name_token())
                    .map(|name| name.get_name_text().to_string())
                    .any(|name| dependency_names.iter().any(|dep| dep == &name))
        }
        LuaStat::CallExprStat(call_stat) => call_stat
            .get_call_expr()
            .is_some_and(|call_expr| call_is_harmless_setmetatable(&call_expr, index_expr_text)),
        LuaStat::EmptyStat(_) => true,
        _ => false,
    }
}

fn call_is_harmless_setmetatable(call_expr: &LuaCallExpr, index_expr_text: &str) -> bool {
    if call_expr
        .get_prefix_expr()
        .is_none_or(|prefix| expr_source_text(&prefix) != "setmetatable")
    {
        return false;
    }
    let Some(args) = call_expr.get_args_list() else {
        return false;
    };
    let args = args.get_args().collect::<Vec<_>>();
    args.first()
        .is_some_and(|arg| expr_source_text(arg) == index_expr_text)
        && args
            .iter()
            .skip(1)
            .all(|arg| !expr_contains_immediately_executed_call(arg))
}

fn expr_contains_immediately_executed_call(expr: &LuaExpr) -> bool {
    let expr_range = expr.get_range();
    matches!(expr, LuaExpr::CallExpr(_))
        || expr
            .descendants::<LuaCallExpr>()
            .any(|call_expr| !call_is_inside_nested_closure_expr(&call_expr, expr_range))
}

fn call_is_inside_nested_closure_expr(call_expr: &LuaCallExpr, expr_range: TextRange) -> bool {
    call_expr.ancestors::<LuaClosureExpr>().any(|closure| {
        let closure_range = closure.get_range();
        closure_range.start() >= expr_range.start() && closure_range.end() <= expr_range.end()
    })
}

fn written_expr_invalidates_index(
    written_text: &str,
    index_expr_text: &str,
    dependency_names: &[String],
) -> bool {
    written_text == index_expr_text
        || index_expr_text
            .strip_prefix(written_text)
            .is_some_and(|suffix| suffix.starts_with('.') || suffix.starts_with('['))
        || dependency_names.iter().any(|name| name == written_text)
}

fn index_expr_dependency_names(expr: &LuaExpr) -> Vec<String> {
    let mut names = Vec::new();
    collect_index_expr_dependency_names(expr, &mut names);
    names
}

fn collect_index_expr_dependency_names(expr: &LuaExpr, names: &mut Vec<String>) {
    match expr {
        LuaExpr::NameExpr(_) => names.push(expr_source_text(expr)),
        LuaExpr::IndexExpr(index_expr) => {
            if let Some(prefix_expr) = index_expr.get_prefix_expr() {
                collect_index_expr_dependency_names(&prefix_expr, names);
            }
            if let Some(LuaIndexKey::Expr(key_expr)) = index_expr.get_index_key() {
                collect_index_expr_dependency_names(&key_expr, names);
            }
        }
        _ => {}
    }
}

fn if_block_directly_assigns_non_nil_expr(if_stat: &LuaIfStat, expr_text: &str) -> bool {
    if if_stat.get_else_if_clause_list().next().is_some() || if_stat.get_else_clause().is_some() {
        return false;
    }

    let Some(block) = if_stat.get_block() else {
        return false;
    };
    let mut stats = block.get_stats();
    let Some(LuaStat::AssignStat(assign)) = stats.next() else {
        return false;
    };
    if stats.next().is_some() {
        return false;
    }

    let (vars, exprs) = assign.get_var_and_expr_list();
    if vars.len() != 1 || exprs.len() != 1 {
        return false;
    }

    var_source_text(&vars[0]) == expr_text && expr_is_syntactically_non_nil(&exprs[0])
}

fn if_block_directly_assigns_expr(if_stat: &LuaIfStat, expr_text: &str) -> bool {
    if if_stat.get_else_if_clause_list().next().is_some() || if_stat.get_else_clause().is_some() {
        return false;
    }

    let Some(block) = if_stat.get_block() else {
        return false;
    };
    let mut stats = block.get_stats();
    let Some(LuaStat::AssignStat(assign)) = stats.next() else {
        return false;
    };
    if stats.next().is_some() {
        return false;
    }

    let (vars, exprs) = assign.get_var_and_expr_list();
    vars.len() == 1 && exprs.len() == 1 && var_source_text(&vars[0]) == expr_text
}

fn negated_condition_proves_index_exists(
    closure: &LuaClosureExpr,
    condition_expr: &LuaExpr,
    index_expr_text: &str,
) -> bool {
    let LuaExpr::UnaryExpr(unary_expr) = condition_expr else {
        return false;
    };
    if unary_expr
        .get_op_token()
        .is_none_or(|op| op.get_op() != UnaryOperator::OpNot)
    {
        return false;
    }

    match unary_expr.get_expr() {
        Some(expr) if expr_source_text(&expr) == index_expr_text => true,
        Some(LuaExpr::CallExpr(call_expr)) => {
            predicate_call_proves_index_exists(closure, &call_expr, index_expr_text)
        }
        _ => false,
    }
}

fn predicate_call_proves_index_exists(
    closure: &LuaClosureExpr,
    call_expr: &LuaCallExpr,
    index_expr_text: &str,
) -> bool {
    if call_expr.is_colon_call() {
        return false;
    }

    let Some(prefix_expr) = call_expr.get_prefix_expr() else {
        return false;
    };
    let predicate_path = expr_source_text(&prefix_expr);

    let Some(root) = closure.syntax().ancestors().last() else {
        return false;
    };

    let matching_predicates = root
        .descendants_of::<LuaFuncStat>()
        .filter(|func_stat| func_stat.ancestors::<LuaClosureExpr>().next().is_none())
        .filter(|func_stat| !func_stat_is_colon_defined(func_stat))
        .filter(|func_stat| {
            func_stat
                .get_func_name()
                .and_then(|name| name.get_access_path().map(|path| path.to_string()))
                .as_deref()
                == Some(predicate_path.as_str())
        })
        .filter_map(|func_stat| func_stat.get_closure())
        .collect::<Vec<_>>();

    if matching_predicates.len() != 1 {
        return false;
    }

    predicate_returns_index_non_nil(&matching_predicates[0], call_expr, index_expr_text)
}

fn func_stat_is_colon_defined(func_stat: &LuaFuncStat) -> bool {
    matches!(
        func_stat.get_func_name(),
        Some(LuaVarExpr::IndexExpr(index_expr))
            if index_expr.get_index_token().is_some_and(|token| token.is_colon())
    )
}

fn predicate_returns_index_non_nil(
    closure: &LuaClosureExpr,
    call_expr: &LuaCallExpr,
    index_expr_text: &str,
) -> bool {
    let Some(block) = closure.get_block() else {
        return false;
    };
    let substitutions = predicate_param_substitutions(closure, call_expr);

    let mut saw_proving_return = false;
    for return_stat in block.descendants::<LuaReturnStat>().filter(|return_stat| {
        return_stat.ancestors::<LuaClosureExpr>().next().as_ref() == Some(closure)
    }) {
        let Some(return_expr) = return_stat.get_expr_list().next() else {
            continue;
        };
        if expr_is_falsy_literal(&return_expr) {
            continue;
        }
        if !predicate_return_expr_proves_index(return_expr, &substitutions, index_expr_text) {
            return false;
        }
        saw_proving_return = true;
    }

    saw_proving_return
}

fn predicate_return_expr_proves_index(
    return_expr: LuaExpr,
    substitutions: &[(String, String)],
    index_expr_text: &str,
) -> bool {
    let return_text = expr_source_text_with_param_subs(&return_expr, substitutions);
    if return_text == index_expr_text {
        return true;
    }

    let LuaExpr::BinaryExpr(binary_expr) = return_expr else {
        return false;
    };
    if binary_expr
        .get_op_token()
        .is_none_or(|op| op.get_op() != BinaryOperator::OpNe)
    {
        return false;
    }
    let Some((left, right)) = binary_expr.get_exprs() else {
        return false;
    };

    let left_text = expr_source_text_with_param_subs(&left, substitutions);
    let right_text = expr_source_text_with_param_subs(&right, substitutions);

    (left_text == index_expr_text && expr_is_nil(&right))
        || (expr_is_nil(&left) && right_text == index_expr_text)
}

fn predicate_param_substitutions(
    closure: &LuaClosureExpr,
    call_expr: &LuaCallExpr,
) -> Vec<(String, String)> {
    let Some(params) = closure.get_params_list() else {
        return Vec::new();
    };
    let Some(args) = call_expr.get_args_list() else {
        return Vec::new();
    };

    params
        .get_params()
        .filter_map(|param| {
            param
                .get_name_token()
                .map(|name| name.get_name_text().to_string())
        })
        .zip(args.get_args().map(|arg| expr_source_text(&arg)))
        .collect()
}

fn expr_is_nil(expr: &LuaExpr) -> bool {
    matches!(
        expr,
        LuaExpr::LiteralExpr(literal_expr)
            if matches!(literal_expr.get_literal(), Some(LuaLiteralToken::Nil(_)))
    )
}

fn expr_is_syntactically_non_nil(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::TableExpr(_) => !expr_contains_immediately_executed_call(expr),
        LuaExpr::LiteralExpr(literal_expr) => match literal_expr.get_literal() {
            Some(LuaLiteralToken::String(_)) | Some(LuaLiteralToken::Number(_)) => true,
            Some(LuaLiteralToken::Bool(token)) => token.is_true(),
            _ => false,
        },
        _ => false,
    }
}

fn expr_is_falsy_literal(expr: &LuaExpr) -> bool {
    matches!(
        expr,
        LuaExpr::LiteralExpr(literal_expr)
            if matches!(literal_expr.get_literal(), Some(LuaLiteralToken::Nil(_)))
                || matches!(literal_expr.get_literal(), Some(LuaLiteralToken::Bool(ref token)) if !token.is_true())
    )
}

fn expr_source_text(expr: &LuaExpr) -> String {
    expr.syntax()
        .text()
        .to_string()
        .split_whitespace()
        .collect()
}

fn expr_source_text_with_param_subs(expr: &LuaExpr, substitutions: &[(String, String)]) -> String {
    match expr {
        LuaExpr::NameExpr(_) => {
            let name = expr_source_text(expr);
            substitutions
                .iter()
                .find_map(|(param, arg)| (param == &name).then(|| arg.clone()))
                .unwrap_or(name)
        }
        LuaExpr::IndexExpr(index_expr) => {
            let Some(prefix_expr) = index_expr.get_prefix_expr() else {
                return expr_source_text(expr);
            };
            let prefix_text = expr_source_text_with_param_subs(&prefix_expr, substitutions);
            match index_expr.get_index_key() {
                Some(LuaIndexKey::Name(name)) => {
                    format!("{prefix_text}.{}", name.get_name_text())
                }
                Some(LuaIndexKey::String(string)) => {
                    format!("{prefix_text}[{}]", string.syntax().text())
                }
                Some(LuaIndexKey::Integer(integer)) => {
                    format!("{prefix_text}[{}]", integer.syntax().text())
                }
                Some(LuaIndexKey::Expr(key_expr)) => format!(
                    "{prefix_text}[{}]",
                    expr_source_text_with_param_subs(&key_expr, substitutions)
                ),
                Some(LuaIndexKey::Idx(_)) | None => expr_source_text(expr),
            }
        }
        _ => expr_source_text(expr),
    }
}

fn var_source_text(var: &LuaVarExpr) -> String {
    var.syntax().text().to_string().split_whitespace().collect()
}

fn analyze_lambda_params(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    // Each item is attempted once the statement's walk is done. The only
    // items not enqueued are the syntactic no-ops below, which read no index
    // state and write nothing.
    let ast_node = closure.get_parent::<LuaAst>()?;
    match ast_node {
        LuaAst::LuaCallArgList(call_arg_list) => {
            let call_expr = call_arg_list.get_parent::<LuaCallExpr>()?;
            let pos = closure.get_position();
            let founded_idx = call_arg_list
                .get_args()
                .position(|arg| arg.get_position() == pos)?;

            let unresolved = UnResolveCallClosureParams {
                file_id: analyzer.file_id,
                signature_id: *signature_id,
                call_expr,
                param_idx: founded_idx,
            };

            analyzer.context.add_unresolve(unresolved.into());
        }
        LuaAst::LuaFuncStat(func_stat) => {
            // `try_resolve_closure_parent_params` returns `Ok` without reading
            // or writing anything unless the defined name is an index expression
            // or a global a library may document, so a local one is not enqueued.
            if !func_stat_defines_index_target(&func_stat)
                && !func_stat
                    .get_func_name()
                    .is_some_and(|name| names_global(analyzer, &name))
            {
                return Some(());
            }
            let unresolved = UnResolveParentClosureParams {
                file_id: analyzer.file_id,
                signature_id: *signature_id,
                parent_ast: UnResolveParentAst::LuaFuncStat(func_stat.clone()),
            };

            analyzer.context.add_unresolve(unresolved.into());
        }
        LuaAst::LuaTableField(table_field) => {
            let unresolved = UnResolveParentClosureParams {
                file_id: analyzer.file_id,
                signature_id: *signature_id,
                parent_ast: UnResolveParentAst::LuaTableField(table_field.clone()),
            };

            analyzer.context.add_unresolve(unresolved.into());
        }
        LuaAst::LuaAssignStat(assign_stat) => {
            // Same no-op rule as the `FuncStat` arm: an assignment whose slot for
            // this closure is a plain local name returns `Ok` with no reads or
            // writes. Only the slot at this closure's position matters; when it
            // cannot be identified the item is enqueued as before.
            if assign_slot_is_plain_name(&assign_stat, closure.get_position())
                && !assign_slot(&assign_stat, closure.get_position())
                    .is_some_and(|var| names_global(analyzer, &var))
            {
                return Some(());
            }
            let unresolved = UnResolveParentClosureParams {
                file_id: analyzer.file_id,
                signature_id: *signature_id,
                parent_ast: UnResolveParentAst::LuaAssignStat(assign_stat.clone()),
            };

            analyzer.context.add_unresolve(unresolved.into());
        }
        _ => {}
    }

    Some(())
}

/// Whether a `FuncStat` parent can contribute a parameter contract: only an
/// `a.b.c` / `a:b()` definition reads the prefix type.
fn func_stat_defines_index_target(func_stat: &LuaFuncStat) -> bool {
    matches!(func_stat.get_func_name(), Some(LuaVarExpr::IndexExpr(_)))
}

/// Whether `var` is a name no local declares: a definition through it may
/// replace a function a library documents.
fn names_global(analyzer: &LuaAnalyzer, var: &LuaVarExpr) -> bool {
    let LuaVarExpr::NameExpr(name_expr) = var else {
        return false;
    };
    !analyzer
        .db
        .get_reference_index()
        .get_local_reference(&analyzer.file_id)
        .and_then(|references| references.get_decl_id(&name_expr.get_range()))
        .and_then(|decl_id| analyzer.db.get_decl_index().get_decl(&decl_id))
        .is_some_and(|decl| decl.is_local())
}

/// The assignment target holding the closure at `closure_pos`.
fn assign_slot(assign_stat: &LuaAssignStat, closure_pos: rowan::TextSize) -> Option<LuaVarExpr> {
    let (vars, exprs) = assign_stat.get_var_and_expr_list();
    exprs
        .iter()
        .position(|expr| expr.get_position() == closure_pos)
        .and_then(|idx| vars.get(idx).cloned())
}

/// Whether the assignment slot holding the closure at `closure_pos` is a plain
/// name. Mirrors the `UnResolveParentClosureParams::LuaAssignStat` attempt,
/// which reads a plain name only for a global a library documents. A slot
/// that cannot be found is enqueued.
fn assign_slot_is_plain_name(assign_stat: &LuaAssignStat, closure_pos: rowan::TextSize) -> bool {
    assign_slot(assign_stat, closure_pos)
        .is_some_and(|var| !matches!(var, LuaVarExpr::IndexExpr(_)))
}

fn analyze_require_guard_param(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let params = closure
        .get_params_list()?
        .get_params()
        .filter_map(|param| {
            if param.is_dots() {
                Some("...".to_string())
            } else {
                param
                    .get_name_token()
                    .map(|name| name.get_name_text().to_string())
            }
        })
        .collect::<Vec<_>>();

    let block = closure.get_block()?;
    let mut candidates = vec![];
    collect_require_guard_candidates(&block, &params, &mut candidates);

    let param_idx = candidates
        .into_iter()
        .find(|candidate| {
            !is_require_guard_local_mutable(analyzer, candidate.decl_pos)
                && is_require_guard_return_shape(&block, &candidate.guard_name)
        })
        .map(|candidate| candidate.param_idx);

    if let Some(param_idx) = param_idx {
        analyzer.write(StatementWrite::Signature {
            signature_id: *signature_id,
            change: SignatureChange::RequireGuardParam(param_idx),
        });
    }

    Some(())
}

#[derive(Debug, Clone)]
struct RequireGuardCandidate {
    guard_name: String,
    param_idx: usize,
    decl_pos: TextSize,
}

fn collect_require_guard_candidates(
    block: &LuaBlock,
    params: &[String],
    candidates: &mut Vec<RequireGuardCandidate>,
) {
    for stat in block.get_stats() {
        match stat {
            LuaStat::LocalStat(local) => {
                if let Some(candidate) = get_require_guard_from_local_stat(&local, params) {
                    candidates.push(candidate);
                }
            }
            LuaStat::IfStat(if_stat) => {
                collect_require_guard_candidates_from_if(if_stat, params, candidates);
            }
            LuaStat::DoStat(do_stat) => {
                if let Some(block) = do_stat.get_block() {
                    collect_require_guard_candidates(&block, params, candidates);
                }
            }
            LuaStat::WhileStat(while_stat) => {
                if let Some(block) = while_stat.get_block() {
                    collect_require_guard_candidates(&block, params, candidates);
                }
            }
            LuaStat::RepeatStat(repeat_stat) => {
                if let Some(block) = repeat_stat.get_block() {
                    collect_require_guard_candidates(&block, params, candidates);
                }
            }
            LuaStat::ForStat(for_stat) => {
                if let Some(block) = for_stat.get_block() {
                    collect_require_guard_candidates(&block, params, candidates);
                }
            }
            LuaStat::ForRangeStat(for_range_stat) => {
                if let Some(block) = for_range_stat.get_block() {
                    collect_require_guard_candidates(&block, params, candidates);
                }
            }
            _ => {}
        }
    }
}

fn collect_require_guard_candidates_from_if(
    if_stat: LuaIfStat,
    params: &[String],
    candidates: &mut Vec<RequireGuardCandidate>,
) {
    if let Some(block) = if_stat.get_block() {
        collect_require_guard_candidates(&block, params, candidates);
    }
    for else_if in if_stat.get_else_if_clause_list() {
        if let Some(block) = else_if.get_block() {
            collect_require_guard_candidates(&block, params, candidates);
        }
    }
    if let Some(else_clause) = if_stat.get_else_clause() {
        if let Some(block) = else_clause.get_block() {
            collect_require_guard_candidates(&block, params, candidates);
        }
    }
}

fn get_require_guard_from_local_stat(
    local: &LuaLocalStat,
    params: &[String],
) -> Option<RequireGuardCandidate> {
    let mut local_names = local.get_local_name_list();
    let local_name = local_names.next()?;

    let guard_name = local_name.get_name_token()?.get_name_text().to_string();

    let mut value_exprs = local.get_value_exprs();
    let first = value_exprs.next()?;
    let LuaExpr::CallExpr(call_expr) = first else {
        return None;
    };

    let required_param = match_require_call(&call_expr, "pcall", "require")?;
    let param_idx = params.iter().position(|param| param == &required_param)?;

    Some(RequireGuardCandidate {
        guard_name,
        param_idx,
        decl_pos: local_name.get_position(),
    })
}

fn match_require_call(call_expr: &LuaCallExpr, callee: &str, require_fn: &str) -> Option<String> {
    let prefix_expr = call_expr.get_prefix_expr()?;
    let prefix_name = expr_name_text(&prefix_expr)?;
    if prefix_name != callee {
        return None;
    }

    let args = call_expr.get_args_list()?;
    let args = args.get_args().collect::<Vec<_>>();
    if args.len() < 2 {
        return None;
    }

    let first_arg = expr_name_text(&args[0])?;
    if first_arg != require_fn {
        return None;
    }

    expr_name_text(&args[1])
}

fn expr_name_text(expr: &LuaExpr) -> Option<String> {
    match expr {
        LuaExpr::NameExpr(name_expr) => name_expr.get_name_text().map(|name| name.to_string()),
        LuaExpr::ParenExpr(paren_expr) => {
            paren_expr.get_expr().and_then(|expr| expr_name_text(&expr))
        }
        _ => None,
    }
}

fn is_require_guard_local_mutable(analyzer: &LuaAnalyzer, local_decl_pos: TextSize) -> bool {
    analyzer
        .db
        .get_reference_index()
        .get_decl_references(
            &analyzer.file_id,
            &LuaDeclId::new(analyzer.file_id, local_decl_pos),
        )
        .is_some_and(|decl_ref| decl_ref.mutable)
}

fn is_require_guard_return_shape(block: &LuaBlock, guard_name: &str) -> bool {
    is_block_return_shape_safe(block, guard_name, false)
}

fn is_block_return_shape_safe(block: &LuaBlock, guard_name: &str, in_guard: bool) -> bool {
    for stat in block.get_stats() {
        match stat {
            LuaStat::ReturnStat(return_stat) => {
                if !is_return_exprs_safe(&return_stat, in_guard, guard_name) {
                    return false;
                }
                return true;
            }
            LuaStat::IfStat(if_stat) => {
                if !is_if_return_shape_safe(if_stat, guard_name, in_guard) {
                    return false;
                }
            }
            LuaStat::DoStat(do_stat) => {
                if let Some(block) = do_stat.get_block() {
                    if !is_block_return_shape_safe(&block, guard_name, in_guard) {
                        return false;
                    }
                }
            }
            LuaStat::WhileStat(while_stat) => {
                if let Some(block) = while_stat.get_block() {
                    if !is_block_return_shape_safe(&block, guard_name, in_guard) {
                        return false;
                    }
                }
            }
            LuaStat::RepeatStat(repeat_stat) => {
                if let Some(block) = repeat_stat.get_block() {
                    if !is_block_return_shape_safe(&block, guard_name, in_guard) {
                        return false;
                    }
                }
            }
            LuaStat::ForStat(for_stat) => {
                if let Some(block) = for_stat.get_block() {
                    if !is_block_return_shape_safe(&block, guard_name, in_guard) {
                        return false;
                    }
                }
            }
            LuaStat::ForRangeStat(for_range_stat) => {
                if let Some(block) = for_range_stat.get_block() {
                    if !is_block_return_shape_safe(&block, guard_name, in_guard) {
                        return false;
                    }
                }
            }
            _ => {}
        }
    }
    true
}

fn is_if_return_shape_safe(if_stat: LuaIfStat, guard_name: &str, in_guard: bool) -> bool {
    let then_guard = if_stat
        .get_condition_expr()
        .is_some_and(|expr| is_expression_var(&expr, guard_name));

    if let Some(block) = if_stat.get_block() {
        if !is_block_return_shape_safe(&block, guard_name, in_guard || then_guard) {
            return false;
        }
    }

    for else_if in if_stat.get_else_if_clause_list() {
        let else_if_guard = else_if
            .get_condition_expr()
            .is_some_and(|expr| is_expression_var(&expr, guard_name));

        if let Some(block) = else_if.get_block() {
            if !is_block_return_shape_safe(&block, guard_name, in_guard || else_if_guard) {
                return false;
            }
        }
    }

    if let Some(else_clause) = if_stat.get_else_clause() {
        if let Some(block) = else_clause.get_block() {
            if !is_block_return_shape_safe(&block, guard_name, in_guard) {
                return false;
            }
        }
    }

    true
}

fn is_return_exprs_safe(return_stat: &LuaReturnStat, in_guard: bool, guard_name: &str) -> bool {
    let exprs = return_stat.get_expr_list().collect::<Vec<_>>();
    match exprs.len() {
        0 => true,
        1 => is_single_return_expr_safe(&exprs[0], in_guard, guard_name),
        _ => exprs.into_iter().all(|expr| is_false_or_nil_expr(&expr)),
    }
}

fn is_single_return_expr_safe(expr: &LuaExpr, in_guard: bool, guard_name: &str) -> bool {
    if is_false_or_nil_expr(expr) {
        return true;
    }

    if is_expression_var(expr, guard_name) {
        return true;
    }

    if is_true_expr(expr) {
        return in_guard;
    }

    false
}

fn is_false_or_nil_expr(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::LiteralExpr(literal_expr) => match literal_expr.get_literal() {
            Some(LuaLiteralToken::Nil(_)) => true,
            Some(LuaLiteralToken::Bool(bool_token)) => !bool_token.is_true(),
            _ => false,
        },
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .is_some_and(|expr| is_false_or_nil_expr(&expr)),
        _ => false,
    }
}

fn is_true_expr(expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::LiteralExpr(literal_expr) => {
            matches!(literal_expr.get_literal(), Some(LuaLiteralToken::Bool(token)) if token.is_true())
        }
        LuaExpr::ParenExpr(paren_expr) => paren_expr
            .get_expr()
            .is_some_and(|expr| is_true_expr(&expr)),
        _ => false,
    }
}

fn is_expression_var(expr: &LuaExpr, name: &str) -> bool {
    expr_name_text(expr).is_some_and(|var| var == name)
}

fn analyze_return(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let signature = analyzer.db.get_signature_index().get(signature_id)?;
    if signature.resolve_return == SignatureReturnStatus::DocResolve
        && (!signature_has_uninformative_return(signature)
            || closure_has_direct_return_doc(closure))
    {
        return None;
    }

    let parent = closure.get_parent::<LuaAst>()?;
    if let LuaAst::LuaCallArgList(_) = &parent {
        analyze_lambda_returns(analyzer, signature_id, closure);
    };

    let block = match closure.get_block() {
        Some(block) => block,
        None => {
            analyzer.write(StatementWrite::Signature {
                signature_id: *signature_id,
                change: SignatureChange::BodilessReturn,
            });
            return Some(());
        }
    };

    let return_points =
        analyze_func_body_returns(Some((analyzer.db, analyzer.file_id)), block.clone());
    let (return_correlations, returns) = derive_inferred_return_with_reads(
        &analyzer.db,
        analyzer
            .context
            .infer_manager
            .get_infer_cache(analyzer.file_id),
        &return_points,
    );
    let returns = match returns {
        Ok(returns) => returns,
        Err(InferFailReason::None) => BodyReturns {
            docs: vec![LuaDocReturnInfo {
                type_ref: LuaType::Unknown,
                default_value: None,
                description: None,
                name: None,
                attributes: None,
                return_kind: ReturnTypeKind::default(),
            }],
            hands_out_untyped: false,
        },
        Err(_) => {
            let unresolve = UnResolveReturn {
                file_id: analyzer.file_id,
                signature_id: *signature_id,
                return_points,
            };

            analyzer.context.add_unresolve(unresolve.into());
            return None;
        }
    };
    analyzer.write(StatementWrite::Signature {
        signature_id: *signature_id,
        change: SignatureChange::InferredReturns {
            returns,
            correlations: return_correlations,
        },
    });

    Some(())
}

pub fn derive_inferred_return_with_reads(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    return_points: &Vec<LuaReturnPoint>,
) -> (
    Vec<LuaReturnCorrelation>,
    Result<BodyReturns, InferFailReason>,
) {
    let correlations = analyze_return_correlations(db, cache, return_points);
    let returns = analyze_return_point(db, cache, return_points).map(|docs| {
        let hands_out_untyped = matches!(docs.as_slice(), [only] if only.type_ref.is_never())
            && return_points.iter().any(|point| {
                matches!(point, LuaReturnPoint::Expr(expr) if !never_yields(db, cache, expr))
            });
        BodyReturns {
            docs,
            hands_out_untyped,
        }
    });
    (correlations, returns)
}

/// Whether evaluating `expr` never comes to an end: some call it always makes
/// never returns. That its type is `never` does not say so, as a value no
/// writer of which has a type yet reads as that too.
fn never_yields(db: &DbIndex, cache: &mut LuaInferCache, expr: &LuaExpr) -> bool {
    match expr {
        LuaExpr::ParenExpr(paren) => paren
            .get_expr()
            .is_some_and(|inner| never_yields(db, cache, &inner)),
        LuaExpr::CallExpr(call) => {
            crate::calls_intrinsic_error(db, cache.get_file_id(), call)
                || call.get_prefix_expr().is_some_and(|callee| {
                    match infer_expr(db, cache, callee) {
                        Ok(LuaType::Union(callees)) => callees
                            .types()
                            .filter(|callee| !callee.is_nil())
                            .all(|callee| type_returns_never(db, callee)),
                        Ok(callee) => type_returns_never(db, &callee),
                        Err(_) => false,
                    }
                })
        }
        LuaExpr::IndexExpr(index) => index
            .get_prefix_expr()
            .is_some_and(|prefix| never_yields(db, cache, &prefix)),
        LuaExpr::BinaryExpr(binary) => {
            let Some((left, right)) = binary.get_exprs() else {
                return false;
            };
            if never_yields(db, cache, &left) {
                return true;
            }
            let evaluates_right = match binary.get_op_token().map(|token| token.get_op()) {
                Some(BinaryOperator::OpOr) => {
                    infer_expr(db, cache, left).is_ok_and(|left| left.is_always_falsy())
                }
                Some(BinaryOperator::OpAnd) => {
                    infer_expr(db, cache, left).is_ok_and(|left| left.is_always_truthy())
                }
                _ => true,
            };
            evaluates_right && never_yields(db, cache, &right)
        }
        _ => false,
    }
}

fn signature_has_uninformative_return(signature: &crate::LuaSignature) -> bool {
    let return_type = signature.get_return_type();
    return_type.is_any() || return_type.is_unknown()
}

fn closure_has_direct_return_doc(closure: &LuaClosureExpr) -> bool {
    let Some(comment) = closure
        .ancestors::<LuaStat>()
        .next()
        .and_then(|stat| stat.syntax().prev_sibling())
    else {
        return false;
    };

    let kind: LuaSyntaxKind = comment.kind().into();
    if kind != LuaSyntaxKind::Comment {
        return false;
    }

    LuaComment::cast(comment)
        .is_some_and(|comment| comment.children::<LuaDocTagReturn>().next().is_some())
}

fn analyze_lambda_returns(
    analyzer: &mut LuaAnalyzer,
    signature_id: &LuaSignatureId,
    closure: &LuaClosureExpr,
) -> Option<()> {
    let call_arg_list = closure.get_parent::<LuaCallArgList>()?;
    let call_expr = call_arg_list.get_parent::<LuaCallExpr>()?;
    let pos = closure.get_position();
    let founded_idx = call_arg_list
        .get_args()
        .position(|arg| arg.get_position() == pos)?;
    let block = closure.get_block()?;
    let return_points =
        analyze_func_body_returns(Some((analyzer.db, analyzer.file_id)), block.clone());
    let unresolved = UnResolveClosureReturn {
        file_id: analyzer.file_id,
        signature_id: *signature_id,
        call_expr,
        param_idx: founded_idx,
        return_points,
    };

    analyzer.context.add_unresolve(unresolved.into());

    Some(())
}

pub fn analyze_return_point(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    return_points: &Vec<LuaReturnPoint>,
) -> Result<Vec<LuaDocReturnInfo>, InferFailReason> {
    let mut return_type = None;
    for point in return_points {
        match point {
            LuaReturnPoint::Expr(expr) => {
                let expr_type = returned_value_type(db, cache, expr)?;
                let expr_type = match expr_type {
                    LuaType::TypeGuard(_)
                        if !tests_guard_subject(db, cache.get_file_id(), expr) =>
                    {
                        LuaType::Boolean
                    }
                    expr_type => expr_type,
                };
                let expr_type = super::super::common::widen_mutable_local_name_copy(
                    db,
                    cache.get_file_id(),
                    expr,
                    expr_type,
                );
                return_type = Some(match return_type {
                    Some(current) => union_return_expr(db, current, expr_type),
                    None => expr_type,
                });
            }
            LuaReturnPoint::MuliExpr(exprs) => {
                let mut multi_return = vec![];
                for expr in exprs {
                    let expr_type = infer_expr(db, cache, expr.clone())?;
                    let expr_type = super::super::common::widen_mutable_local_name_copy(
                        db,
                        cache.get_file_id(),
                        expr,
                        expr_type,
                    );
                    multi_return.push(expr_type);
                }
                let typ = LuaType::Variadic(VariadicType::Multi(multi_return).into());
                return_type = Some(match return_type {
                    Some(current) => union_return_expr(db, current, typ),
                    None => typ,
                });
            }
            LuaReturnPoint::Nil => {
                return_type = Some(match return_type {
                    Some(current) => union_return_expr(db, current, LuaType::Nil),
                    None => LuaType::Nil,
                });
            }
            LuaReturnPoint::Error(_) => {}
        }
    }

    let return_type = match return_type.unwrap_or(LuaType::Never) {
        LuaType::Never
            if return_points.iter().any(|point| {
                matches!(point, LuaReturnPoint::Expr(expr) if reads_member_of_nil(db, cache, expr))
            }) =>
        {
            LuaType::Unknown
        }
        return_type => return_type,
    };

    Ok(vec![LuaDocReturnInfo {
        type_ref: return_type,
        default_value: None,
        description: None,
        name: None,
        attributes: None,
        return_kind: ReturnTypeKind::default(),
    }])
}

/// Whether `expr` reads a member of what holds only `nil` as far as inference
/// sees, such as an entry of a table filled from elsewhere. The type of such a
/// read is `never`, which says nothing about whether the read returns.
fn reads_member_of_nil(db: &DbIndex, cache: &mut LuaInferCache, expr: &LuaExpr) -> bool {
    let mut expr = expr.clone();
    loop {
        expr = match expr {
            LuaExpr::ParenExpr(paren) => match paren.get_expr() {
                Some(inner) => inner,
                None => return false,
            },
            LuaExpr::IndexExpr(index) => {
                let Some(prefix) = index.get_prefix_expr() else {
                    return false;
                };
                match infer_expr(db, cache, prefix.clone()) {
                    Ok(LuaType::Never) => prefix,
                    prefix_type => return matches!(prefix_type, Ok(LuaType::Nil)),
                }
            }
            _ => return false,
        };
    }
}

/// Whether `expr`, returned from its function, is a guard call testing the
/// value a call of that function narrows as a guard: one of its parameters, or
/// `self` in a method. A returned guard testing anything else is a plain
/// boolean to the function's callers.
fn tests_guard_subject(db: &DbIndex, file_id: crate::FileId, expr: &LuaExpr) -> bool {
    let mut expr = expr.clone();
    while let LuaExpr::ParenExpr(paren) = expr {
        let Some(inner) = paren.get_expr() else {
            return false;
        };
        expr = inner;
    }
    let LuaExpr::CallExpr(call) = expr else {
        return false;
    };
    let Some(LuaExpr::NameExpr(tested)) = crate::semantic::type_guard_target_expr(&call) else {
        return false;
    };
    let Some(closure) = call.ancestors::<LuaClosureExpr>().next() else {
        return false;
    };
    let colon_define = closure
        .get_parent::<LuaFuncStat>()
        .and_then(|func_stat| func_stat.get_func_name())
        .and_then(|name| match name {
            LuaVarExpr::IndexExpr(index_expr) => index_expr.get_index_token(),
            LuaVarExpr::NameExpr(_) => None,
        })
        .filter(|token| token.is_colon());
    let subject_position = match colon_define {
        Some(colon) => colon.get_range().start(),
        None => match closure
            .get_params_list()
            .and_then(|params| params.get_params().next())
        {
            Some(first_param) => first_param.get_position(),
            None => return false,
        },
    };
    let subject_decl_id = LuaDeclId::new(file_id, subject_position);
    if db
        .get_reference_index()
        .get_decl_references(&file_id, &subject_decl_id)
        .is_some_and(|references| references.is_written_after_declaration(subject_decl_id.position))
    {
        return false;
    }
    db.get_reference_index()
        .get_var_reference_decl(&file_id, tested.get_range())
        == Some(subject_decl_id)
}

/// The value `expr` returns. In `cond and value.Member`, a member the
/// receiver lacks is read only where `cond` holds, so it holds the member of
/// the class a truthy chain narrows the receiver to, or `nil` for the rest.
fn returned_value_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
) -> Result<LuaType, InferFailReason> {
    let and_operands = match expr {
        LuaExpr::BinaryExpr(binary)
            if binary
                .get_op_token()
                .is_some_and(|token| token.get_op() == BinaryOperator::OpAnd) =>
        {
            binary.get_exprs()
        }
        _ => None,
    };
    let Some((left, right)) = and_operands else {
        return infer_expr(db, cache, expr.clone());
    };
    // This path recurses outside infer_expr's stack reserve check.
    if crate::analysis_stack_exhausted() {
        crate::db_index::derivation::taint();
        return Err(InferFailReason::RecursiveInfer);
    }
    let left_type = returned_value_type(db, cache, &left)?;
    let right_type = match missing_member_read_under(db, cache, &right, expr) {
        Some(member_type) => TypeOps::Union.apply(db, &member_type, &LuaType::Nil),
        None => infer_expr(db, cache, right)?,
    };
    let resolve_alias = |typ| match typ {
        LuaType::Ref(_) => crate::get_real_type(db, &typ).cloned().unwrap_or(typ),
        _ => typ,
    };
    crate::semantic::infer_binary_expr_and(db, resolve_alias(left_type), resolve_alias(right_type))
}

/// The type of the member `read` names on the class `condition` narrows its
/// receiver to, when the receiver as it reaches `read` lacks that member.
fn missing_member_read_under(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    read: &LuaExpr,
    condition: &LuaExpr,
) -> Option<LuaType> {
    let LuaExpr::IndexExpr(index_expr) = read else {
        return None;
    };
    let receiver = index_expr.get_prefix_expr()?;
    if !matches!(receiver, LuaExpr::NameExpr(_)) {
        return None;
    }
    let receiver_type = infer_expr(db, cache, receiver.clone()).ok()?;
    let member = glua_parser::LuaIndexMemberExpr::IndexExpr(index_expr.clone());
    if !matches!(
        crate::semantic::infer_member_by_member_key(db, cache, &receiver_type, member.clone()),
        Err(InferFailReason::FieldNotFound)
    ) {
        return None;
    }
    let (_, narrowed) =
        crate::semantic::infer_true_condition_narrowing(db, cache, receiver, condition.clone())?;
    crate::semantic::infer_member_by_member_key(db, cache, &narrowed, member).ok()
}

pub fn analyze_return_correlations(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    return_points: &[LuaReturnPoint],
) -> Vec<LuaReturnCorrelation> {
    let mut shapes = Vec::new();
    for point in return_points {
        match return_point_shape(db, cache, point) {
            Some(shape) => shapes.push(shape),
            None => return Vec::new(),
        }
    }

    let max_len = shapes.iter().map(Vec::len).max().unwrap_or(0);
    let mut correlations = Vec::new();
    for discriminant_slot in 0..max_len {
        let mut implied_non_nil_slots = Vec::new();
        for implied_slot in 0..max_len {
            if implied_slot == discriminant_slot {
                continue;
            }
            if return_shapes_imply_non_nil_slot(&shapes, discriminant_slot, implied_slot) {
                implied_non_nil_slots.push(implied_slot);
            }
        }
        if !implied_non_nil_slots.is_empty() {
            correlations.push(LuaReturnCorrelation {
                discriminant_slot,
                implied_non_nil_slots,
            });
        }
    }

    correlations
}

fn return_point_shape(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    point: &LuaReturnPoint,
) -> Option<Vec<LuaType>> {
    match point {
        LuaReturnPoint::Nil => Some(vec![LuaType::Nil]),
        LuaReturnPoint::Error(_) => Some(Vec::new()),
        LuaReturnPoint::Expr(expr) => Some(first_class_return_shape(
            infer_expr(db, cache, expr.clone()).ok()?,
        )),
        LuaReturnPoint::MuliExpr(exprs) => {
            let mut shape = Vec::with_capacity(exprs.len());
            for expr in exprs {
                shape.push(infer_expr(db, cache, expr.clone()).ok()?);
            }
            Some(shape)
        }
    }
}

fn first_class_return_shape(typ: LuaType) -> Vec<LuaType> {
    match typ {
        LuaType::Variadic(variadic) => match variadic.deref() {
            VariadicType::Multi(types) => types.clone(),
            VariadicType::Base(base) => vec![base.clone()],
        },
        other => vec![other],
    }
}

fn return_shapes_imply_non_nil_slot(
    shapes: &[Vec<LuaType>],
    discriminant_slot: usize,
    implied_slot: usize,
) -> bool {
    let mut saw_truthy_discriminant = false;
    let mut saw_falsy_discriminant = false;

    for shape in shapes {
        let discriminant = shape.get(discriminant_slot).unwrap_or(&LuaType::Nil);
        if discriminant.is_always_falsy() {
            saw_falsy_discriminant = true;
            continue;
        }
        if !discriminant.is_always_truthy() {
            return false;
        }

        saw_truthy_discriminant = true;
        let implied = shape.get(implied_slot).unwrap_or(&LuaType::Nil);
        if implied.is_optional() && shapes.len() != 1 {
            return false;
        }
    }

    saw_truthy_discriminant && (saw_falsy_discriminant || shapes.len() == 1)
}

fn union_return_expr(db: &DbIndex, left: LuaType, right: LuaType) -> LuaType {
    match (&left, &right) {
        (LuaType::TableConst(empty), LuaType::Table)
            if table_const_has_no_known_members(db, empty) =>
        {
            LuaType::Table
        }
        (LuaType::Table, LuaType::TableConst(empty))
            if table_const_has_no_known_members(db, empty) =>
        {
            LuaType::Table
        }
        (LuaType::TableConst(empty), LuaType::Any | LuaType::Unknown)
            if table_const_has_no_known_members(db, empty) =>
        {
            right.clone()
        }
        (LuaType::Any | LuaType::Unknown, LuaType::TableConst(empty))
            if table_const_has_no_known_members(db, empty) =>
        {
            left.clone()
        }
        // A branch returning `any` must not swallow the branches that return
        // something concrete, so the `any` stays an arm instead of absorbing
        // the union. It is not rewritten to `unknown`: `unknown` marks a read
        // that has not settled, and this one has.
        (LuaType::Any, right) if should_union_any_as_unknown(right) => {
            LuaType::from_vec_structural(vec![right.clone(), LuaType::Any])
        }
        (left, LuaType::Any) if should_union_any_as_unknown(left) => {
            LuaType::from_vec_structural(vec![left.clone(), LuaType::Any])
        }
        (LuaType::Unknown, LuaType::Unknown) => LuaType::Unknown,
        (LuaType::Unknown, single) | (single, LuaType::Unknown)
            if !matches!(single, LuaType::Variadic(_)) =>
        {
            LuaType::from_inferred_vec(vec![left, right])
        }
        (LuaType::Variadic(left_variadic), LuaType::Variadic(right_variadic)) => {
            match (&left_variadic.deref(), &right_variadic.deref()) {
                (VariadicType::Base(left_base), VariadicType::Base(right_base)) => {
                    let union_base = TypeOps::Union.apply(db, left_base, right_base);
                    LuaType::Variadic(VariadicType::Base(union_base).into())
                }
                (VariadicType::Multi(left_multi), VariadicType::Multi(right_multi)) => {
                    let mut new_multi = vec![];
                    let max_len = left_multi.len().max(right_multi.len());
                    for i in 0..max_len {
                        let left_type = left_multi.get(i).cloned().unwrap_or(LuaType::Nil);
                        let right_type = right_multi.get(i).cloned().unwrap_or(LuaType::Nil);
                        new_multi.push(TypeOps::Union.apply(db, &left_type, &right_type));
                    }
                    LuaType::Variadic(VariadicType::Multi(new_multi).into())
                }
                // The Base and Multi variadic shapes cannot be merged; keep the left one.
                _ => left.clone(),
            }
        }
        (LuaType::Variadic(variadic), _) => {
            let first_type = variadic.get_type(0).cloned().unwrap_or(LuaType::Unknown);
            let first_union_type = union_return_expr(db, first_type, right.clone());

            match variadic.deref() {
                VariadicType::Base(base) => {
                    let union_base = union_return_expr(db, base.clone(), LuaType::Nil);
                    LuaType::Variadic(
                        VariadicType::Multi(vec![
                            first_union_type,
                            LuaType::Variadic(VariadicType::Base(union_base).into()),
                        ])
                        .into(),
                    )
                }
                VariadicType::Multi(multi) => {
                    let mut new_multi = multi.clone();
                    if !new_multi.is_empty() {
                        new_multi[0] = first_union_type;
                        for mult in new_multi.iter_mut().skip(1) {
                            *mult = union_return_expr(db, mult.clone(), LuaType::Nil);
                        }
                    } else {
                        new_multi.push(first_union_type);
                    }

                    LuaType::Variadic(VariadicType::Multi(new_multi).into())
                }
            }
        }
        (_, LuaType::Variadic(variadic)) => {
            let first_type = variadic.get_type(0).cloned().unwrap_or(LuaType::Unknown);
            let first_union_type = union_return_expr(db, left.clone(), first_type);
            match variadic.deref() {
                VariadicType::Base(base) => {
                    let union_base = union_return_expr(db, base.clone(), LuaType::Nil);
                    LuaType::Variadic(
                        VariadicType::Multi(vec![
                            first_union_type,
                            LuaType::Variadic(VariadicType::Base(union_base).into()),
                        ])
                        .into(),
                    )
                }
                VariadicType::Multi(multi) => {
                    let mut new_multi = multi.clone();
                    if !new_multi.is_empty() {
                        new_multi[0] = first_union_type;
                        for mult in new_multi.iter_mut().skip(1) {
                            *mult = union_return_expr(db, mult.clone(), LuaType::Nil);
                        }
                    } else {
                        new_multi.push(first_union_type);
                    }

                    LuaType::Variadic(VariadicType::Multi(new_multi).into())
                }
            }
        }
        _ => TypeOps::Union.apply(db, &left, &right),
    }
}

fn table_const_has_no_known_members(db: &DbIndex, table: &crate::InFiled<TextRange>) -> bool {
    db.get_member_index()
        .get_members(&LuaMemberOwner::Element(table.clone()))
        .is_none_or(|members| members.is_empty())
}

fn should_union_any_as_unknown(typ: &LuaType) -> bool {
    // Broad Boolean joins the Any→Unknown path so real bool branches survive `any | boolean`.
    // Boolean literals stay excluded so `any | false` preserves the original any fallback.
    !matches!(
        typ,
        LuaType::Any
            | LuaType::Unknown
            | LuaType::Nil
            | LuaType::BooleanConst(_)
            | LuaType::DocBooleanConst(_)
    )
}

#[cfg(test)]
mod closure_parent_enqueue_tests {
    use glua_parser::{
        LuaAssignStat, LuaAstNode, LuaClosureExpr, LuaFuncStat, LuaParser, ParserConfig,
    };

    use super::{assign_slot_is_plain_name, func_stat_defines_index_target};

    fn single_func_stat(code: &str) -> LuaFuncStat {
        let tree = LuaParser::parse(code, ParserConfig::default());
        tree.get_chunk_node()
            .descendants::<LuaFuncStat>()
            .next()
            .expect("expected func stat")
    }

    fn single_assign_and_closures(code: &str) -> (LuaAssignStat, Vec<LuaClosureExpr>) {
        let tree = LuaParser::parse(code, ParserConfig::default());
        let root = tree.get_chunk_node();
        let assign = root
            .descendants::<LuaAssignStat>()
            .next()
            .expect("expected assign stat");
        let closures = root.descendants::<LuaClosureExpr>().collect::<Vec<_>>();
        (assign, closures)
    }

    #[test]
    fn plain_function_name_is_not_an_index_target() {
        assert!(!func_stat_defines_index_target(&single_func_stat(
            "function foo() end"
        )));
    }

    #[test]
    fn dotted_and_colon_definitions_are_index_targets() {
        assert!(func_stat_defines_index_target(&single_func_stat(
            "function foo.bar() end"
        )));
        assert!(func_stat_defines_index_target(&single_func_stat(
            "function foo:bar() end"
        )));
    }

    #[test]
    fn plain_assign_slot_reads_as_a_plain_name() {
        let (assign, closures) = single_assign_and_closures("foo = function() end");
        assert_eq!(closures.len(), 1);
        assert!(assign_slot_is_plain_name(
            &assign,
            closures[0].get_position()
        ));
    }

    #[test]
    fn index_assign_slot_is_no_plain_name() {
        let (assign, closures) = single_assign_and_closures("foo.bar = function() end");
        assert_eq!(closures.len(), 1);
        assert!(!assign_slot_is_plain_name(
            &assign,
            closures[0].get_position()
        ));
    }

    #[test]
    fn mixed_assign_slots_are_decided_per_closure() {
        let (assign, closures) =
            single_assign_and_closures("foo, bar.baz = function() end, function() end");
        assert_eq!(closures.len(), 2);
        assert!(assign_slot_is_plain_name(
            &assign,
            closures[0].get_position()
        ));
        assert!(!assign_slot_is_plain_name(
            &assign,
            closures[1].get_position()
        ));
    }

    #[test]
    fn unknown_assign_slot_is_no_plain_name() {
        let (assign, _) = single_assign_and_closures("foo = function() end");
        assert!(!assign_slot_is_plain_name(
            &assign,
            rowan::TextSize::new(10_000)
        ));
    }

    #[test]
    fn plain_and_index_definitions_still_index() {
        let mut ws = crate::VirtualWorkspace::new();
        let file_id =
            ws.def("function foo(a) return a end\nfoo.bar = function(self, x) return x end\n");
        assert!(
            ws.analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("semantic model")
                .get_db()
                .get_decl_index()
                .get_decl_tree(&file_id)
                .is_some(),
            "file failed to index"
        );
    }
}
