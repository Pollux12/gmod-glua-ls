mod registry;

use glua_parser::LuaSyntaxNodeExt;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::sync::Arc;

use crate::{
    DbIndex, FileId, GmodStateMask, InFiled, LuaArrayLen, LuaArrayType, LuaCallTarget,
    LuaDeclExtra, LuaDeclId, LuaDependencyKind, LuaInferCache, LuaInferenceConfidence,
    LuaInferenceEventId, LuaInferenceNodeId, LuaInferenceProvenanceKind, LuaInferenceStep,
    LuaMemberId, LuaMemberIndexItem, LuaMemberKey, LuaMemberOwner, LuaObjectType,
    LuaSemanticDeclId, LuaSignatureId, LuaType, LuaTypeDeclId, LuaTypeFact, TypeOps, WorkspaceId,
    find_signature_attribute_use, get_member_map, get_member_value_expr,
    get_prefix_expr_signature_id, infer_authoritative_method_self_type, infer_expr,
    infer_expr_semantic_decl,
};
use glua_parser::{
    LuaAssignStat, LuaAstNode, LuaAstToken, LuaBlock, LuaCallExpr, LuaCallExprStat, LuaClosureExpr,
    LuaExpr, LuaForStat, LuaFuncStat, LuaIfStat, LuaIndexKey, LuaLiteralToken, LuaLocalFuncStat,
    LuaLocalStat, LuaNameExpr, LuaReturnStat, LuaStat, LuaTableExpr, LuaTableField, LuaVarExpr,
    PathTrait,
};
use rowan::{TextRange, TextSize};

use crate::db_index::derivation::{DerivationKind, FactKey};
use crate::db_index::{CallSiteParamRole, QueryFamily, copy_member};
use glua_parser::LuaSyntaxId;

use super::{
    common::in_dead_code,
    function_summary::{self, function_summaries},
    gmod::{is_vgui_register_table_call, vgui_register_table_type_decl_id},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SignatureLookupKind {
    Direct,
    InferredCallable,
    IncludeReturnedMember,
}

#[derive(Debug)]
struct ReturnedTableInfo {
    member_signatures: Vec<ReturnedMemberSignature>,
}

/// The signatures a member dispatch reaches through an included table, and the
/// ones it no longer reaches because a later write replaced the include or the
/// member.
#[derive(Debug, Default)]
struct IncludeReturnedMembers {
    reachable: Vec<LuaSignatureId>,
    concrete: Option<Vec<LuaSignatureId>>,
    unreachable: Vec<LuaSignatureId>,
    optional_receiver: Option<LuaSignatureId>,
}

#[derive(Debug)]
struct ReturnedMemberSignature {
    member_id: LuaMemberId,
    signature_id: LuaSignatureId,
    history: LuaMemberIndexItem,
}

pub(super) type Contribution = crate::db_index::CallSiteParamContribution;

/// What the lookups of one call's collection share. Lives for one evaluation,
/// so every read behind a memoised answer is recorded by that evaluation.
#[derive(Default)]
struct CallScope {
    returned_tables: HashMap<FileId, Option<Arc<ReturnedTableInfo>>>,
    local_values: HashMap<(LuaDeclId, bool), Option<(LuaType, LuaInferenceProvenanceKind)>>,
}

/// The last function statement of `file_id` at or before `position`
/// declaring `path`.
fn source_signature_at(
    db: &DbIndex,
    file_id: FileId,
    path: &str,
    position: TextSize,
) -> Option<LuaSignatureId> {
    function_summaries(db, file_id)?.source_signature_at(path, position)
}

/// Whether the function declaring `signature_id` defines methods on parameter
/// `param_idx`.
fn is_installer_param(db: &DbIndex, signature_id: LuaSignatureId, param_idx: usize) -> bool {
    function_summaries(db, signature_id.get_file_id()).is_some_and(|summaries| {
        summaries
            .installer_params
            .get(&signature_id.get_position())
            .is_some_and(|params| params.contains(&param_idx))
    })
}

/// Whether the function declaring `signature_id` assigns named fields onto parameter `param_idx`.
fn is_filled_param(db: &DbIndex, signature_id: LuaSignatureId, param_idx: usize) -> bool {
    function_summaries(db, signature_id.get_file_id()).is_some_and(|summaries| {
        summaries
            .filled_params
            .get(&signature_id.get_position())
            .is_some_and(|params| params.contains(&param_idx))
    })
}

/// Whether the function statement declaring `signature_id` assigns to
/// parameter `param_idx`.
fn is_param_mutated(db: &DbIndex, signature_id: LuaSignatureId, param_idx: usize) -> bool {
    function_summaries(db, signature_id.get_file_id()).is_some_and(|summaries| {
        summaries
            .mutated_params
            .get(&signature_id.get_position())
            .is_some_and(|params| params.contains(&param_idx))
    })
}

const RETURN_ALIAS_ATTRIBUTE: &str = "return_alias";

/// Collects what the call `syntax_id` names contributes with `cache`, which
/// infers under the view [`super::call_target::pass_view`] names, and stores
/// it.
pub(super) fn derive_call_site_param(
    db: &mut DbIndex,
    cache: &mut LuaInferCache,
    syntax_id: LuaSyntaxId,
) {
    let file_id = cache.get_file_id();
    let Some(call_expr) = super::call_target::call_at(db, file_id, syntax_id) else {
        return;
    };
    let range = call_expr.get_range();
    let mut contributions = Vec::new();
    let mut installed_site = crate::InstalledSiteRecord::default();
    collect_call_site_param_types(
        db,
        cache,
        &mut CallScope::default(),
        file_id,
        call_expr,
        &mut contributions,
        &mut installed_site,
    );
    db.get_call_site_param_index_mut()
        .set_call_contributions(file_id, range, contributions);
    db.get_dynamic_field_index_mut()
        .set_installed_site(&InFiled::new(file_id, range), installed_site);
}

/// What the named vgui callbacks of `file_id` receive, which is decided by
/// every use of a callback together.
pub(super) fn collect_callback_contributions(db: &DbIndex, file_id: FileId) -> Vec<Contribution> {
    let Some(root) = db
        .get_vfs()
        .get_syntax_tree(&file_id)
        .map(|tree| tree.get_chunk_node())
    else {
        return Vec::new();
    };
    let mut cache = LuaInferCache::new(file_id, super::call_target::pass_view());
    let mut contributions = Vec::new();
    collect_vgui_named_callback_receiver_types(db, &mut cache, file_id, &root, &mut contributions);
    contributions
}

#[derive(Debug, Clone)]
struct VguiNamedCallbackCandidate {
    signature_id: LuaSignatureId,
    member_key: LuaMemberKey,
    receiver_id: LuaTypeDeclId,
}

fn collect_vgui_named_callback_receiver_types(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    root: &glua_parser::LuaChunk,
    contributions: &mut Vec<Contribution>,
) {
    let Some(metadata) = db
        .get_gmod_class_metadata_index()
        .get_file_metadata(&file_id)
    else {
        return;
    };
    if metadata.vgui_register_table_calls.is_empty() {
        return;
    }
    let red_root = root.syntax().clone();
    let mut candidates: HashMap<LuaDeclId, Option<VguiNamedCallbackCandidate>> = HashMap::default();
    let mut candidate_names = HashSet::default();

    for field in root.descendants::<LuaTableField>() {
        let Some(LuaExpr::NameExpr(name_expr)) = field.get_value_expr() else {
            continue;
        };
        let Some(index_key) = field.get_field_key() else {
            continue;
        };
        let Ok(member_key) = LuaMemberKey::from_index_key(db, cache, &index_key) else {
            continue;
        };
        let Some((receiver_type, _)) =
            vgui_named_callback_binding(db, cache, file_id, metadata, &name_expr, &member_key)
        else {
            continue;
        };
        let Some(receiver_id) = concrete_vgui_receiver_id(db, &receiver_type) else {
            continue;
        };

        let Some(LuaSemanticDeclId::LuaDecl(decl_id)) = infer_expr_semantic_decl(
            db,
            cache,
            LuaExpr::NameExpr(name_expr.clone()),
            Default::default(),
            Default::default(),
        ) else {
            continue;
        };
        let Some(signature_id) = named_callback_signature_id(db, &red_root, decl_id) else {
            continue;
        };
        let candidate = VguiNamedCallbackCandidate {
            signature_id,
            member_key,
            receiver_id,
        };
        if let Some(name) = name_expr.get_name_text() {
            candidate_names.insert(name);
        }
        candidates
            .entry(decl_id)
            .and_modify(|current| {
                if current.as_ref().is_some_and(|current| {
                    current.member_key != candidate.member_key
                        || current.receiver_id != candidate.receiver_id
                }) {
                    *current = None;
                }
            })
            .or_insert(Some(candidate));
    }

    let mut references_by_decl: HashMap<LuaDeclId, Vec<LuaNameExpr>> = HashMap::default();
    for name_expr in root.descendants::<LuaNameExpr>() {
        if !name_expr
            .get_name_text()
            .is_some_and(|name| candidate_names.contains(&name))
        {
            continue;
        }
        let Some(LuaSemanticDeclId::LuaDecl(decl_id)) = infer_expr_semantic_decl(
            db,
            cache,
            LuaExpr::NameExpr(name_expr.clone()),
            Default::default(),
            Default::default(),
        ) else {
            continue;
        };
        if candidates.contains_key(&decl_id) {
            references_by_decl
                .entry(decl_id)
                .or_default()
                .push(name_expr);
        }
    }

    let mut candidates = candidates.into_iter().collect::<Vec<_>>();
    candidates.sort_unstable_by_key(|(decl_id, _)| decl_id.position);
    for (decl_id, candidate) in candidates {
        let Some(candidate) = candidate else {
            continue;
        };
        let Some(signature) = db
            .get_signature_index()
            .get_declared(&candidate.signature_id)
        else {
            continue;
        };
        if signature.is_colon_define
            || signature.params.is_empty()
            || signature.param_docs.contains_key(&0)
            || is_param_mutated(db, candidate.signature_id, 0)
        {
            continue;
        }
        let Some(references) = references_by_decl.remove(&decl_id) else {
            continue;
        };

        let mut bindings = Vec::new();
        let mut eligible = true;
        for name_expr in references {
            let Some((receiver_type, source)) = vgui_named_callback_binding(
                db,
                cache,
                file_id,
                metadata,
                &name_expr,
                &candidate.member_key,
            ) else {
                eligible = false;
                break;
            };
            let Some(receiver_id) = concrete_vgui_receiver_id(db, &receiver_type) else {
                eligible = false;
                break;
            };
            if receiver_id != candidate.receiver_id {
                eligible = false;
                break;
            }
            bindings.push(source);
        }
        if !eligible || bindings.is_empty() {
            continue;
        }

        for source in bindings {
            let node = LuaInferenceNodeId::SignatureParam {
                signature_id: candidate.signature_id,
                param_idx: 0,
            };
            let event = LuaInferenceEventId {
                node,
                kind: LuaInferenceProvenanceKind::ConcreteValue,
                source,
            };
            contributions.push(
                (
                    candidate.signature_id,
                    0,
                    Some(LuaTypeFact::new(
                        LuaType::Def(candidate.receiver_id.clone()),
                        LuaInferenceConfidence::Certain,
                        Arc::from([LuaInferenceStep {
                            event,
                            support: Arc::from([]),
                            inferred_type: None,
                            found_type: None,
                        }]),
                    )),
                )
                    .into(),
            );
        }
    }
}

fn named_callback_signature_id(
    db: &DbIndex,
    root: &glua_parser::LuaSyntaxNode,
    decl_id: LuaDeclId,
) -> Option<LuaSignatureId> {
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    if !matches!(decl.extra, LuaDeclExtra::Local { .. }) {
        return None;
    }
    let closure = if let Some(value_syntax_id) = decl.get_value_syntax_id() {
        let value_expr = value_syntax_id
            .to_node_from_root(root)
            .and_then(LuaExpr::cast)?;
        let LuaExpr::ClosureExpr(closure) = value_expr else {
            return None;
        };
        closure
    } else {
        root.descendants_of::<LuaLocalFuncStat>()
            .find(|stat| {
                stat.get_local_name()
                    .is_some_and(|name| name.get_range() == decl.get_range())
            })?
            .get_closure()?
    };
    Some(LuaSignatureId::from_closure(decl_id.file_id, &closure))
}

fn vgui_named_callback_binding(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    metadata: &crate::db_index::GmodScriptedClassFileMetadata,
    name_expr: &LuaNameExpr,
    expected_key: &LuaMemberKey,
) -> Option<(LuaType, InFiled<glua_parser::LuaSyntaxId>)> {
    if let Some(field) = name_expr.get_parent::<LuaTableField>()
        && field
            .get_value_expr()
            .is_some_and(|value| value.syntax() == name_expr.syntax())
    {
        let key = LuaMemberKey::from_index_key(db, cache, &field.get_field_key()?).ok()?;
        if &key != expected_key {
            return None;
        }
        let table_expr = field.get_parent::<LuaTableExpr>()?;
        let table_range = table_expr.get_range();
        let registration = metadata.vgui_register_table_calls.iter().find(|call| {
            call.args
                .get(call.vgui_panel_table_arg_idx(0))
                .is_some_and(|arg| arg.syntax_id.get_range() == table_range)
        })?;
        if !is_vgui_register_table_call(db, file_id, registration) {
            return None;
        }
        let receiver_type = LuaType::Def(vgui_register_table_type_decl_id(file_id, registration));
        return Some((
            receiver_type,
            InFiled::new(file_id, table_expr.get_syntax_id()),
        ));
    }

    let assign = name_expr.ancestors::<LuaAssignStat>().next()?;
    let (vars, exprs) = assign.get_var_and_expr_list();
    let value_idx = exprs
        .iter()
        .position(|expr| expr.syntax() == name_expr.syntax())?;
    let LuaVarExpr::IndexExpr(index_expr) = vars.get(value_idx)? else {
        return None;
    };
    let key = LuaMemberKey::from_index_key(db, cache, &index_expr.get_index_key()?).ok()?;
    if &key != expected_key {
        return None;
    }
    let receiver_expr = index_expr.get_prefix_expr()?;
    let receiver_type = infer_expr(db, cache, receiver_expr.clone()).ok()?;
    Some((
        receiver_type,
        InFiled::new(file_id, receiver_expr.get_syntax_id()),
    ))
}

fn concrete_vgui_receiver_id(db: &DbIndex, typ: &LuaType) -> Option<LuaTypeDeclId> {
    match typ {
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            crate::semantic::type_decl_is_vgui_panel(db, type_id, 0).then(|| type_id.clone())
        }
        LuaType::Instance(instance) => concrete_vgui_receiver_id(db, instance.get_base()),
        LuaType::Union(union) => {
            let mut receiver_id = None;
            for typ in union.types() {
                if matches!(typ, LuaType::Nil) {
                    continue;
                }
                let candidate_id = concrete_vgui_receiver_id(db, typ)?;
                if receiver_id
                    .as_ref()
                    .is_some_and(|receiver_id| receiver_id != &candidate_id)
                {
                    return None;
                }
                receiver_id = Some(candidate_id);
            }
            receiver_id
        }
        _ => None,
    }
}

pub(super) fn source_signatures_in_file(
    file_id: FileId,
    root: &glua_parser::LuaChunk,
) -> HashMap<String, Vec<LuaSignatureId>> {
    let mut signatures: HashMap<String, Vec<LuaSignatureId>> = HashMap::default();
    for func_stat in root.descendants::<LuaFuncStat>() {
        let Some(path) = func_stat
            .get_func_name()
            .and_then(|func_name| func_name.get_access_path())
        else {
            continue;
        };
        let Some(closure) = func_stat.get_closure() else {
            continue;
        };
        signatures
            .entry(path.to_string())
            .or_default()
            .push(LuaSignatureId::from_closure(file_id, &closure));
    }
    for signature_ids in signatures.values_mut() {
        signature_ids.sort_by_key(|signature_id| signature_id.get_position());
    }
    signatures
}

/// Each file function's syntactic parameter facts, keyed by closure position:
/// The parameters each function statement assigns to, each function installs members
/// on and assigns named fields onto, and the closures returning an unmutated explicit `self`.
pub(super) fn collect_param_summaries(
    db: &DbIndex,
    file_id: FileId,
    root: &glua_parser::LuaChunk,
) -> (
    HashMap<TextSize, Vec<usize>>,
    HashMap<TextSize, Vec<usize>>,
    HashMap<TextSize, Vec<usize>>,
    HashSet<TextSize>,
) {
    let mut mutated_params = HashMap::default();
    let mut installer_params = HashMap::default();
    let mut filled_params = HashMap::default();
    let mut returns_explicit_self = HashSet::default();
    for closure in root.descendants::<LuaClosureExpr>() {
        let mutated = function_statement_mutated_params(db, file_id, &closure);
        if !mutated.is_empty() {
            mutated_params.insert(closure.get_position(), mutated);
        }
        let (installed, filled) = method_installer_params(db, file_id, &closure);
        if !installed.is_empty() {
            installer_params.insert(closure.get_position(), installed);
        }
        if !filled.is_empty() {
            filled_params.insert(closure.get_position(), filled);
        }
        if returns_unmutated_explicit_self(db, file_id, &closure) {
            returns_explicit_self.insert(closure.get_position());
        }
    }
    (
        mutated_params,
        installer_params,
        filled_params,
        returns_explicit_self,
    )
}

/// The parameters `closure`'s body installs named members on, and those of them it
/// only assigns fields to, defining no methods there.
fn method_installer_params(
    db: &DbIndex,
    file_id: FileId,
    closure: &LuaClosureExpr,
) -> (Vec<usize>, Vec<usize>) {
    let Some(params_list) = closure.get_params_list() else {
        return (Vec::new(), Vec::new());
    };
    let params = params_list
        .get_params()
        .enumerate()
        .filter_map(|(idx, param)| {
            let token = param.get_name_token()?;
            Some((idx, LuaDeclId::new(file_id, token.get_range().start())))
        })
        .collect::<Vec<_>>();
    if params.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let Some(references) = db.get_reference_index().get_local_reference(&file_id) else {
        return (Vec::new(), Vec::new());
    };
    let param_of = |var: LuaVarExpr| {
        let LuaVarExpr::IndexExpr(index_expr) = var else {
            return None;
        };
        let LuaExpr::NameExpr(prefix) = index_expr.get_prefix_expr()? else {
            return None;
        };
        let decl_id = references.get_decl_id(&prefix.get_range())?;
        params
            .iter()
            .find(|(_, param_decl_id)| *param_decl_id == decl_id)
            .map(|(idx, _)| *idx)
    };
    let mut method_params = closure
        .descendants::<LuaFuncStat>()
        .filter_map(|func_stat| func_stat.get_func_name())
        .filter_map(param_of)
        .collect::<Vec<_>>();
    method_params.sort_unstable();
    method_params.dedup();
    // A parameter the body defines methods on is a class the call registers,
    // as `vgui.Register` does, so the fields it sets there extend that class too.
    let mut filled = closure
        .descendants::<LuaAssignStat>()
        .flat_map(|assign| assign.get_var_and_expr_list().0)
        .filter(writes_named_field)
        .filter_map(param_of)
        .filter(|idx| method_params.binary_search(idx).is_err())
        .collect::<Vec<_>>();
    filled.sort_unstable();
    filled.dedup();
    let mut installed = method_params;
    installed.extend(filled.iter().copied());
    installed.sort_unstable();
    installed.dedup();
    (installed, filled)
}

/// The parameters a function statement assigns to; empty for any other
/// function.
fn function_statement_mutated_params(
    db: &DbIndex,
    file_id: FileId,
    closure: &LuaClosureExpr,
) -> Vec<usize> {
    let Some(func_name) = closure
        .get_parent::<LuaFuncStat>()
        .and_then(|func_stat| func_stat.get_func_name())
    else {
        return Vec::new();
    };
    if func_name.get_access_path().is_none() {
        return Vec::new();
    }
    let is_colon_define = match &func_name {
        LuaVarExpr::IndexExpr(index_expr) => index_expr
            .get_index_token()
            .is_some_and(|token| token.is_colon()),
        LuaVarExpr::NameExpr(_) => false,
    };
    get_mutated_params(db, file_id, closure, is_colon_define)
}

fn get_mutated_params(
    db: &DbIndex,
    file_id: FileId,
    closure: &LuaClosureExpr,
    has_implicit_receiver: bool,
) -> Vec<usize> {
    let Some(params_list) = closure.get_params_list() else {
        return Vec::new();
    };
    let mut mutated = Vec::new();
    let explicit_param_count = params_list.get_params().count();
    let params = params_list
        .get_params()
        .enumerate()
        .filter_map(|(idx, param)| {
            param.get_name_token().map(|token| {
                let name = token.get_name_text().to_string();
                let is_receiver_binding = !has_implicit_receiver && idx == 0 && name == "self";
                let receiver_decl_id =
                    is_receiver_binding.then(|| LuaDeclId::new(file_id, token.get_range().start()));
                (idx, name, is_receiver_binding, receiver_decl_id)
            })
        })
        .collect::<Vec<_>>();

    let params = if has_implicit_receiver {
        let mut params = params;
        params.push((
            explicit_param_count,
            "self".to_string(),
            true,
            implicit_receiver_decl_id(file_id, closure),
        ));
        params
    } else {
        params
    };

    if params.is_empty() {
        return Vec::new();
    }

    let Some(block) = closure.get_block() else {
        return Vec::new();
    };

    let file_refs = db.get_reference_index().get_local_reference(&file_id);
    for assign in block.descendants::<LuaAssignStat>() {
        let is_direct_closure =
            assign.ancestors::<LuaClosureExpr>().next().as_ref() == Some(closure);
        let (vars, _) = assign.get_var_and_expr_list();
        for var in vars {
            for (idx, param_name, is_receiver_binding, receiver_decl_id) in &params {
                let is_mutated = if *is_receiver_binding {
                    let LuaVarExpr::NameExpr(name_expr) = &var else {
                        continue;
                    };
                    if name_expr
                        .get_name_text()
                        .is_none_or(|name| name.as_str() != param_name)
                    {
                        continue;
                    }
                    let write_decl_id =
                        file_refs.and_then(|refs| refs.get_decl_id(&name_expr.get_range()));
                    match (*receiver_decl_id, write_decl_id) {
                        (Some(receiver_decl_id), Some(write_decl_id)) => {
                            receiver_decl_id == write_decl_id
                        }
                        // Declaration identity should normally be available. Preserve the old,
                        // direct-closure behavior as the narrow syntax fallback.
                        _ => is_direct_closure,
                    }
                } else if is_direct_closure {
                    var_writes_param(db, file_id, &var, param_name)
                } else {
                    false
                };
                if is_mutated {
                    if !mutated.contains(idx) {
                        mutated.push(*idx);
                    }
                }
            }
        }
    }

    mutated
}

fn implicit_receiver_decl_id(file_id: FileId, closure: &LuaClosureExpr) -> Option<LuaDeclId> {
    let LuaVarExpr::IndexExpr(func_name) = closure.get_parent::<LuaFuncStat>()?.get_func_name()?
    else {
        return None;
    };
    let index_token = func_name.get_index_token()?;
    if !index_token.is_colon() {
        return None;
    }
    Some(LuaDeclId::new(file_id, index_token.get_range().start()))
}

fn collect_ordinary_params(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call: &LuaCallExpr,
    prefix: &LuaExpr,
    args: &[LuaExpr],
    id: LuaSignatureId,
    contributions: &mut Vec<Contribution>,
) {
    let file = cache.get_file_id();
    let Some(signature) = db.get_signature_index().get_declared(&id) else {
        return;
    };
    let is_receiver_or_documented = |idx: usize, name: &str| {
        name == "..."
            || (idx == 0 && !signature.is_colon_define && (name == "self" || call.is_colon_call()))
            || signature.param_docs.contains_key(&idx)
    };
    if signature
        .params
        .iter()
        .enumerate()
        .all(|(idx, name)| is_receiver_or_documented(idx, name))
        || db.get_signature_index().local_func_decl_for(&id).is_some()
    {
        return;
    }
    let realms = db.get_gmod_infer_index();
    let caller = realms.get_state_mask_at_offset(&file, call.get_position());
    let callee = realms.get_state_mask_at_offset(&id.get_file_id(), id.get_position());
    // A realm-specific caller can still reach a shared function. Keep the
    // effective annotation check below so a lexical match cannot cross realms.
    if caller != callee
        && !(matches!(caller, GmodStateMask::CLIENT | GmodStateMask::SERVER)
            && callee == GmodStateMask::SHARED)
    {
        return;
    }
    match prefix {
        LuaExpr::NameExpr(name)
            if db
                .get_reference_index()
                .get_local_reference(&file)
                .and_then(|refs| refs.get_decl_id(&name.get_range()))
                .is_none() => {}
        LuaExpr::IndexExpr(index) if index.get_index_key().is_some_and(|key| !key.is_expr()) => {
            let Some(LuaExpr::NameExpr(root)) = index.get_prefix_expr() else {
                return;
            };
            if let Some(decl) = db
                .get_reference_index()
                .get_local_reference(&file)
                .and_then(|refs| refs.get_decl_id(&root.get_range()))
                && db
                    .get_decl_index()
                    .get_decl(&decl)
                    .and_then(|d| d.table_literal_initializer())
                    .is_none()
            {
                return;
            }
            // A declared member is just a representative when more than one
            // definition is visible. Do not seed one body's parameter on
            // that basis.
            if super::call_target::ambiguous_declared_member_signature_ids(
                db,
                file,
                call.get_position(),
                id,
            )
            .is_some()
            {
                return;
            }
        }
        _ => return,
    }
    let installer = function_summary::installer_summary(db, id);
    let mut invalid_call = None;
    for (idx, name) in signature.params.iter().enumerate() {
        // The installer owns the precise value of a write projected from
        // this actual. Ordinary body evidence would widen the same write
        // and turn the installed literal into a broad scalar.
        let feeds_installed_value = installer.as_ref().is_some_and(|summary| {
            summary.effects.iter().any(|effect| {
                matches!(
                    effect.rhs,
                    function_summary::InstallerRhsSource::Param { param_idx }
                        | function_summary::InstallerRhsSource::ParamField { param_idx, .. }
                        if usize::from(param_idx) == idx
                )
            })
        });
        if is_receiver_or_documented(idx, name)
            || has_gmod_param_name_hint(db, id.get_file_id(), name)
            || feeds_installed_value
            || is_installer_param(db, id, idx)
            || is_filled_param(db, id, idx)
            || is_param_mutated(db, id, idx)
        {
            continue;
        }
        if *invalid_call.get_or_insert_with(|| {
            call_is_unreachable(
                db.get_flow_index().get_flow_tree(&file),
                call,
                prefix.get_syntax_id(),
            ) || !effective_call_realms_compatible(db, file, call.get_position(), id)
        }) {
            return;
        }
        let arg_idx =
            idx + usize::from(signature.is_colon_define) - usize::from(call.is_colon_call());
        let param_fact = args.get(arg_idx).and_then(|arg| {
            let mut value = unparenthesized_expr(arg);
            if let LuaExpr::NameExpr(ref name) = value {
                let refs = db.get_reference_index().get_local_reference(&file)?;
                let decl = refs.get_decl_id(&name.get_range())?;
                if refs.get_decl_references(&decl)?.mutable {
                    return None;
                }
                let (0, init) = crate::semantic::local_initializer_expr(db, decl)? else {
                    return None;
                };
                value = unparenthesized(init);
            }
            let typ = match value {
                LuaExpr::LiteralExpr(lit)
                    if !matches!(lit.get_literal(), Some(LuaLiteralToken::Dots(_))) =>
                {
                    crate::semantic::infer_literal_expr(db, cache, lit).ok()?
                }
                LuaExpr::TableExpr(table) if !table.is_array() => {
                    LuaType::TableConst(InFiled::new(file, table.get_range()))
                }
                LuaExpr::ClosureExpr(closure) => {
                    // This is the argument value, not inferred params of the
                    // callback or a dependency on its inferred body result.
                    LuaType::Signature(LuaSignatureId::from_closure(file, &closure))
                }
                _ => return None,
            };
            // Boolean literals are flow evidence: widening false would make
            // an ordinary parameter's `value or default` also return true.
            // A caller with a particular key doesn't prove the body
            // populated that key. Keep scalar evidence equally general for
            // local-table and global functions.
            let typ = if matches!(typ, LuaType::BooleanConst(_)) {
                typ
            } else {
                crate::widen_literal_type_for_assignment(&typ)
            };
            anchored_arg_contribution(
                id,
                idx,
                InFiled::new(file, arg.get_syntax_id()),
                typ,
                LuaInferenceProvenanceKind::ConcreteValue,
            )?
            .param_fact
        });
        contributions.push(Contribution {
            signature_id: id,
            param_idx: idx,
            param_fact,
            role: CallSiteParamRole::Ordinary,
        });
    }
}

fn collect_call_site_param_types(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    call_expr: LuaCallExpr,
    contributions: &mut Vec<Contribution>,
    installed_site: &mut crate::InstalledSiteRecord,
) -> Option<()> {
    let args = call_expr.get_args_list()?;
    let prefix_expr = call_expr.get_prefix_expr()?;
    collect_exact_colon_receiver_type(db, cache, file_id, &call_expr, &prefix_expr, contributions);

    let call_args = args.get_args().collect::<Vec<_>>();
    let _ = registry::collect_dispatch(
        db,
        cache,
        &call_expr,
        &prefix_expr,
        &call_args,
        contributions,
    );
    let colon_call_arg_shift = usize::from(call_expr.is_colon_call());
    collect_hook_callback_param_types(
        db,
        cache,
        scope,
        file_id,
        &call_expr,
        &call_args,
        contributions,
    );
    let target = super::call_target::call_target_of(db, file_id, &call_expr);
    if let Some(id) = target.as_ref().and_then(|t| t.declared) {
        collect_ordinary_params(
            db,
            cache,
            &call_expr,
            &prefix_expr,
            &call_args,
            id,
            contributions,
        );
        collect_documented_named_callback_params(
            db,
            cache,
            id,
            &call_expr,
            &call_args,
            contributions,
        );
        let _ = registry::collect_registration(
            db,
            cache,
            &call_expr,
            &prefix_expr,
            &call_args,
            id,
            contributions,
        );
    }
    let prefix_signatures =
        signature_ids_from_call_prefix(db, cache, scope, file_id, &call_expr, &prefix_expr, target);
    let mut signature_ids = prefix_signatures.signature_ids;
    let lookup_kind = prefix_signatures.lookup_kind;
    if signature_ids.is_empty()
        && call_args
            .iter()
            .any(|arg| matches!(arg, LuaExpr::ClosureExpr(_)))
    {
        match super::call_target::call_target_of(db, file_id, &call_expr) {
            Some(LuaCallTarget {
                declared: Some(signature_id),
                ..
            }) => signature_ids.push(signature_id),
            Some(target) => signature_ids = target.inferred,
            None => {}
        }
    }
    let candidate_signatures = prefix_signatures
        .installer_signature_ids
        .as_deref()
        .unwrap_or(&signature_ids);
    let infer = db.get_gmod_infer_index();
    let explicit_realm = (db.get_emmyrc().gmod.enabled && candidate_signatures.len() > 1)
        .then(|| {
            let lexical = infer.get_state_mask_at_offset(&file_id, call_expr.get_position());
            let declared = infer
                .get_member_annotation_realm_at_offset(&file_id, call_expr.get_position())?
                .state_mask();
            (matches!(
                declared,
                crate::GmodStateMask::CLIENT | crate::GmodStateMask::SERVER
            ) && lexical.is_compatible_with(declared))
            .then_some(declared)
        })
        .flatten();
    let installer_candidates = candidate_signatures
        .iter()
        .copied()
        .filter(|signature_id| {
            is_call_site_realm_compatible(db, file_id, call_expr.get_position(), *signature_id)
                && explicit_realm.is_none_or(|declared| {
                    let provider = infer.get_state_mask_at_offset(
                        &signature_id.get_file_id(),
                        signature_id.get_position(),
                    );
                    declared.is_compatible_with(provider)
                })
        })
        .collect::<Vec<_>>();
    if !installer_candidates.is_empty() {
        collect_installed_site_bindings(
            db,
            cache,
            file_id,
            &call_expr,
            &call_args,
            &installer_candidates,
            installed_site,
        );
    }
    let _ = scope;
    // A value holding several functions may call any of them.
    let is_pooled_callee =
        lookup_kind == SignatureLookupKind::InferredCallable && signature_ids.len() > 1;
    for signature_id in signature_ids.iter().copied() {
        if is_call_site_realm_compatible(db, file_id, call_expr.get_position(), signature_id) {
            collect_direct_callback_param_types(
                db,
                file_id,
                signature_id,
                &call_expr,
                &call_args,
                contributions,
            );
        }
    }
    for signature_id in signature_ids {
        if !is_call_site_realm_compatible(db, file_id, call_expr.get_position(), signature_id) {
            continue;
        }
        let Some(signature) = db.get_signature_index().get_declared(&signature_id) else {
            continue;
        };
        let expected_args = if signature.is_colon_define {
            signature.params.len() + usize::from(!call_expr.is_colon_call())
        } else {
            signature.params.len().saturating_sub(colon_call_arg_shift)
        };
        for arg_idx in 0..call_args.len().max(expected_args) {
            let arg = call_args.get(arg_idx);
            let is_implicit_receiver =
                signature.is_colon_define && !call_expr.is_colon_call() && arg_idx == 0;
            let is_explicit_receiver = !call_expr.is_colon_call()
                && arg_idx == 0
                && (signature.is_colon_define
                    || signature
                        .params
                        .first()
                        .is_some_and(|param| param == "self"));
            let is_exact_include_receiver =
                lookup_kind == SignatureLookupKind::IncludeReturnedMember && is_explicit_receiver;
            match lookup_kind {
                SignatureLookupKind::Direct => {}
                SignatureLookupKind::InferredCallable
                    if !arg.is_some_and(is_self_name_expr) && !is_explicit_receiver =>
                {
                    continue;
                }
                SignatureLookupKind::IncludeReturnedMember if !is_exact_include_receiver => {
                    continue;
                }
                _ => {}
            }
            if is_implicit_receiver && db.receiver_authority(signature_id) {
                continue;
            }
            let param_idx = if is_implicit_receiver {
                signature.params.len()
            } else if signature.is_colon_define && !call_expr.is_colon_call() {
                let Some(param_idx) = arg_idx.checked_sub(1) else {
                    continue;
                };
                param_idx
            } else if signature.is_colon_define {
                arg_idx
            } else {
                arg_idx + colon_call_arg_shift
            };
            if (!is_implicit_receiver && param_idx >= signature.params.len())
                || signature.param_docs.contains_key(&param_idx)
            {
                continue;
            }
            let installs_on_arg = is_installer_param(db, signature_id, param_idx);
            // A pooled call may reach any of its functions, so only its receiver types an installer.
            if is_pooled_callee && installs_on_arg && !is_explicit_receiver {
                continue;
            }
            if !is_implicit_receiver && !is_exact_include_receiver {
                let Some(param_name) = signature.params.get(param_idx) else {
                    continue;
                };
                if !has_gmod_param_name_hint(db, signature_id.get_file_id(), param_name)
                    && !installs_on_arg
                {
                    continue;
                }
            }
            if is_param_mutated(db, signature_id, param_idx) {
                continue;
            }
            let Some(arg) = arg else {
                if lookup_kind == SignatureLookupKind::Direct {
                    contributions.push((signature_id, param_idx, None).into());
                }
                continue;
            };
            let arg_syntax_id = arg.get_syntax_id();
            let arg_type = infer_supported_call_site_arg_type(
                db,
                cache,
                scope,
                file_id,
                arg.clone(),
                installs_on_arg,
                is_filled_param(db, signature_id, param_idx),
            )
            .filter(|(typ, _)| argument_type_is_usable(signature, param_idx, typ));
            let Some((arg_type, provenance_kind)) = arg_type else {
                if lookup_kind == SignatureLookupKind::Direct {
                    contributions.push((signature_id, param_idx, None).into());
                }
                continue;
            };

            let kind = if is_implicit_receiver || is_explicit_receiver || is_exact_include_receiver
            {
                LuaInferenceProvenanceKind::ContextualUnknown
            } else {
                provenance_kind
            };
            contributions.push(anchored_arg_contribution(
                signature_id,
                param_idx,
                InFiled::new(file_id, arg_syntax_id),
                arg_type,
                kind,
            )?);
        }
    }

    Some(())
}

fn prior_indexed_assignment(
    db: &DbIndex,
    file: FileId,
    call: &LuaCallExpr,
    receiver: Option<LuaExpr>,
    key: Option<LuaExpr>,
) -> Option<LuaMemberId> {
    let local = |expr: LuaExpr| {
        let LuaExpr::NameExpr(name) = expr else {
            return None;
        };
        db.get_reference_index()
            .get_var_reference_decl(&file, name.get_range())
    };
    let receiver = local(receiver?)?;
    let key = local(key?)?;
    for block in call.ancestors::<glua_parser::LuaBlock>() {
        let parent = block.syntax().parent()?;
        if LuaClosureExpr::cast(parent).is_some() {
            break;
        }
        let mut prior = None;
        for stat in block.get_stats() {
            if stat.get_range().contains(call.get_position()) {
                break;
            }
            let glua_parser::LuaStat::AssignStat(assign) = stat else {
                continue;
            };
            let (vars, _) = assign.get_var_and_expr_list();
            for var in vars {
                match var {
                    LuaVarExpr::NameExpr(name)
                        if local(LuaExpr::NameExpr(name.clone()))
                            .is_some_and(|id| id == key || id == receiver) =>
                    {
                        return None;
                    }
                    LuaVarExpr::IndexExpr(index)
                        if index.get_prefix_expr().and_then(local) == Some(receiver) =>
                    {
                        let LuaIndexKey::Expr(expr) = index.get_index_key()? else {
                            continue;
                        };
                        if local(expr) == Some(key) {
                            prior = Some(LuaMemberId::new(index.get_syntax_id(), file));
                        }
                    }
                    _ => {}
                }
            }
        }
        if prior.is_some() {
            return prior;
        }
    }
    None
}

fn collect_installed_site_bindings(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature_ids: &[LuaSignatureId],
    record: &mut crate::InstalledSiteRecord,
) {
    if function_summary::is_forwarding_call_site(db, file_id, call_expr.get_range()) {
        return;
    }
    // A method definition in Shared source does not establish which realm
    // invokes that method. Its two realm-specific callees are both possible
    // shape producers, but neither can turn a divergent positional protocol
    // into authoritative parameter evidence for the other.
    let realm_ambiguous_callback = signature_ids.len() == 2 && db.get_emmyrc().gmod.enabled && {
        let infer = db.get_gmod_infer_index();
        let realm = |id: LuaSignatureId| {
            infer.get_state_mask_at_offset(&id.get_file_id(), id.get_position())
        };
        let first = realm(signature_ids[0]);
        let second = realm(signature_ids[1]);
        ((first == crate::GmodStateMask::CLIENT && second == crate::GmodStateMask::SERVER)
            || (first == crate::GmodStateMask::SERVER && second == crate::GmodStateMask::CLIENT))
            && call_expr
                .ancestors::<LuaClosureExpr>()
                .next()
                .and_then(|closure| closure.get_parent::<LuaFuncStat>())
                .and_then(|stat| stat.get_func_name())
                .is_some_and(|name| matches!(name, LuaVarExpr::IndexExpr(_)))
    };
    let paired_summaries = realm_ambiguous_callback.then(|| {
        [
            function_summary::installer_summary(db, signature_ids[0]),
            function_summary::installer_summary(db, signature_ids[1]),
        ]
    });
    let mut call_conditional: Option<bool> = None;
    let mut candidate_bindings: Vec<(usize, crate::InstalledBinding)> = Vec::new();
    for (candidate_idx, signature_id) in signature_ids.iter().copied().enumerate() {
        if crate::signature_is_builtin(db, signature_id, "table.Inherit") {
            candidate_bindings.extend(
                table_inherit_bindings(db, cache, file_id, call_expr, call_args, signature_id)
                    .into_iter()
                    .map(|binding| (candidate_idx, binding)),
            );
            continue;
        }
        let summary = paired_summaries.as_ref().map_or_else(
            || function_summary::installer_summary(db, signature_id),
            |summaries| summaries[candidate_idx].clone(),
        );
        let Some(summary) = summary else {
            continue;
        };
        let Some(signature) = db.get_signature_index().get_declared(&signature_id) else {
            continue;
        };
        for effect in &summary.effects {
            let (mut owners, receiver_conditional) = installed_receiver_owners(
                db,
                cache,
                file_id,
                call_expr,
                call_args,
                &signature,
                &effect.receiver,
            );
            // A class takes the field from the write in the function's body.
            if effect.on_passed_table {
                owners.retain(|owner| !matches!(owner, crate::DynamicFieldOwner::Type(_)));
            }
            if owners.is_empty() {
                continue;
            }
            let (field_names, key_open, key_conditional) = installer_key_eval_for_source(
                db,
                cache,
                file_id,
                call_expr,
                call_args,
                &signature,
                &effect.key,
            )
            .into_field_names();
            if key_open
                && !matches!(
                    effect.receiver,
                    super::function_summary::InstallerReceiver::Param { .. }
                )
            {
                record.open_owners.extend(owners.iter().cloned());
            }
            for nested in &effect.nested {
                let (nested_owners, nested_receiver_conditional) = installed_receiver_owners(
                    db,
                    cache,
                    file_id,
                    call_expr,
                    call_args,
                    &signature,
                    &nested.receiver,
                );
                if nested_owners.is_empty() {
                    continue;
                }
                let (nested_names, nested_open, nested_conditional) =
                    installer_key_eval_for_source(
                        db,
                        cache,
                        file_id,
                        call_expr,
                        call_args,
                        &signature,
                        &nested.key,
                    )
                    .into_field_names();
                if nested_open
                    && !matches!(
                        nested.receiver,
                        super::function_summary::InstallerReceiver::Param { .. }
                    )
                {
                    record.open_owners.extend(nested_owners.iter().cloned());
                }
                for owner in &nested_owners {
                    for field_name in &nested_names {
                        candidate_bindings.push((
                            candidate_idx,
                            crate::InstalledBinding {
                                owner: owner.clone(),
                                field_name: field_name.clone(),
                                signature_id,
                                write_ordinal: effect.ordinal,
                                definition: nested.lhs.clone(),
                                rhs: None,
                                rhs_access: crate::InstalledRhsAccess::Whole,
                                rhs_unknown: true,
                                prior_element: None,
                                conditional: nested_conditional || nested_receiver_conditional,
                                deferred: true,
                                fallback: false,
                                forwarding: Vec::new(),
                            },
                        ));
                    }
                }
            }
            if field_names.is_empty() {
                continue;
            }
            let rhs_access = installer_rhs_access(&effect.key, &effect.rhs);
            let ambiguous_value = paired_summaries.as_ref().is_some_and(|summaries| {
                matches!(
                    effect.receiver,
                    function_summary::InstallerReceiver::Path { .. }
                ) && effect.key.is_fixed()
                    && matches!(
                        effect.rhs,
                        function_summary::InstallerRhsSource::Param { .. }
                            | function_summary::InstallerRhsSource::ParamField { .. }
                    )
                    && !summaries[candidate_idx ^ 1].as_ref().is_some_and(|other| {
                        db.get_signature_index()
                            .get_declared(&signature_ids[candidate_idx ^ 1])
                            .is_some_and(|other_sig| {
                                other_sig.is_colon_define == signature.is_colon_define
                            })
                            && other.effects.iter().any(|candidate| {
                                candidate.receiver == effect.receiver
                                    && candidate.key == effect.key
                                    && candidate.rhs == effect.rhs
                            })
                    })
            });
            let (rhs, rhs_unknown) = if ambiguous_value {
                (None, true)
            } else {
                installer_rhs_locator(
                    file_id,
                    signature_id,
                    call_expr,
                    call_args,
                    &signature,
                    effect.rhs.clone(),
                )
            };
            let prior_element = match (&effect.receiver, &effect.key) {
                (
                    function_summary::InstallerReceiver::Param {
                        param_idx: receiver,
                    },
                    function_summary::InstallerKeySource::Param { param_idx: key },
                ) if field_names
                    .iter()
                    .any(|name| crate::is_synthetic_installed_field_name(name)) =>
                {
                    let actual = |idx| formal_actual_expr(call_expr, call_args, &signature, idx);
                    prior_indexed_assignment(
                        db,
                        file_id,
                        call_expr,
                        actual(*receiver),
                        actual(*key),
                    )
                }
                _ => None,
            };
            for owner in &owners {
                for field_name in &field_names {
                    let conditional = effect.conditional
                        || receiver_conditional
                        || key_conditional
                        || *call_conditional.get_or_insert_with(|| {
                            function_summary::call_is_conditional(call_expr)
                        });
                    candidate_bindings.push((
                        candidate_idx,
                        crate::InstalledBinding {
                            owner: owner.clone(),
                            field_name: field_name.clone(),
                            signature_id,
                            write_ordinal: effect.ordinal,
                            definition: effect.lhs.clone(),
                            rhs: rhs.clone(),
                            rhs_access: rhs_access.clone(),
                            rhs_unknown,
                            prior_element,
                            conditional,
                            deferred: false,
                            fallback: effect.on_passed_table,
                            forwarding: effect.forwarding.clone(),
                        },
                    ));
                }
            }
        }
        if !summary.represented {
            for receiver in &summary.open_receivers {
                if matches!(
                    receiver.receiver,
                    super::function_summary::InstallerReceiver::Param { .. }
                ) {
                    continue;
                }
                let (owners, _) = installed_receiver_owners(
                    db,
                    cache,
                    file_id,
                    call_expr,
                    call_args,
                    &signature,
                    &receiver.receiver,
                );
                record.open_owners.extend(owners);
            }
        }
    }

    let candidate_count = signature_ids.len();
    let mut producers: HashMap<(crate::DynamicFieldOwner, smol_str::SmolStr), HashSet<usize>> =
        HashMap::default();
    let mut conditional_keys: HashSet<(crate::DynamicFieldOwner, smol_str::SmolStr)> =
        HashSet::default();
    for (candidate_idx, binding) in &candidate_bindings {
        let key = (binding.owner.clone(), binding.field_name.clone());
        producers
            .entry(key.clone())
            .or_default()
            .insert(*candidate_idx);
        if binding.conditional {
            conditional_keys.insert(key);
        }
    }
    for (_, mut binding) in candidate_bindings {
        let key = (binding.owner.clone(), binding.field_name.clone());
        let produced = producers.get(&key).map_or(0, HashSet::len);
        if produced < candidate_count || conditional_keys.contains(&key) {
            binding.conditional = true;
        }
        record.bindings.push(binding);
    }
}

/// What `table.Inherit(target, base)` sets on `target`: `BaseClass`, and every
/// field of `base` it lacks.
fn table_inherit_bindings(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature_id: LuaSignatureId,
) -> Vec<crate::InstalledBinding> {
    let [target, base, ..] = call_args else {
        return Vec::new();
    };
    let (owners, receiver_conditional) = installed_owners_from_expr(db, cache, file_id, target);
    let conditional = receiver_conditional || function_summary::call_is_conditional(call_expr);
    owners
        .iter()
        .flat_map(|owner| {
            ["BaseClass", crate::FILLING_TABLE_FIELD].map(|field_name| crate::InstalledBinding {
                owner: owner.clone(),
                field_name: field_name.into(),
                signature_id,
                write_ordinal: 0,
                definition: InFiled::new(
                    signature_id.get_file_id(),
                    rowan::TextRange::empty(signature_id.get_position()),
                ),
                rhs: Some(InFiled::new(file_id, base.get_range())),
                rhs_access: crate::InstalledRhsAccess::Whole,
                rhs_unknown: false,
                prior_element: None,
                conditional,
                deferred: false,
                fallback: false,
                forwarding: Vec::new(),
            })
        })
        .collect()
}

fn colon_receiver_expr(call_expr: &LuaCallExpr) -> Option<LuaExpr> {
    if !call_expr.is_colon_call() {
        return None;
    }
    let LuaExpr::IndexExpr(index_expr) = call_expr.get_prefix_expr()? else {
        return None;
    };
    index_expr.get_prefix_expr()
}

pub(super) enum FormalActual {
    Present(LuaExpr),
    DefinitelyNil,
    PossiblyExpanded,
}

pub(super) fn formal_actual_status(
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
    param_idx: u16,
) -> FormalActual {
    let idx = usize::from(param_idx);
    let arg_index = if signature.is_colon_define {
        if call_expr.is_colon_call() {
            Some(idx)
        } else {
            Some(idx + 1)
        }
    } else if call_expr.is_colon_call() {
        if idx == 0 {
            return colon_receiver_expr(call_expr)
                .map_or(FormalActual::DefinitelyNil, FormalActual::Present);
        }
        Some(idx - 1)
    } else {
        Some(idx)
    };
    let Some(arg_index) = arg_index else {
        return FormalActual::DefinitelyNil;
    };
    if let Some(actual) = call_args.get(arg_index) {
        return FormalActual::Present(actual.clone());
    }
    if call_args
        .last()
        .is_some_and(crate::compilation::analyzer::expr_expands_to_fill_slots)
    {
        FormalActual::PossiblyExpanded
    } else {
        FormalActual::DefinitelyNil
    }
}

fn formal_actual_expr(
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
    param_idx: u16,
) -> Option<LuaExpr> {
    match formal_actual_status(call_expr, call_args, signature, param_idx) {
        FormalActual::Present(actual) => Some(actual),
        FormalActual::DefinitelyNil | FormalActual::PossiblyExpanded => None,
    }
}

fn implicit_self_actual_expr(
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
) -> Option<LuaExpr> {
    if call_expr.is_colon_call() {
        colon_receiver_expr(call_expr)
    } else if signature.is_colon_define {
        call_args.first().cloned()
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum InstallerKeyValue {
    String(smol_str::SmolStr),
    Integer(i64),
    Boolean(bool),
}

impl InstallerKeyValue {
    fn field_name(&self) -> smol_str::SmolStr {
        match self {
            Self::String(value) => crate::encode_installed_string_key(value),
            Self::Integer(value) => crate::encode_installed_integer_key(*value),
            Self::Boolean(value) => crate::encode_installed_boolean_key(*value),
        }
    }

    fn concat_text(&self) -> Option<smol_str::SmolStr> {
        match self {
            Self::String(value) => Some(value.clone()),
            Self::Integer(value) => Some(smol_str::SmolStr::new(value.to_string())),
            Self::Boolean(_) => None,
        }
    }

    fn to_string_text(&self) -> smol_str::SmolStr {
        match self {
            Self::String(value) => value.clone(),
            Self::Integer(value) => smol_str::SmolStr::new(value.to_string()),
            Self::Boolean(true) => smol_str::SmolStr::new("true"),
            Self::Boolean(false) => smol_str::SmolStr::new("false"),
        }
    }
}

#[derive(Debug, Clone, Default)]
struct InstallerKeyEval {
    values: Vec<InstallerKeyValue>,
    may_be_nil: bool,
    open: bool,
}

impl InstallerKeyEval {
    fn values(values: Vec<InstallerKeyValue>) -> Self {
        Self {
            values,
            ..Default::default()
        }
    }

    fn nil() -> Self {
        Self {
            may_be_nil: true,
            ..Default::default()
        }
    }

    fn unknown() -> Self {
        Self {
            may_be_nil: true,
            open: true,
            ..Default::default()
        }
    }

    fn merge(mut self, other: Self) -> Self {
        self.values.extend(other.values);
        self.may_be_nil |= other.may_be_nil;
        self.open |= other.open;
        self
    }

    fn into_field_names(mut self) -> (Vec<smol_str::SmolStr>, bool, bool) {
        self.values.sort_unstable();
        self.values.dedup();
        // A call installs one selected key. The key/value correlation still
        // holds, but an alternative cannot prove its slot is present.
        let conditional = self.values.len() > 1 || self.open || self.may_be_nil;
        (
            self.values
                .into_iter()
                .map(|value| value.field_name())
                .collect(),
            self.open,
            conditional,
        )
    }
}

// An over-budget result is open, never a truncated finite set of keys.
const MAX_INSTALLER_CONCAT_KEYS: usize = 128;
const MAX_INSTALLER_CONCAT_BYTES: usize = 64 * 1024;

fn concat_installer_keys(parts: impl IntoIterator<Item = InstallerKeyEval>) -> InstallerKeyEval {
    let mut prefixes = vec![smol_str::SmolStr::new("")];
    let mut open = false;
    for part in parts {
        open |= part.open;
        if prefixes.is_empty() {
            continue;
        }
        let mut suffixes = part
            .values
            .iter()
            .filter_map(InstallerKeyValue::concat_text)
            .take(MAX_INSTALLER_CONCAT_KEYS + 1)
            .collect::<Vec<_>>();
        if suffixes.len() > MAX_INSTALLER_CONCAT_KEYS {
            return InstallerKeyEval::unknown();
        }
        suffixes.sort_unstable();
        suffixes.dedup();
        if suffixes.is_empty() {
            prefixes.clear();
            continue;
        }
        let Some(capacity) = installer_concat_capacity(&prefixes, &suffixes) else {
            return InstallerKeyEval::unknown();
        };
        let mut result = Vec::with_capacity(capacity);
        for prefix in &prefixes {
            for suffix in &suffixes {
                let mut value = String::with_capacity(prefix.len() + suffix.len());
                value.push_str(prefix.as_str());
                value.push_str(suffix.as_str());
                result.push(smol_str::SmolStr::new(value));
            }
        }
        result.sort_unstable();
        result.dedup();
        prefixes = result;
    }
    InstallerKeyEval {
        values: prefixes
            .into_iter()
            .map(InstallerKeyValue::String)
            .collect(),
        may_be_nil: false,
        open,
    }
}

fn installer_concat_capacity(
    prefixes: &[smol_str::SmolStr],
    suffixes: &[smol_str::SmolStr],
) -> Option<usize> {
    let count = prefixes.len().checked_mul(suffixes.len())?;
    if count > MAX_INSTALLER_CONCAT_KEYS {
        return None;
    }
    let bytes = |parts: &[smol_str::SmolStr]| {
        parts
            .iter()
            .try_fold(0usize, |total, part| total.checked_add(part.len()))
    };
    let bytes_from_prefixes = bytes(prefixes)?.checked_mul(suffixes.len())?;
    let bytes_from_suffixes = bytes(suffixes)?.checked_mul(prefixes.len())?;
    (bytes_from_prefixes.checked_add(bytes_from_suffixes)? <= MAX_INSTALLER_CONCAT_BYTES)
        .then_some(count)
}

fn installer_key_eval_for_source(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
    source: &super::function_summary::InstallerKeySource,
) -> InstallerKeyEval {
    use super::function_summary::InstallerKeySource;
    match source {
        InstallerKeySource::Literal(value) => {
            InstallerKeyEval::values(vec![InstallerKeyValue::String(value.clone())])
        }
        InstallerKeySource::Integer(value) => {
            InstallerKeyEval::values(vec![InstallerKeyValue::Integer(*value)])
        }
        InstallerKeySource::Boolean(value) => {
            InstallerKeyEval::values(vec![InstallerKeyValue::Boolean(*value)])
        }
        InstallerKeySource::Nil => InstallerKeyEval::nil(),
        InstallerKeySource::Param { param_idx } => {
            match formal_actual_status(call_expr, call_args, signature, *param_idx) {
                FormalActual::Present(actual) => installer_key_eval_for_arg(db, cache, &actual),
                FormalActual::DefinitelyNil => InstallerKeyEval::nil(),
                FormalActual::PossiblyExpanded => InstallerKeyEval::unknown(),
            }
        }
        InstallerKeySource::ParamField { param_idx, field } => {
            match formal_actual_status(call_expr, call_args, signature, *param_idx) {
                FormalActual::Present(actual) => {
                    installer_key_eval_for_field(db, cache, file_id, &actual, field)
                }
                FormalActual::DefinitelyNil => InstallerKeyEval::nil(),
                FormalActual::PossiblyExpanded => InstallerKeyEval::unknown(),
            }
        }
        InstallerKeySource::Concat { parts } => concat_installer_keys(parts.iter().map(|part| {
            installer_key_eval_for_source(db, cache, file_id, call_expr, call_args, signature, part)
        })),
        InstallerKeySource::ToString { inner } => {
            let eval = installer_key_eval_for_source(
                db, cache, file_id, call_expr, call_args, signature, inner,
            );
            let mut values = eval
                .values
                .iter()
                .map(|value| InstallerKeyValue::String(value.to_string_text()))
                .collect::<Vec<_>>();
            if eval.may_be_nil {
                values.push(InstallerKeyValue::String(smol_str::SmolStr::new("nil")));
            }
            InstallerKeyEval {
                values,
                may_be_nil: false,
                open: eval.open,
            }
        }
        InstallerKeySource::Default { left, right } => {
            let left_eval = installer_key_eval_for_source(
                db, cache, file_id, call_expr, call_args, signature, left,
            );
            let right_eval = installer_key_eval_for_source(
                db, cache, file_id, call_expr, call_args, signature, right,
            );
            let left_has_false = left_eval
                .values
                .contains(&InstallerKeyValue::Boolean(false));
            let mut values = left_eval
                .values
                .iter()
                .filter(|value| **value != InstallerKeyValue::Boolean(false))
                .cloned()
                .collect::<Vec<_>>();
            let right_reachable = left_eval.open || left_eval.may_be_nil || left_has_false;
            if right_reachable {
                values.extend(right_eval.values.iter().cloned());
            }
            InstallerKeyEval {
                values,
                may_be_nil: right_reachable && right_eval.may_be_nil,
                open: left_eval.open || (right_reachable && right_eval.open),
            }
        }
    }
}

fn installer_key_eval_for_arg(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    arg: &LuaExpr,
) -> InstallerKeyEval {
    let unparenthesized = unparenthesized_expr(arg);
    if let LuaExpr::LiteralExpr(literal) = &unparenthesized {
        match literal.get_literal() {
            Some(glua_parser::LuaLiteralToken::String(token)) => {
                return InstallerKeyEval::values(vec![InstallerKeyValue::String(
                    smol_str::SmolStr::new(token.get_value()),
                )]);
            }
            Some(glua_parser::LuaLiteralToken::Number(token)) => {
                return match token.get_number_value() {
                    glua_parser::NumberResult::Int(value) => {
                        InstallerKeyEval::values(vec![InstallerKeyValue::Integer(value)])
                    }
                    glua_parser::NumberResult::Uint(value) => {
                        if let Ok(value) = i64::try_from(value) {
                            InstallerKeyEval::values(vec![InstallerKeyValue::Integer(value)])
                        } else {
                            InstallerKeyEval::unknown()
                        }
                    }
                    glua_parser::NumberResult::Float(_) => InstallerKeyEval::unknown(),
                };
            }
            Some(glua_parser::LuaLiteralToken::Bool(token)) => {
                return InstallerKeyEval::values(vec![InstallerKeyValue::Boolean(token.is_true())]);
            }
            Some(glua_parser::LuaLiteralToken::Nil(_)) => return InstallerKeyEval::nil(),
            _ => return InstallerKeyEval::unknown(),
        }
    }
    match infer_expr(db, cache, arg.clone()) {
        Ok(typ) => installer_key_eval_from_type(&typ),
        Err(_) => InstallerKeyEval::unknown(),
    }
}

fn installer_key_eval_from_type(typ: &LuaType) -> InstallerKeyEval {
    match typ {
        LuaType::StringConst(value) | LuaType::DocStringConst(value) => {
            InstallerKeyEval::values(vec![InstallerKeyValue::String(smol_str::SmolStr::new(
                value.as_str(),
            ))])
        }
        LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => {
            InstallerKeyEval::values(vec![InstallerKeyValue::Integer(*value)])
        }
        LuaType::BooleanConst(value) | LuaType::DocBooleanConst(value) => {
            InstallerKeyEval::values(vec![InstallerKeyValue::Boolean(*value)])
        }
        LuaType::Nil => InstallerKeyEval::nil(),
        LuaType::Never => InstallerKeyEval::default(),
        LuaType::Union(union_type) => union_type
            .types()
            .fold(InstallerKeyEval::default(), |eval, member| {
                eval.merge(installer_key_eval_from_type(member))
            }),
        LuaType::MultiLineUnion(union_type) => union_type
            .get_unions()
            .iter()
            .fold(InstallerKeyEval::default(), |eval, (member, _)| {
                eval.merge(installer_key_eval_from_type(member))
            }),
        LuaType::TypeGuard(inner) => installer_key_eval_from_type(inner),
        LuaType::Any | LuaType::Unknown => InstallerKeyEval::unknown(),
        _ => InstallerKeyEval {
            values: Vec::new(),
            may_be_nil: false,
            open: true,
        },
    }
}

fn installer_key_eval_for_field(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    arg: &LuaExpr,
    field: &str,
) -> InstallerKeyEval {
    let unparenthesized = unparenthesized_expr(arg);
    if let LuaExpr::TableExpr(table_expr) = &unparenthesized {
        return installer_table_expr_field_eval(db, cache, file_id, table_expr, field);
    }
    match infer_expr(db, cache, arg.clone()) {
        Ok(typ) => installer_key_eval_for_field_type(db, cache, &typ, field, arg.get_position()),
        Err(_) => InstallerKeyEval::unknown(),
    }
}

fn installer_table_expr_field_eval(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    _file_id: FileId,
    table_expr: &glua_parser::LuaTableExpr,
    field: &str,
) -> InstallerKeyEval {
    let mut last_value: Option<LuaExpr> = None;
    let mut computed_may_override = false;
    for member in table_expr.get_fields() {
        let Some(field_key) = member.get_field_key() else {
            continue;
        };
        match field_key {
            LuaIndexKey::Name(name) => {
                if name.get_name_text() == field {
                    last_value = member.get_value_expr();
                }
            }
            LuaIndexKey::String(value) => {
                if value.get_value() == field {
                    last_value = member.get_value_expr();
                }
            }
            LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_) => {}
            LuaIndexKey::Expr(expr) => {
                let expr = unparenthesized_expr(&expr);
                match &expr {
                    LuaExpr::LiteralExpr(literal) => match literal.get_literal() {
                        Some(glua_parser::LuaLiteralToken::String(value))
                            if value.get_value() == field =>
                        {
                            last_value = member.get_value_expr();
                        }
                        Some(
                            glua_parser::LuaLiteralToken::String(_)
                            | glua_parser::LuaLiteralToken::Nil(_),
                        ) => {}
                        _ => computed_may_override = true,
                    },
                    _ => computed_may_override = true,
                }
            }
        }
    }
    let mut eval = match last_value {
        Some(value) => installer_key_eval_for_arg(db, cache, &value),
        None => InstallerKeyEval::nil(),
    };
    if computed_may_override {
        eval.open = true;
    }
    eval
}

fn installer_key_eval_for_field_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    typ: &LuaType,
    field: &str,
    position: TextSize,
) -> InstallerKeyEval {
    match typ {
        LuaType::Union(union_type) => {
            union_type
                .types()
                .fold(InstallerKeyEval::default(), |eval, member| {
                    eval.merge(installer_key_eval_for_field_type(
                        db, cache, member, field, position,
                    ))
                })
        }
        LuaType::MultiLineUnion(union_type) => {
            union_type
                .get_unions()
                .iter()
                .fold(InstallerKeyEval::default(), |eval, (member, _)| {
                    eval.merge(installer_key_eval_for_field_type(
                        db, cache, member, field, position,
                    ))
                })
        }
        LuaType::TypeGuard(inner) => {
            installer_key_eval_for_field_type(db, cache, inner, field, position)
        }
        LuaType::Nil => InstallerKeyEval::nil(),
        LuaType::TableConst(table) => {
            if let Some(eval) = installer_assigned_key_eval(db, cache, table, field, position) {
                return eval;
            }
            if let Some(table_expr) = table_literal_expr(db, table) {
                return installer_table_expr_field_eval(
                    db,
                    cache,
                    table.file_id,
                    &table_expr,
                    field,
                );
            }
            match member_field_eval(db, typ, field) {
                Some(eval) => eval,
                None => InstallerKeyEval::nil(),
            }
        }
        LuaType::Ref(_) | LuaType::Def(_) | LuaType::Instance(_) | LuaType::MergedTable(_) => {
            match member_field_eval(db, typ, field) {
                Some(eval) => eval,
                None => InstallerKeyEval {
                    values: Vec::new(),
                    may_be_nil: true,
                    open: true,
                },
            }
        }
        LuaType::Any | LuaType::Unknown => InstallerKeyEval::unknown(),
        _ => InstallerKeyEval {
            values: Vec::new(),
            may_be_nil: false,
            open: true,
        },
    }
}

// The original constructor is exact only if no assignment to this slot
// reaches the call. Consult the normal member history before using its syntax.
fn installer_assigned_key_eval(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    table: &InFiled<TextRange>,
    field: &str,
    position: TextSize,
) -> Option<InstallerKeyEval> {
    let member_index = db.get_member_index();
    let owner = LuaMemberOwner::Element(table.clone());
    let member_item = member_index.get_member_item(&owner, &LuaMemberKey::name(field))?;
    let file_id = cache.get_file_id();
    let visible = member_item.visible_member_ids_with_realm_at_offset(db, &file_id, position);
    if !visible
        .iter()
        .any(|id| id.get_syntax_id().get_kind() == glua_parser::LuaSyntaxKind::IndexExpr)
    {
        return None;
    }
    Some(
        visible
            .into_iter()
            .fold(InstallerKeyEval::default(), |eval, id| {
                let key = if id.file_id == file_id {
                    get_member_value_expr(db, id)
                        .map(|expr| installer_key_eval_for_arg(db, cache, &expr))
                } else {
                    None
                };
                eval.merge(key.unwrap_or_else(|| {
                    LuaMemberIndexItem::One(id)
                        .resolve_type(db)
                        .map(|typ| installer_key_eval_from_type(&typ))
                        .unwrap_or_else(|_| InstallerKeyEval::unknown())
                }))
            }),
    )
}

fn table_literal_expr(
    db: &DbIndex,
    table: &InFiled<TextRange>,
) -> Option<glua_parser::LuaTableExpr> {
    let root = db
        .get_vfs()
        .syntax_tree_around(&table.file_id, table.value)?
        .get_red_root();
    let node = root.covering_element(table.value);
    node.ancestors()
        .find_map(glua_parser::LuaTableExpr::cast)
        .filter(|expr| expr.get_range() == table.value)
}

fn member_field_eval(db: &DbIndex, typ: &LuaType, field: &str) -> Option<InstallerKeyEval> {
    let infos = crate::find_members_with_key(db, typ, LuaMemberKey::name(field), true)?;
    if infos.is_empty() {
        return None;
    }
    let mut eval = InstallerKeyEval::default();
    for info in infos {
        eval = eval.merge(installer_key_eval_from_type(&info.typ));
    }
    Some(eval)
}

fn installer_rhs_access(
    key: &super::function_summary::InstallerKeySource,
    rhs: &super::function_summary::InstallerRhsSource,
) -> crate::InstalledRhsAccess {
    use super::function_summary::{InstallerKeySource, InstallerRhsSource};
    match (key, rhs) {
        (
            InstallerKeySource::Param {
                param_idx: key_param,
            },
            InstallerRhsSource::Param {
                param_idx: rhs_param,
            },
        ) if key_param == rhs_param => crate::InstalledRhsAccess::KeyValue,
        (
            InstallerKeySource::ParamField {
                param_idx: key_param,
                field: key_field,
            },
            InstallerRhsSource::Param {
                param_idx: rhs_param,
            },
        ) if key_param == rhs_param => crate::InstalledRhsAccess::CorrelatedArm {
            key_field: key_field.clone(),
            rhs_field: None,
        },
        (
            InstallerKeySource::ParamField {
                param_idx: key_param,
                field: key_field,
            },
            InstallerRhsSource::ParamField {
                param_idx: rhs_param,
                field: rhs_field,
            },
        ) if key_param == rhs_param => crate::InstalledRhsAccess::CorrelatedArm {
            key_field: key_field.clone(),
            rhs_field: Some(rhs_field.clone()),
        },
        (_, InstallerRhsSource::ParamField { field, .. }) => {
            crate::InstalledRhsAccess::Field(field.clone())
        }
        _ => crate::InstalledRhsAccess::Whole,
    }
}

fn installer_rhs_locator(
    file_id: FileId,
    signature_id: LuaSignatureId,
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
    source: super::function_summary::InstallerRhsSource,
) -> (Option<InFiled<TextRange>>, bool) {
    match source {
        super::function_summary::InstallerRhsSource::Param { param_idx }
        | super::function_summary::InstallerRhsSource::ParamField { param_idx, .. } => {
            match formal_actual_status(call_expr, call_args, signature, param_idx) {
                FormalActual::Present(actual) => {
                    (Some(InFiled::new(file_id, actual.get_range())), false)
                }
                FormalActual::DefinitelyNil => (None, false),
                FormalActual::PossiblyExpanded => (None, true),
            }
        }
        super::function_summary::InstallerRhsSource::Nil => (None, false),
        super::function_summary::InstallerRhsSource::Unknown => (None, true),
        super::function_summary::InstallerRhsSource::Definition { range, .. } => {
            (Some(InFiled::new(signature_id.get_file_id(), range)), false)
        }
    }
}

fn installed_receiver_owners(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
    receiver: &super::function_summary::InstallerReceiver,
) -> (Vec<crate::DynamicFieldOwner>, bool) {
    use super::function_summary::InstallerReceiver;
    match receiver {
        InstallerReceiver::Captured { table, .. } => (
            vec![crate::canonical_dynamic_field_owner(
                db,
                crate::DynamicFieldOwner::Table(table.clone()),
            )],
            false,
        ),
        InstallerReceiver::Path { path } => {
            (installed_path_owner(db, path).into_iter().collect(), false)
        }
        InstallerReceiver::Param { param_idx } => {
            formal_actual_expr(call_expr, call_args, signature, *param_idx)
                .map(|expr| installed_owners_from_expr(db, cache, file_id, &expr))
                .unwrap_or_default()
        }
        InstallerReceiver::ImplicitSelf => {
            implicit_self_actual_expr(call_expr, call_args, signature)
                .map(|expr| installed_owners_from_expr(db, cache, file_id, &expr))
                .unwrap_or_default()
        }
    }
}

fn installed_path_owner(db: &DbIndex, path: &str) -> Option<crate::DynamicFieldOwner> {
    let owner = LuaMemberOwner::GlobalPath(crate::GlobalId::new(path));
    let canonical = db.get_member_index().canonical_owner(owner);
    crate::dynamic_field_owner_of(db, &canonical)
}

/// The class a `---@type` declares a local to be of. The local's fields are the
/// class's then, even where a table literal is its first value.
fn declared_class(db: &DbIndex, decl_id: LuaDeclId) -> Option<LuaTypeDeclId> {
    let type_index = db.get_type_index();
    let declared = type_index.get_type_cache(&decl_id.into())?;
    if !declared.is_doc() {
        return None;
    }
    let class = match declared.as_type() {
        LuaType::Ref(class) => class,
        LuaType::Union(union) => match union.nullable_inner()? {
            LuaType::Ref(class) => class,
            _ => return None,
        },
        _ => return None,
    };
    type_index
        .get_type_decl(class)?
        .is_class()
        .then(|| class.clone())
}

fn installed_owners_from_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    expr: &LuaExpr,
) -> (Vec<crate::DynamicFieldOwner>, bool) {
    let unparenthesized = unparenthesized_expr(expr);
    match &unparenthesized {
        LuaExpr::TableExpr(table_expr) => {
            return (
                vec![crate::canonical_dynamic_field_owner(
                    db,
                    crate::DynamicFieldOwner::Table(InFiled::new(file_id, table_expr.get_range())),
                )],
                false,
            );
        }
        LuaExpr::NameExpr(name_expr) => {
            if let Some(refs) = db.get_reference_index().get_local_reference(&file_id)
                && let Some(decl_id) = refs.get_decl_id(&name_expr.get_range())
                && let Some(decl) = db.get_decl_index().get_decl(&decl_id)
            {
                // The source declaration points at the original table, not
                // the current receiver after reassignment. Use normal flow
                // inference for any mutable receiver.
                if refs.get_decl_references(&decl_id).is_some_and(|reference| {
                    !reference.is_written_after_declaration(decl_id.position)
                }) && let Some(table_syntax) = decl.table_literal_initializer()
                {
                    if let Some(class) = declared_class(db, decl_id) {
                        return (vec![crate::DynamicFieldOwner::Type(class)], false);
                    }
                    if let Some(root) = db.get_vfs().get_syntax_tree(&file_id) {
                        if let Some(range) = syntax_range_in_file_root(root, table_syntax) {
                            return (
                                vec![crate::canonical_dynamic_field_owner(
                                    db,
                                    crate::DynamicFieldOwner::Table(InFiled::new(file_id, range)),
                                )],
                                false,
                            );
                        }
                    }
                }
                if matches!(decl.extra, LuaDeclExtra::Local { .. }) {
                    // A local holding a path to a global table can still be
                    // resolved through its initializer.
                } else if let Some(owner) =
                    installed_literal_global_path_owner(db, file_id, &unparenthesized)
                {
                    return (vec![owner], false);
                }
            } else if let Some(owner) =
                installed_literal_global_path_owner(db, file_id, &unparenthesized)
            {
                return (vec![owner], false);
            }
        }
        LuaExpr::IndexExpr(_) => {
            if let Some(owner) = installed_literal_global_path_owner(db, file_id, &unparenthesized)
            {
                return (vec![owner], false);
            }
        }
        _ => {}
    }
    let mut owners = Vec::new();
    let mut conditional = false;
    if let Ok(typ) = infer_expr(db, cache, unparenthesized.clone()) {
        let mut visited = HashSet::default();
        collect_installed_owners_for_type(db, &typ, &mut owners, &mut conditional, &mut visited);
    }
    if owners.is_empty() {
        if let Some(owner) = installed_literal_global_path_owner(db, file_id, &unparenthesized) {
            owners.push(owner);
        }
    }
    (owners, conditional)
}

fn syntax_range_in_file_root(
    root: &crate::LuaSyntaxTree,
    syntax_id: glua_parser::LuaSyntaxId,
) -> Option<TextRange> {
    let red_root = root.get_red_root();
    let node = syntax_id.to_node_from_root(&red_root)?;
    let table = glua_parser::LuaTableExpr::cast(node)?;
    Some(table.get_range())
}

fn installed_literal_global_path_owner(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
) -> Option<crate::DynamicFieldOwner> {
    let path = match expr {
        LuaExpr::NameExpr(name) => name.get_name_text()?,
        LuaExpr::IndexExpr(index) => index.get_owner_access_path()?,
        _ => return None,
    };
    if path.contains('[') {
        return None;
    }
    let root_expr = {
        let mut current = expr.clone();
        loop {
            match current {
                LuaExpr::ParenExpr(paren) => current = paren.get_expr()?,
                LuaExpr::IndexExpr(index) => current = index.get_prefix_expr()?,
                LuaExpr::NameExpr(name) => break name,
                _ => return None,
            }
        }
    };
    if let Some(decl_id) = db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|refs| refs.get_decl_id(&root_expr.get_range()))
    {
        let decl = db.get_decl_index().get_decl(&decl_id)?;
        if matches!(
            decl.extra,
            LuaDeclExtra::Local { .. }
                | LuaDeclExtra::Param { .. }
                | LuaDeclExtra::ImplicitSelf { .. }
        ) {
            return None;
        }
    }
    installed_path_owner(db, path.as_str())
}

fn collect_installed_owners_for_type(
    db: &DbIndex,
    typ: &LuaType,
    owners: &mut Vec<crate::DynamicFieldOwner>,
    conditional: &mut bool,
    visited: &mut HashSet<LuaType>,
) {
    if !visited.insert(typ.clone()) {
        return;
    }
    let push = |owners: &mut Vec<crate::DynamicFieldOwner>, owner: crate::DynamicFieldOwner| {
        if !owners.contains(&owner) {
            owners.push(owner);
        }
    };
    match typ {
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            push(owners, crate::DynamicFieldOwner::Type(type_id.clone()));
        }
        LuaType::TableConst(table_range) => {
            push(
                owners,
                crate::canonical_dynamic_field_owner(
                    db,
                    crate::DynamicFieldOwner::Table(table_range.clone()),
                ),
            );
        }
        LuaType::Instance(instance) if instance.get_kind() != crate::LuaInstanceKind::Shared => {
            push(
                owners,
                crate::canonical_dynamic_field_owner(
                    db,
                    crate::DynamicFieldOwner::Table(instance.get_range().clone()),
                ),
            );
            if instance.get_kind() == crate::LuaInstanceKind::Made {
                collect_installed_owners_for_type(
                    db,
                    instance.get_base(),
                    owners,
                    conditional,
                    visited,
                );
            }
        }
        LuaType::Instance(instance) => {
            collect_installed_owners_for_type(
                db,
                instance.get_base(),
                owners,
                conditional,
                visited,
            );
        }
        LuaType::TableOf(inner) => {
            collect_installed_owners_for_type(db, inner, owners, conditional, visited);
        }
        LuaType::Union(union_type) => {
            // Unlike a merged shape or a made instance and its base, these
            // owners are alternative runtime receivers, not simultaneous writes.
            *conditional |= union_type.types().nth(1).is_some();
            for member in union_type.types() {
                collect_installed_owners_for_type(db, member, owners, conditional, visited);
            }
        }
        LuaType::MultiLineUnion(union_type) => {
            *conditional |= union_type.get_unions().len() > 1;
            for (member, _) in union_type.get_unions() {
                collect_installed_owners_for_type(db, member, owners, conditional, visited);
            }
        }
        LuaType::MergedTable(merged) => {
            for member in merged.get_types() {
                collect_installed_owners_for_type(db, member, owners, conditional, visited);
            }
        }
        _ => {}
    }
}

fn anchored_arg_contribution(
    signature_id: LuaSignatureId,
    param_idx: usize,
    source: InFiled<LuaSyntaxId>,
    arg_type: LuaType,
    kind: LuaInferenceProvenanceKind,
) -> Option<Contribution> {
    let node = LuaInferenceNodeId::SignatureParam {
        signature_id,
        param_idx: u16::try_from(param_idx).ok()?,
    };
    let event = LuaInferenceEventId { node, kind, source };
    Some(
        (
            signature_id,
            param_idx,
            Some(LuaTypeFact::new(
                arg_type.clone(),
                LuaInferenceConfidence::Anchored,
                vec![LuaInferenceStep {
                    event,
                    support: vec![].into(),
                    inferred_type: Some(Arc::new(arg_type)),
                    found_type: None,
                }]
                .into(),
            )),
        )
            .into(),
    )
}

/// What a hook emission hands the installers registered under its name: the
/// payload after the name (and, for `hook.Call`, the gamemode table).
fn collect_hook_callback_param_types(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    contributions: &mut Vec<Contribution>,
) {
    let Some(target) = super::call_target::call_target_of(db, file_id, call_expr) else {
        return;
    };
    if target.hook_callbacks.is_empty() {
        return;
    }
    let payload_start = match call_expr.get_access_path() {
        Some(path) if path.starts_with("hook.") && path.ends_with(".Call") => 2,
        _ => 1,
    };
    for &signature_id in &target.hook_callbacks {
        if !is_call_site_realm_compatible(db, file_id, call_expr.get_position(), signature_id) {
            continue;
        }
        let Some(signature) = db.get_signature_index().get_declared(&signature_id) else {
            continue;
        };
        for (param_idx, arg) in call_args.iter().skip(payload_start).enumerate() {
            if param_idx >= signature.params.len()
                || signature.param_docs.contains_key(&param_idx)
                || !is_installer_param(db, signature_id, param_idx)
                || is_param_mutated(db, signature_id, param_idx)
            {
                continue;
            }
            let Some((arg_type, kind)) = infer_supported_call_site_arg_type(
                db,
                cache,
                scope,
                file_id,
                arg.clone(),
                true,
                is_filled_param(db, signature_id, param_idx),
            )
            .filter(|(typ, _)| argument_type_is_usable(signature, param_idx, typ)) else {
                continue;
            };
            contributions.extend(anchored_arg_contribution(
                signature_id,
                param_idx,
                InFiled::new(file_id, arg.get_syntax_id()),
                arg_type,
                kind,
            ));
        }
    }
}

/// An exact documented callback slot also applies when the function was
/// declared separately from its registration call.
fn collect_documented_named_callback_params(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    callee_id: LuaSignatureId,
    call: &LuaCallExpr,
    args: &[LuaExpr],
    contributions: &mut Vec<Contribution>,
) {
    let file = cache.get_file_id();
    let Some(callee) = db.get_signature_index().get_declared(&callee_id) else {
        return;
    };
    if callee.param_docs.is_empty() || !callee.overloads().is_empty() {
        return;
    }

    let mut exact_contract = None;
    for (arg_idx, arg) in args.iter().enumerate() {
        if !matches!(arg, LuaExpr::NameExpr(_) | LuaExpr::IndexExpr(_)) {
            continue;
        }
        let Some(contract) = call_arg_to_param_index(callee, call.is_colon_call(), arg_idx)
            .and_then(|idx| callee.param_docs.get(&idx))
            .and_then(|doc| exact_doc_callback_contract(db, &doc.type_ref))
        else {
            continue;
        };
        if !*exact_contract.get_or_insert_with(|| {
            // The declared representative of a call is not proof that it
            // has only one realm-visible implementation.
            effective_call_realms_compatible(db, file, call.get_position(), callee_id)
                && super::call_target::ambiguous_declared_member_signature_ids(
                    db,
                    file,
                    call.get_position(),
                    callee_id,
                )
                .is_none()
                && call.get_prefix_expr().is_some_and(|prefix| {
                    !call_is_unreachable(
                        db.get_flow_index().get_flow_tree(&file),
                        call,
                        prefix.get_syntax_id(),
                    )
                        && matches!(infer_expr(db, cache, prefix), Ok(LuaType::Signature(id)) if id == callee_id)
                })
        }) {
            return;
        }
        let Ok(LuaType::Signature(id)) = infer_expr(db, cache, arg.clone()) else {
            continue;
        };
        // Exact lexical local functions already get this contract from
        // their reference list in infer_param_type_from_callback_slots.
        if db.get_signature_index().local_func_decl_for(&id).is_some()
            || !effective_call_realms_compatible(db, file, call.get_position(), id)
        {
            continue;
        }
        let Some(handler) = db.get_signature_index().get_declared(&id) else {
            continue;
        };
        let receiver_slots = usize::from(handler.is_colon_define);
        for (idx, param_name) in handler.params.iter().enumerate() {
            if param_name == "..." {
                break;
            }
            // Only a fixed contract proves absent arguments. A variadic tail
            // does not say what the registration will supply at those slots.
            let typ = match contract.get_params().get(idx + receiver_slots) {
                Some((name, _)) if name == "..." => break,
                Some((_, typ)) => typ.as_ref(),
                None if contract.is_variadic() => break,
                None => Some(&LuaType::Nil),
            };
            let Some(typ) = typ.filter(|typ| {
                !typ.contain_tpl()
                    && argument_type_is_usable(handler, idx, typ)
                    && !matches!(typ, LuaType::Variadic(_))
            }) else {
                continue;
            };
            if handler.param_docs.contains_key(&idx)
                || is_param_mutated(db, id, idx)
                || is_installer_param(db, id, idx)
                || is_filled_param(db, id, idx)
            {
                continue;
            }
            let typ = callback_array_input(db, typ.clone());
            if let Some(mut evidence) = anchored_arg_contribution(
                id,
                idx,
                InFiled::new(file, arg.get_syntax_id()),
                typ,
                LuaInferenceProvenanceKind::ConcreteValue,
            ) {
                evidence.role = CallSiteParamRole::Callback;
                contributions.push(evidence);
            }
        }
    }
}

/// A supplied function has the one callable arm of an optional contract.
/// Competing non-nil arms still do not prove which contract it implements.
fn exact_doc_callback_contract<'a>(
    db: &'a DbIndex,
    typ: &'a LuaType,
) -> Option<&'a crate::LuaFunctionType> {
    let mut typ = crate::get_real_type(db, typ)?;
    if let LuaType::Union(union) = typ {
        let mut non_nil = union.types().filter(|arm| !arm.is_nil());
        typ = crate::get_real_type(db, non_nil.next()?)?;
        if non_nil.next().is_some() {
            return None;
        }
    }
    match typ {
        LuaType::DocFunction(contract) => Some(contract),
        _ => None,
    }
}

fn callback_array_input(db: &DbIndex, typ: LuaType) -> LuaType {
    let array_arm = |typ: &LuaType| {
        let resolved;
        let typ = if matches!(typ, LuaType::Ref(_)) {
            resolved = crate::resolve_alias_type(db, typ).typ;
            &resolved
        } else {
            typ
        };
        let LuaType::Array(array) = typ else {
            return None;
        };
        matches!(array.get_len(), LuaArrayLen::None).then(|| {
            LuaType::Array(
                LuaArrayType::new(array.get_base().clone(), LuaArrayLen::CallbackMin(0)).into(),
            )
        })
    };

    let resolved;
    let shape = if matches!(typ, LuaType::Ref(_)) {
        resolved = crate::resolve_alias_type(db, &typ).typ;
        &resolved
    } else {
        &typ
    };
    let LuaType::Union(union) = shape else {
        return array_arm(shape).unwrap_or(typ);
    };
    // Retain the original union unless at least one array arm changes.
    let mut members = union.types().enumerate();
    let Some((first_idx, first)) =
        members.find_map(|(idx, arm)| array_arm(arm).map(|array| (idx, array)))
    else {
        return typ;
    };
    LuaType::from_vec(
        union
            .types()
            .take(first_idx)
            .cloned()
            .chain(std::iter::once(first))
            .chain(members.map(|(_, arm)| array_arm(arm).unwrap_or_else(|| arm.clone())))
            .collect(),
    )
}

fn collect_direct_callback_param_types(
    db: &DbIndex,
    file_id: FileId,
    callee_signature_id: LuaSignatureId,
    call_expr: &LuaCallExpr,
    call_args: &[LuaExpr],
    contributions: &mut Vec<Contribution>,
) {
    if !call_args
        .iter()
        .any(|arg| matches!(arg, LuaExpr::ClosureExpr(_)))
    {
        return;
    }
    let Some(callee_signature) = db.get_signature_index().get_declared(&callee_signature_id) else {
        return;
    };
    if !callee_signature.calls_param {
        return;
    }
    let has_unannotated_callback_param = call_args.iter().enumerate().any(|(arg_idx, arg)| {
        let LuaExpr::ClosureExpr(target_closure) = arg else {
            return false;
        };
        if call_arg_to_param_index(callee_signature, call_expr.is_colon_call(), arg_idx).is_none() {
            return false;
        }
        let target_signature_id = LuaSignatureId::from_closure(file_id, target_closure);
        db.get_signature_index()
            .get_declared(&target_signature_id)
            .is_some_and(|sig| {
                !sig.params.is_empty()
                    && (0..sig.params.len()).any(|idx| !sig.param_docs.contains_key(&idx))
            })
    });
    if !has_unannotated_callback_param {
        return;
    }
    if call_expr.get_prefix_expr().is_some_and(|prefix| {
        call_is_unreachable(
            db.get_flow_index().get_flow_tree(&file_id),
            call_expr,
            prefix.get_syntax_id(),
        )
    }) {
        return;
    }
    let callback_args = db.callback_params(callee_signature_id);
    for (arg_idx, arg) in call_args.iter().enumerate() {
        let LuaExpr::ClosureExpr(target_closure) = arg else {
            continue;
        };
        let Some(callee_param_idx) =
            call_arg_to_param_index(callee_signature, call_expr.is_colon_call(), arg_idx)
        else {
            continue;
        };
        let target_signature_id = LuaSignatureId::from_closure(file_id, target_closure);
        let Some(target_signature) = db.get_signature_index().get_declared(&target_signature_id)
        else {
            continue;
        };
        let Some(param) = callback_args
            .iter()
            .find(|param| param.idx == callee_param_idx)
        else {
            continue;
        };
        let selected = if param.by_realm.is_empty() {
            &param.all
        } else {
            let Some(caller) = callback_realm(db, file_id, call_expr.get_position()) else {
                continue;
            };
            param
                .by_realm
                .iter()
                .find(|(realm, _)| *realm == caller)
                .map_or(&param.all, |(_, args)| args)
        };
        for callback_arg in selected {
            let target_param_idx = callback_arg.arg_idx;
            if target_param_idx >= target_signature.params.len()
                || target_signature.param_docs.contains_key(&target_param_idx)
                || is_param_mutated(db, target_signature_id, target_param_idx)
            {
                continue;
            }
            let Ok(param_idx) = u16::try_from(target_param_idx) else {
                continue;
            };
            let node = LuaInferenceNodeId::SignatureParam {
                signature_id: target_signature_id,
                param_idx,
            };
            let event = LuaInferenceEventId {
                node,
                kind: LuaInferenceProvenanceKind::ConcreteValue,
                source: callback_arg.source.clone(),
            };
            let mut evidence: Contribution = (
                target_signature_id,
                target_param_idx,
                Some(LuaTypeFact::new(
                    callback_arg.typ.clone(),
                    LuaInferenceConfidence::Certain,
                    Arc::from([LuaInferenceStep {
                        event,
                        support: Arc::from([]),
                        inferred_type: None,
                        found_type: None,
                    }]),
                )),
            )
                .into();
            if callback_arg.scalar_evidence {
                evidence.role = CallSiteParamRole::Callback;
            }
            contributions.push(evidence);
        }
    }
}

/// Callback inputs indexed once per helper, with realm-specific folds only
/// when realm guards restrict the contributing calls.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct CallbackParam {
    idx: usize,
    all: Vec<CallbackArg>,
    by_realm: Vec<(GmodStateMask, Vec<CallbackArg>)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct CallbackArg {
    arg_idx: usize,
    source: InFiled<LuaSyntaxId>,
    typ: LuaType,
    scalar_evidence: bool,
}

struct CallbackInvocation {
    realm: GmodStateMask,
    source: InFiled<LuaSyntaxId>,
    args: Vec<Option<CallbackArg>>,
    spreads: bool,
}

/// The callback arguments of a function, owned by the function rather
/// than each caller passing it a closure.
#[derive(Debug)]
pub(crate) struct CallbackParamsQuery;

impl QueryFamily for CallbackParamsQuery {
    type Key = LuaSignatureId;
    type Value = Vec<CallbackParam>;
    const KIND: DerivationKind = DerivationKind::CallbackParams;

    fn output(key: LuaSignatureId) -> FactKey {
        FactKey::CallbackParams(key)
    }

    fn compute(db: &DbIndex, key: LuaSignatureId) -> Self::Value {
        callback_args(db, key)
    }

    fn floor() -> Self::Value {
        Vec::new()
    }
}

pub(super) fn callback_realm(
    db: &DbIndex,
    file: FileId,
    offset: TextSize,
) -> Option<GmodStateMask> {
    if !db.get_emmyrc().gmod.enabled {
        return Some(GmodStateMask::EMPTY);
    }
    let realm = db.get_gmod_infer_index();
    let lexical = realm.get_state_mask_at_offset(&file, offset);
    // Empty alone is unknown. An empty intersection inside a realm branch
    // (such as CLIENT in a server-only file) proves the site cannot run.
    if lexical.is_empty() && realm.get_realm_at_offset(&file, offset) != crate::GmodRealm::Unknown {
        return None;
    }
    let annotated = realm
        .get_member_annotation_realm_at_offset(&file, offset)
        .map(crate::GmodRealm::state_mask)
        .filter(|mask| !mask.is_empty());
    match annotated {
        None => Some(lexical),
        Some(annotated) if lexical.is_empty() => Some(annotated),
        Some(annotated) => {
            let available = lexical.intersection(annotated);
            (!available.is_empty()).then_some(available)
        }
    }
}

fn effective_call_realms_compatible(
    db: &DbIndex,
    caller_file: FileId,
    caller_position: TextSize,
    callee: LuaSignatureId,
) -> bool {
    let Some(caller) = callback_realm(db, caller_file, caller_position) else {
        return false;
    };
    callback_realm(db, callee.get_file_id(), callee.get_position())
        .is_some_and(|callee| caller.is_compatible_with(callee))
}

fn call_is_unreachable(
    flow: Option<&crate::FlowTree>,
    call: &LuaCallExpr,
    callee: LuaSyntaxId,
) -> bool {
    // Statement calls bind their callee, not necessarily the call node itself.
    flow.and_then(|flow| flow.get_flow_node(flow.get_flow_id(callee)?))
        .is_some_and(|node| node.kind.is_unreachable())
        || in_dead_code(call.syntax())
}

/// The table snapshots and concrete scalar arguments a helper passes to
/// the callback parameters it invokes without reassigning them.
fn callback_args(db: &DbIndex, callee_signature_id: LuaSignatureId) -> Vec<CallbackParam> {
    let mut args = Vec::new();
    let Some(callee_signature) = db.get_signature_index().get_declared(&callee_signature_id) else {
        return args;
    };
    let Some(callee_closure) = exact_signature_closure(db, callee_signature_id) else {
        return args;
    };
    let Some(callee_params) = callee_closure.get_params_list() else {
        return args;
    };
    let file = callee_signature_id.get_file_id();
    let Some(source_root) = callee_closure.syntax().ancestors().last() else {
        return args;
    };
    let Some(source_refs) = db.get_reference_index().get_local_reference(&file) else {
        return args;
    };
    let flow = db.get_flow_index().get_flow_tree(&file);
    let mut cache = LuaInferCache::new(file, super::call_target::pass_view());
    for (idx, callee_param) in callee_params.get_params().enumerate() {
        if callee_signature.param_docs.contains_key(&idx)
            || is_param_mutated(db, callee_signature_id, idx)
        {
            continue;
        }
        let decl = LuaDeclId::new(file, callee_param.get_position());
        let Some(references) = source_refs.get_decl_references(&decl) else {
            continue;
        };
        if references.is_written_after_declaration(decl.position) {
            continue;
        }
        let mut calls = Vec::new();
        for cell in references.cells.iter().filter(|cell| !cell.is_write) {
            let Some(name) = source_root
                .covering_element(cell.range)
                .ancestors()
                .find_map(LuaNameExpr::cast)
                .filter(|name| name.get_range() == cell.range)
            else {
                continue;
            };
            let Some(call) = name.syntax().ancestors().find_map(LuaCallExpr::cast) else {
                continue;
            };
            let (Some(prefix), Some(args)) = (call.get_prefix_expr(), call.get_args_list()) else {
                continue;
            };
            let protected = if prefix.syntax() == name.syntax() {
                None
            } else if let LuaExpr::NameExpr(prefix_name) = &prefix
                && prefix_name
                    .get_name_text()
                    .is_some_and(|text| text == "pcall")
                && args
                    .get_args()
                    .next()
                    .is_some_and(|arg| arg.syntax() == name.syntax())
            {
                Some(prefix_name)
            } else {
                continue;
            };
            if call_is_unreachable(flow, &call, prefix.get_syntax_id()) {
                continue;
            }
            let Some(realm) = callback_realm(db, file, call.get_position()) else {
                continue;
            };
            if let Some(protected) = protected
                && registry::exact_pcall(db, &mut cache, protected).is_none()
            {
                continue;
            }
            let skip = usize::from(protected.is_some());
            let spreads =
                args.get_args().skip(skip).last().is_some_and(|arg| {
                    crate::compilation::analyzer::expr_expands_to_fill_slots(&arg)
                });
            let args = args
                .get_args()
                .skip(skip)
                .enumerate()
                .map(|(arg_idx, arg)| {
                    let source = InFiled::new(file, arg.get_syntax_id());
                    let literal = matches!(unparenthesized_expr(&arg), LuaExpr::LiteralExpr(_));
                    let typ = infer_expr(db, &mut cache, arg).ok()?;
                    let (typ, scalar_evidence) =
                        if let Some(table) = snapshot_callback_table_type(db, &typ) {
                            (table, false)
                        } else if literal
                            && !typ.is_unknown()
                            && !typ.is_any()
                            && !typ.is_never()
                            && !matches!(typ, LuaType::Variadic(_))
                        {
                            let scalar = if matches!(typ, LuaType::BooleanConst(_)) {
                                typ
                            } else {
                                crate::widen_literal_type_for_assignment(&typ)
                            };
                            (scalar, true)
                        } else {
                            return None;
                        };
                    Some(CallbackArg {
                        arg_idx,
                        source,
                        typ,
                        scalar_evidence,
                    })
                })
                .collect();
            calls.push(CallbackInvocation {
                realm,
                source: InFiled::new(file, call.get_syntax_id()),
                args,
                spreads,
            });
        }
        if !calls.is_empty() {
            let all = fold_callback_calls(calls.iter());
            let by_realm = [
                GmodStateMask::CLIENT,
                GmodStateMask::SERVER,
                GmodStateMask::MENU,
                GmodStateMask::SHARED,
            ]
            .into_iter()
            .filter_map(|realm| {
                let reaches = |call: &&CallbackInvocation| {
                    call.realm.is_empty() || call.realm.intersects(realm)
                };
                calls
                    .iter()
                    .any(|call| !reaches(&call))
                    .then(|| (realm, fold_callback_calls(calls.iter().filter(reaches))))
            })
            .collect();
            args.push(CallbackParam { idx, all, by_realm });
        }
    }
    args
}

fn fold_callback_calls<'a>(
    calls: impl Iterator<Item = &'a CallbackInvocation> + Clone,
) -> Vec<CallbackArg> {
    let mut args = Vec::new();
    let mut scalars = Vec::new();
    let mut incomplete = HashSet::default();
    let mut unknown_tail = usize::MAX;
    for call in calls.clone() {
        if call.spreads {
            unknown_tail = unknown_tail.min(call.args.len() - 1);
        }
        for (idx, arg) in call.args.iter().enumerate() {
            match arg {
                Some(arg) if arg.scalar_evidence => scalars.push(arg),
                Some(arg) => args.push(arg.clone()),
                None => {
                    incomplete.insert(idx);
                }
            }
        }
    }
    // A missing argument is nil only with known arity. An unresolved
    // producer or a spreading final expression can't prove a scalar slot.
    let mut scalar_slots = Vec::new();
    for arg in scalars {
        if arg.arg_idx < unknown_tail && !incomplete.contains(&arg.arg_idx) {
            scalar_slots.push(arg.arg_idx);
            args.push(arg.clone());
        }
    }
    scalar_slots.sort_unstable();
    scalar_slots.dedup();
    for call in calls.filter(|call| !call.spreads) {
        for &arg_idx in scalar_slots.iter().filter(|&&idx| idx >= call.args.len()) {
            args.push(CallbackArg {
                arg_idx,
                source: call.source.clone(),
                typ: LuaType::Nil,
                scalar_evidence: true,
            });
        }
    }
    args
}

fn snapshot_callback_table_type(db: &DbIndex, typ: &LuaType) -> Option<LuaType> {
    if !matches!(typ, LuaType::TableConst(_)) {
        return None;
    }
    let mut holders = Vec::new();
    let fields = get_member_map(db, typ)?
        .into_iter()
        .filter_map(|(key, members)| {
            let member_type = LuaType::from_inferred_vec(
                members
                    .into_iter()
                    .map(|member| copy_member(db, typ, &member, &mut holders).into_owned())
                    .collect::<Vec<_>>(),
            );
            (!member_type.is_never()).then_some((key, member_type))
        })
        .collect();
    Some(LuaType::from(LuaObjectType::new_with_fields(fields, Vec::new())).with_holders(holders))
}

fn call_arg_to_param_index(
    signature: &crate::LuaSignature,
    is_colon_call: bool,
    arg_idx: usize,
) -> Option<usize> {
    if signature.is_colon_define && !is_colon_call {
        arg_idx.checked_sub(1)
    } else if signature.is_colon_define {
        Some(arg_idx)
    } else {
        Some(arg_idx + usize::from(is_colon_call))
    }
}

fn collect_exact_colon_receiver_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    prefix_expr: &LuaExpr,
    contributions: &mut Vec<Contribution>,
) -> Option<()> {
    if !call_expr.is_colon_call() {
        return None;
    }
    let LuaExpr::IndexExpr(index_expr) = prefix_expr else {
        return None;
    };
    let member_key = exact_receiver_member_key(&index_expr)?;
    let receiver_expr = index_expr.get_prefix_expr()?;
    let signature_id = super::call_target::call_target_of(db, file_id, call_expr)?.declared?;
    if !is_call_site_realm_compatible(db, file_id, call_expr.get_position(), signature_id) {
        return None;
    }

    let signature = db.get_signature_index().get_declared(&signature_id)?;
    if signature.is_colon_define
        || signature.params.first().is_none_or(|param| param != "self")
        || signature.param_docs.contains_key(&0)
        || is_param_mutated(db, signature_id, 0)
        || !exact_explicit_self_param_is_eligible(db, signature_id)
    {
        return None;
    }
    if !exact_receiver_key_has_candidate(db, &member_key) {
        return None;
    }

    let receiver_type = infer_expr(db, cache, receiver_expr.clone()).ok()?;
    if !exact_receiver_type_is_usable(&receiver_type) {
        return None;
    }

    let node = LuaInferenceNodeId::SignatureParam {
        signature_id,
        param_idx: 0,
    };
    let event = LuaInferenceEventId {
        node,
        kind: LuaInferenceProvenanceKind::ContextualUnknown,
        source: InFiled::new(file_id, receiver_expr.get_syntax_id()),
    };
    contributions.push(
        (
            signature_id,
            0,
            Some(LuaTypeFact::new(
                receiver_type.clone(),
                LuaInferenceConfidence::Anchored,
                vec![LuaInferenceStep {
                    event,
                    support: vec![].into(),
                    inferred_type: Some(Arc::new(receiver_type)),
                    found_type: None,
                }]
                .into(),
            )),
        )
            .into(),
    );
    Some(())
}

fn exact_receiver_key_has_candidate(db: &DbIndex, member_key: &LuaMemberKey) -> bool {
    let mut members = db
        .get_member_index()
        .get_current_members_for_key(member_key)
        .into_iter();
    let Some(first_member) = members.next() else {
        return true;
    };
    member_value_may_have_exact_receiver_signature(
        db,
        first_member.get_id(),
        &mut HashSet::default(),
    ) || members.any(|member| {
        member_value_may_have_exact_receiver_signature(db, member.get_id(), &mut HashSet::default())
    })
}

fn exact_receiver_member_key(index_expr: &glua_parser::LuaIndexExpr) -> Option<LuaMemberKey> {
    match index_expr.get_index_key()? {
        LuaIndexKey::Name(name) => Some(LuaMemberKey::name(name.get_name_text())),
        LuaIndexKey::String(string) => Some(LuaMemberKey::name(string.get_value())),
        _ => None,
    }
}

fn member_value_may_have_exact_receiver_signature(
    db: &DbIndex,
    member_id: LuaMemberId,
    visiting: &mut HashSet<LuaDeclId>,
) -> bool {
    let Some(value_expr) = get_member_value_expr(db, member_id) else {
        return true;
    };
    expr_may_have_exact_receiver_signature(db, member_id.file_id, value_expr, visiting)
}

fn expr_may_have_exact_receiver_signature(
    db: &DbIndex,
    file_id: FileId,
    expr: LuaExpr,
    visiting: &mut HashSet<LuaDeclId>,
) -> bool {
    match expr {
        LuaExpr::ClosureExpr(closure) => {
            let signature_id = LuaSignatureId::from_closure(file_id, &closure);
            db.get_signature_index()
                .get(&signature_id)
                .is_some_and(exact_receiver_signature_is_candidate)
        }
        LuaExpr::ParenExpr(paren) => paren
            .get_expr()
            .is_none_or(|expr| expr_may_have_exact_receiver_signature(db, file_id, expr, visiting)),
        LuaExpr::NameExpr(name_expr) => {
            let Some(decl_id) = db
                .get_reference_index()
                .get_local_reference(&file_id)
                .and_then(|references| references.get_decl_id(&name_expr.get_range()))
            else {
                return true;
            };
            if !visiting.insert(decl_id)
                || db
                    .get_reference_index()
                    .get_decl_references(&file_id, &decl_id)
                    .is_some_and(|references| references.mutable)
            {
                return true;
            }
            let result = db
                .get_decl_index()
                .get_decl(&decl_id)
                .filter(|decl| matches!(decl.extra, LuaDeclExtra::Local { .. }))
                .and_then(|decl| decl.get_value_syntax_id())
                .and_then(|syntax_id| {
                    db.get_vfs()
                        .syntax_tree_around(&file_id, syntax_id.get_range())
                        .and_then(|tree| syntax_id.to_node_from_root(&tree.get_red_root()))
                })
                .and_then(LuaExpr::cast)
                .is_none_or(|value_expr| {
                    expr_may_have_exact_receiver_signature(db, file_id, value_expr, visiting)
                });
            visiting.remove(&decl_id);
            result
        }
        LuaExpr::LiteralExpr(_) | LuaExpr::TableExpr(_) => false,
        _ => true,
    }
}

fn exact_receiver_signature_is_candidate(signature: &crate::LuaSignature) -> bool {
    !signature.is_colon_define
        && signature
            .params
            .first()
            .is_some_and(|param| param == "self")
        && !signature.param_docs.contains_key(&0)
        && matches!(
            signature.resolve_return,
            crate::SignatureReturnStatus::UnResolve | crate::SignatureReturnStatus::InferResolve
        )
}

fn exact_explicit_self_param_is_eligible(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    let Some(signature) = db.get_signature_index().get(&signature_id) else {
        return false;
    };
    matches!(
        signature.resolve_return,
        crate::SignatureReturnStatus::UnResolve | crate::SignatureReturnStatus::InferResolve
    ) && function_summaries(db, signature_id.get_file_id()).is_some_and(|summaries| {
        summaries
            .returns_explicit_self
            .contains(&signature_id.get_position())
    })
}

/// Whether `closure`'s explicit `self` parameter is never assigned and is
/// named by one of its own return statements.
fn returns_unmutated_explicit_self(
    db: &DbIndex,
    file_id: FileId,
    closure: &LuaClosureExpr,
) -> bool {
    let Some(self_token) = closure
        .get_params_list()
        .and_then(|params| params.get_params().next())
        .and_then(|param| param.get_name_token())
        .filter(|token| token.get_name_text() == "self")
    else {
        return false;
    };
    if get_mutated_params(db, file_id, closure, false).contains(&0) {
        return false;
    }
    let self_decl_id = LuaDeclId::new(file_id, self_token.get_range().start());
    let Some(block) = closure.get_block() else {
        return false;
    };

    block.descendants::<LuaReturnStat>().any(|return_stat| {
        if return_stat.ancestors::<LuaClosureExpr>().next().as_ref() != Some(closure) {
            return false;
        }
        return_stat.descendants::<LuaNameExpr>().any(|name_expr| {
            db.get_reference_index()
                .get_var_reference_decl(&file_id, name_expr.get_range())
                == Some(self_decl_id)
        })
    })
}

fn exact_signature_closure(db: &DbIndex, signature_id: LuaSignatureId) -> Option<LuaClosureExpr> {
    let root = db
        .get_vfs()
        .syntax_tree_around(
            &signature_id.get_file_id(),
            rowan::TextRange::empty(signature_id.get_position()),
        )?
        .get_red_root();
    root.token_at_offset(signature_id.get_position())
        .right_biased()
        .and_then(|token| token.parent_ancestors().find_map(LuaClosureExpr::cast))
        .filter(|closure| {
            LuaSignatureId::from_closure(signature_id.get_file_id(), closure) == signature_id
        })
}

/// Whether a method's receiver is authoritative, owned by the method: every
/// caller passing it a receiver reads the same answer.
#[derive(Debug)]
pub(crate) struct ReceiverAuthorityQuery;

impl QueryFamily for ReceiverAuthorityQuery {
    type Key = LuaSignatureId;
    type Value = bool;
    const KIND: DerivationKind = DerivationKind::ReceiverAuthority;

    fn output(key: LuaSignatureId) -> FactKey {
        FactKey::ReceiverAuthority(key)
    }

    fn compute(db: &DbIndex, key: LuaSignatureId) -> Self::Value {
        signature_has_authoritative_receiver(db, key)
    }

    fn floor() -> Self::Value {
        false
    }
}

/// Whether the method `signature_id` declares has an authoritative receiver.
fn signature_has_authoritative_receiver(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    let Some(func_stat) = exact_signature_closure(db, signature_id)
        .and_then(|closure| closure.get_parent::<LuaFuncStat>())
    else {
        return false;
    };
    let mut cache = LuaInferCache::new(signature_id.get_file_id(), super::call_target::pass_view());
    infer_authoritative_method_self_type(db, &mut cache, &func_stat).is_some()
}

/// Whether `var` rebinds or writes into the parameter; a named field on an unhinted one installs instead.
fn var_writes_param(db: &DbIndex, file_id: FileId, var: &LuaVarExpr, param_name: &str) -> bool {
    match var {
        LuaVarExpr::NameExpr(name_expr) => name_expr
            .get_name_text()
            .is_some_and(|name| name.as_str() == param_name),
        LuaVarExpr::IndexExpr(index_expr) => {
            index_expr
                .get_prefix_expr()
                .is_some_and(|expr| expr_reads_param(&expr, param_name))
                && (has_gmod_param_name_hint(db, file_id, param_name) || !writes_named_field(var))
        }
    }
}

/// Whether `var` is a field written under its name, as in `value.Name`.
fn writes_named_field(var: &LuaVarExpr) -> bool {
    matches!(var, LuaVarExpr::IndexExpr(index_expr)
        if matches!(index_expr.get_index_key(), Some(LuaIndexKey::Name(_))))
}

fn expr_reads_param(expr: &LuaExpr, param_name: &str) -> bool {
    match expr {
        LuaExpr::NameExpr(name_expr) => name_expr
            .get_name_text()
            .is_some_and(|name| name.as_str() == param_name),
        LuaExpr::IndexExpr(index_expr) => index_expr
            .get_prefix_expr()
            .is_some_and(|prefix| expr_reads_param(&prefix, param_name)),
        _ => false,
    }
}

/// Whether the config of `file_id`, the file declaring the parameter, names a
/// type for `param_name`.
fn has_gmod_param_name_hint(db: &DbIndex, file_id: FileId, param_name: &str) -> bool {
    let emmyrc = db.get_file_emmyrc(file_id);
    if !emmyrc.gmod.enabled {
        return false;
    }

    let hints = &emmyrc.gmod.file_param_defaults;
    if hints.is_empty() {
        return false;
    }

    let lowercase_name = param_name.to_ascii_lowercase();
    hints
        .get(param_name)
        .or_else(|| hints.get(&lowercase_name))
        .is_some_and(|hint| !hint.trim().is_empty())
}

fn unparenthesized_expr(expr: &LuaExpr) -> LuaExpr {
    let mut current = expr.clone();
    while let LuaExpr::ParenExpr(paren) = &current {
        let Some(inner) = paren.get_expr() else {
            break;
        };
        current = inner;
    }
    current
}

struct CallPrefixSignatures {
    signature_ids: Vec<LuaSignatureId>,
    lookup_kind: SignatureLookupKind,
    installer_signature_ids: Option<Vec<LuaSignatureId>>,
}

fn sort_dedup_signature_ids(signature_ids: &mut Vec<LuaSignatureId>) {
    signature_ids.sort_unstable_by_key(|signature_id| {
        (signature_id.get_file_id().id, signature_id.get_position())
    });
    signature_ids.dedup();
}

fn installer_member_signature_ids(
    db: &DbIndex,
    file_id: FileId,
    call_position: TextSize,
    target_declared: Option<LuaSignatureId>,
    hinted: Option<LuaSignatureId>,
) -> Option<Vec<LuaSignatureId>> {
    let signature_id = target_declared.or(hinted)?;
    let mut signature_ids = super::call_target::ambiguous_declared_member_signature_ids(
        db,
        file_id,
        call_position,
        signature_id,
    )
    .unwrap_or_else(|| vec![signature_id]);
    sort_dedup_signature_ids(&mut signature_ids);
    Some(signature_ids)
}

fn installer_signature_ids_for_parenthesized_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    prefix_expr: &LuaExpr,
    target: Option<&LuaCallTarget>,
) -> Option<Vec<LuaSignatureId>> {
    let call_position = call_expr.get_position();
    let callee_expr = unparenthesized_expr(prefix_expr);
    let target_declared = target.and_then(|target| target.declared);
    match &callee_expr {
        LuaExpr::NameExpr(name_expr) => {
            if let Some(signature_id) =
                signature_id_from_name_expr(db, file_id, name_expr, call_position)
            {
                return Some(vec![signature_id]);
            }
            let is_local_callee = db
                .get_reference_index()
                .get_local_reference(&file_id)
                .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))
                .is_some();
            if !is_local_callee && let Some(signature_id) = target_declared {
                return Some(vec![signature_id]);
            }
            if is_local_callee
                && is_unwritten_alias(db, file_id, name_expr, call_position)
                && let Some(signature_id) = target.and_then(|target| target.signature_id())
            {
                return Some(vec![signature_id]);
            }
            let prefix_type = infer_expr(db, cache, LuaExpr::NameExpr(name_expr.clone()))
                .ok()
                .map(|typ| LuaCallTarget::new(None, Some(&typ)).inferred)
                .unwrap_or_default();
            if !prefix_type.is_empty() {
                let mut signature_ids = prefix_type;
                sort_dedup_signature_ids(&mut signature_ids);
                return Some(signature_ids);
            }
            let mut signature_ids = target
                .map(|target| target.inferred.clone())
                .unwrap_or_default();
            sort_dedup_signature_ids(&mut signature_ids);
            Some(signature_ids)
        }
        LuaExpr::IndexExpr(index_expr) => {
            let hinted = index_expr
                .get_access_path()
                .and_then(|path| source_signature_at(db, file_id, path.as_str(), call_position));
            if let Some(signature_ids) =
                installer_member_signature_ids(db, file_id, call_position, target_declared, hinted)
            {
                return Some(signature_ids);
            }
            let mut signature_ids = target
                .map(|target| target.inferred.clone())
                .unwrap_or_default();
            sort_dedup_signature_ids(&mut signature_ids);
            Some(signature_ids)
        }
        _ => {
            let _ = (cache, scope);
            None
        }
    }
}

fn signature_ids_from_call_prefix(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    prefix_expr: &LuaExpr,
    target: Option<LuaCallTarget>,
) -> CallPrefixSignatures {
    let call_position = call_expr.get_position();
    let target_declared = target.as_ref().and_then(|target| target.declared);
    match prefix_expr {
        LuaExpr::NameExpr(name_expr) => {
            if let Some(signature_id) =
                signature_id_from_name_expr(db, file_id, name_expr, call_position)
            {
                return CallPrefixSignatures {
                    signature_ids: vec![signature_id],
                    lookup_kind: SignatureLookupKind::Direct,
                    installer_signature_ids: None,
                };
            }
            let is_local_callee = db
                .get_reference_index()
                .get_local_reference(&file_id)
                .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))
                .is_some();
            if !is_local_callee && let Some(signature_id) = target_declared {
                return CallPrefixSignatures {
                    signature_ids: vec![signature_id],
                    lookup_kind: SignatureLookupKind::Direct,
                    installer_signature_ids: None,
                };
            }
            let include =
                include_returned_members(db, cache, scope, file_id, name_expr, call_position);
            if include.reachable.is_empty()
                && is_local_callee
                && is_unwritten_alias(db, file_id, name_expr, call_position)
                && let Some(signature_id) = target
                    .as_ref()
                    .and_then(|target| target.signature_id())
                    .filter(|id| !include.unreachable.contains(id))
            {
                return CallPrefixSignatures {
                    signature_ids: vec![signature_id],
                    lookup_kind: SignatureLookupKind::Direct,
                    installer_signature_ids: None,
                };
            }

            let mut signature_ids = target
                .as_ref()
                .map(|target| target.inferred.clone())
                .unwrap_or_default();
            signature_ids.retain(|id| !include.unreachable.contains(id));
            let mut lookup_kind = SignatureLookupKind::InferredCallable;
            let mut installer_signature_ids = None;
            if !include.reachable.is_empty() {
                if let Some(concrete) = include.concrete {
                    let installer = if concrete.is_empty() {
                        std::mem::take(&mut signature_ids)
                    } else {
                        concrete
                    };
                    installer_signature_ids = Some(installer);
                } else if include.optional_receiver.is_some() {
                    // The separately proved replacement is receiver evidence,
                    // not an included installer target.
                    installer_signature_ids = Some(include.reachable.clone());
                }
                signature_ids = include.reachable;
                signature_ids.extend(include.optional_receiver);
                lookup_kind = SignatureLookupKind::IncludeReturnedMember;
            }
            sort_dedup_signature_ids(&mut signature_ids);
            if let Some(installer) = installer_signature_ids.as_mut() {
                sort_dedup_signature_ids(installer);
            }
            CallPrefixSignatures {
                signature_ids,
                lookup_kind,
                installer_signature_ids,
            }
        }
        LuaExpr::IndexExpr(index_expr) => {
            let hinted = index_expr
                .get_access_path()
                .and_then(|path| source_signature_at(db, file_id, path.as_str(), call_position));
            let installer =
                installer_member_signature_ids(db, file_id, call_position, target_declared, hinted);
            let ordinary = if let Some(signature_id) = hinted {
                vec![signature_id]
            } else if let Some(signature_id) = target_declared {
                vec![signature_id]
            } else {
                let mut signature_ids = target
                    .as_ref()
                    .map(|target| target.inferred.clone())
                    .unwrap_or_default();
                sort_dedup_signature_ids(&mut signature_ids);
                return CallPrefixSignatures {
                    signature_ids,
                    lookup_kind: SignatureLookupKind::InferredCallable,
                    installer_signature_ids: None,
                };
            };
            let installer_signature_ids = installer
                .filter(|installer| installer.len() != 1 || installer.first() != ordinary.first());
            CallPrefixSignatures {
                signature_ids: ordinary,
                lookup_kind: SignatureLookupKind::Direct,
                installer_signature_ids,
            }
        }
        LuaExpr::ParenExpr(_) => {
            let ordinary_signature_ids = if let Some(signature_id) = target_declared {
                vec![signature_id]
            } else {
                target
                    .as_ref()
                    .map(|target| target.inferred.clone())
                    .unwrap_or_default()
            };
            let mut ordinary_signature_ids = ordinary_signature_ids;
            let mut lookup_kind = SignatureLookupKind::Direct;
            if target_declared.is_none() {
                sort_dedup_signature_ids(&mut ordinary_signature_ids);
                lookup_kind = SignatureLookupKind::InferredCallable;
            }
            let installer_signature_ids = installer_signature_ids_for_parenthesized_call(
                db,
                cache,
                scope,
                file_id,
                call_expr,
                prefix_expr,
                target.as_ref(),
            );
            CallPrefixSignatures {
                signature_ids: ordinary_signature_ids,
                lookup_kind,
                installer_signature_ids,
            }
        }
        _ => {
            if let Some(signature_id) = target_declared {
                return CallPrefixSignatures {
                    signature_ids: vec![signature_id],
                    lookup_kind: SignatureLookupKind::Direct,
                    installer_signature_ids: None,
                };
            }
            let mut signature_ids = target
                .as_ref()
                .map(|target| target.inferred.clone())
                .unwrap_or_default();
            sort_dedup_signature_ids(&mut signature_ids);
            CallPrefixSignatures {
                signature_ids,
                lookup_kind: SignatureLookupKind::InferredCallable,
                installer_signature_ids: None,
            }
        }
    }
}

/// Whether the local `name_expr` names is declared before `call_position` as `local f = <name or path>` and never written again.
fn is_unwritten_alias(
    db: &DbIndex,
    file_id: FileId,
    name_expr: &LuaNameExpr,
    call_position: TextSize,
) -> bool {
    let Some(file_refs) = db.get_reference_index().get_local_reference(&file_id) else {
        return false;
    };
    let Some(decl_id) = file_refs.get_decl_id(&name_expr.get_range()) else {
        return false;
    };
    let Some(decl) = db.get_decl_index().get_decl(&decl_id) else {
        return false;
    };
    if !matches!(decl.extra, LuaDeclExtra::Local { .. }) || decl.get_position() > call_position {
        return false;
    }
    let Some(root) = db
        .get_vfs()
        .get_syntax_tree(&file_id)
        .map(|tree| tree.get_red_root())
    else {
        return false;
    };
    let Some(value) = decl
        .get_value_syntax_id()
        .and_then(|syntax_id| syntax_id.to_node_from_root(&root))
        .and_then(LuaExpr::cast)
    else {
        return false;
    };
    matches!(value, LuaExpr::NameExpr(_) | LuaExpr::IndexExpr(_))
        && !file_refs
            .get_decl_references(&decl_id)
            .is_some_and(|references| {
                references
                    .cells
                    .iter()
                    .any(|cell| cell.is_write && cell.range.start() >= value.get_range().end())
            })
}

fn include_returned_members(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    name_expr: &LuaNameExpr,
    call_position: TextSize,
) -> IncludeReturnedMembers {
    let Some(file_refs) = db.get_reference_index().get_local_reference(&file_id) else {
        return IncludeReturnedMembers::default();
    };
    let Some(decl_id) = file_refs.get_decl_id(&name_expr.get_range()) else {
        return IncludeReturnedMembers::default();
    };
    let Some(decl) = db.get_decl_index().get_decl(&decl_id) else {
        return IncludeReturnedMembers::default();
    };
    if !matches!(decl.extra, LuaDeclExtra::Local { .. }) || decl.get_position() > call_position {
        return IncludeReturnedMembers::default();
    }
    let Some(root) = db
        .get_vfs()
        .get_syntax_tree(&file_id)
        .map(|tree| tree.get_red_root())
    else {
        return IncludeReturnedMembers::default();
    };
    let Some(LuaExpr::IndexExpr(index_expr)) = decl
        .get_value_syntax_id()
        .and_then(|syntax_id| syntax_id.to_node_from_root(&root))
        .and_then(LuaExpr::cast)
    else {
        return IncludeReturnedMembers::default();
    };
    let mut optional_receiver = None;
    let reassigned = file_refs
        .get_decl_references(&decl_id)
        .is_some_and(|references| {
            let mut replacements = references.cells.iter().filter(|cell| {
                cell.is_write
                    && cell.range.start() >= index_expr.get_range().end()
                    && cell.range.start() < call_position
                    && !write_only_replaces_absent_callback(&root, cell.range, name_expr)
            });
            let Some(write) = replacements.next() else {
                return false;
            };
            if replacements.next().is_some() {
                return true;
            }
            let Some(assignment) = optional_callback_write_preserving_initializer(
                db,
                cache,
                name_expr,
                decl_id,
                &root,
                write.range,
                call_position,
            ) else {
                return true;
            };
            let (vars, values) = assignment.get_var_and_expr_list();
            if let ([_], [LuaExpr::ClosureExpr(replacement)]) = (vars.as_slice(), values.as_slice())
                && replacement
                    .get_params_list()
                    .and_then(|params| params.get_params().next())
                    .and_then(|param| param.get_name_token())
                    .is_some_and(|token| token.get_name_text() == "self")
            {
                optional_receiver = Some(LuaSignatureId::from_closure(file_id, replacement));
            }
            false
        });
    let Some(index_key) = index_expr.get_index_key() else {
        return IncludeReturnedMembers::default();
    };
    if !matches!(index_key, LuaIndexKey::Expr(_)) {
        return IncludeReturnedMembers::default();
    }
    let concrete_key = match &index_key {
        LuaIndexKey::Expr(expr) => {
            concrete_literal_index_member_key(db, &file_refs, &root, expr, call_position)
        }
        _ => None,
    };
    let Some(source_expr) = index_expr.get_prefix_expr() else {
        return IncludeReturnedMembers::default();
    };

    let Some(member_id) = exact_source_member_id(db, cache, &source_expr) else {
        return IncludeReturnedMembers::default();
    };
    let mut visited = HashSet::default();
    let mut target_file_ids =
        include_targets_from_member(db, cache, file_id, call_position, member_id, &mut visited);
    let mut members = IncludeReturnedMembers::default();
    if reassigned {
        // The callback was reassigned between its include-sourced value and
        // the call, so no include target is a sound answer here; mark every
        // one unreachable so the inferred fallback cannot resurrect it.
        for target_file_id in target_file_ids {
            if let Some(returned_table) = returned_table_info(db, scope, target_file_id) {
                members.unreachable.extend(
                    returned_table
                        .member_signatures
                        .iter()
                        .map(|member| member.signature_id),
                );
            }
        }
        return members;
    }
    for superseded_file_id in
        superseded_include_targets(db, cache, file_id, call_position, member_id)
    {
        if target_file_ids.contains(&superseded_file_id) {
            continue;
        }
        if let Some(returned_table) = returned_table_info(db, scope, superseded_file_id) {
            members.unreachable.extend(
                returned_table
                    .member_signatures
                    .iter()
                    .map(|member| member.signature_id),
            );
        }
    }
    if target_file_ids.len() != 1 {
        match exact_if_else_load_targets(db, cache, file_id, member_id, &target_file_ids) {
            Some(IfElseLoadTargets::Both) => {}
            Some(IfElseLoadTargets::Known { selected, rejected }) => {
                if let Some(returned_table) = returned_table_info(db, scope, rejected) {
                    members.unreachable.extend(
                        returned_table
                            .member_signatures
                            .iter()
                            .map(|member| member.signature_id),
                    );
                }
                target_file_ids.retain(|id| *id == selected);
            }
            None => return members,
        }
    }
    members.concrete = concrete_key.as_ref().map(|_| Vec::new());
    for target_file_id in target_file_ids {
        let Some(returned_table) = returned_table_info(db, scope, target_file_id) else {
            continue;
        };
        for member in &returned_table.member_signatures {
            let visible =
                stable_visible_member_id_from_history(db, &member.history, file_id, call_position)
                    == Some(member.member_id);
            if visible {
                members.reachable.push(member.signature_id);
                if let (Some(key), Some(concrete)) = (&concrete_key, members.concrete.as_mut())
                    && db
                        .get_member_index()
                        .get_member(&member.member_id)
                        .is_some_and(|member| member.get_key() == key)
                {
                    concrete.push(member.signature_id);
                }
            } else {
                members.unreachable.push(member.signature_id);
            }
        }
    }
    members.optional_receiver = optional_receiver;
    members
}

enum IfElseLoadTargets {
    Both,
    Known { selected: FileId, rejected: FileId },
}

/// Prove that two distinct load sites are the only writes to the same
/// field. Keep computed paths and other multi-target assignments conservative.
fn exact_if_else_load_targets(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    member_id: LuaMemberId,
    targets: &[FileId],
) -> Option<IfElseLoadTargets> {
    let [first, second] = targets else {
        return None;
    };
    let history = member_history_item(db, member_id)?;
    let [lhs, rhs] = history.member_ids_slice() else {
        return None;
    };
    let load_write = |id: LuaMemberId| {
        if id.file_id != file_id {
            return None;
        }
        let LuaExpr::CallExpr(call) = get_member_value_expr(db, id)? else {
            return None;
        };
        let target = dependency_target_from_value_call(db, file_id, &call)?;
        let assignment = call.ancestors::<LuaAssignStat>().next()?;
        let branch = assignment.ancestors::<LuaIfStat>().next()?;
        Some((target, assignment.get_range(), branch))
    };
    let (left, left_range, branch) = load_write(*lhs)?;
    let (right, right_range, other_branch) = load_write(*rhs)?;
    if branch != other_branch
        || !((left == *first && right == *second) || (left == *second && right == *first))
        || branch.get_else_if_clause_list().next().is_some()
    {
        return None;
    }
    let then_block = branch.get_block()?;
    let else_block = branch.get_else_clause()?.get_block()?;
    let (then_file, else_file) = if is_only_statement(&then_block, left_range)
        && is_only_statement(&else_block, right_range)
    {
        (left, right)
    } else if is_only_statement(&then_block, right_range)
        && is_only_statement(&else_block, left_range)
    {
        (right, left)
    } else {
        return None;
    };
    match exact_straight_line_condition(db, file_id, &branch) {
        Some(true) => Some(IfElseLoadTargets::Known {
            selected: then_file,
            rejected: else_file,
        }),
        Some(false) => Some(IfElseLoadTargets::Known {
            selected: else_file,
            rejected: then_file,
        }),
        None => is_unmodified_unknown_parameter_test(db, cache, file_id, &branch)
            .then_some(IfElseLoadTargets::Both),
    }
}

/// Trust a literal guard or an immediate, plain assignment to that exact
/// local. A guessed type or an earlier conditional assignment isn't proof.
fn exact_straight_line_condition(
    db: &DbIndex,
    file_id: FileId,
    branch: &LuaIfStat,
) -> Option<bool> {
    let condition = branch.get_condition_expr()?;
    let literal = match condition {
        LuaExpr::LiteralExpr(literal) => literal,
        LuaExpr::NameExpr(name) => {
            let previous = branch
                .syntax()
                .prev_sibling()
                .and_then(LuaAssignStat::cast)?;
            if previous.get_assign_op()?.get_token_kind() != glua_parser::LuaTokenKind::TkAssign {
                return None;
            }
            let (vars, exprs) = previous.get_var_and_expr_list();
            let ([LuaVarExpr::NameExpr(target)], [LuaExpr::LiteralExpr(literal)]) =
                (vars.as_slice(), exprs.as_slice())
            else {
                return None;
            };
            let refs = db.get_reference_index().get_local_reference(&file_id)?;
            let condition_decl = refs.get_decl_id(&name.get_range())?;
            if refs.get_decl_id(&target.get_range()) != Some(condition_decl) {
                return None;
            }
            literal.clone()
        }
        _ => return None,
    };
    match literal.get_literal()? {
        LuaLiteralToken::Bool(value) => Some(value.is_true()),
        LuaLiteralToken::Nil(_) => Some(false),
        _ => None,
    }
}

fn is_unmodified_unknown_parameter_test(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    branch: &LuaIfStat,
) -> bool {
    unknown_parameter_test_owner(db, cache, file_id, branch).is_some()
}

fn unknown_parameter_test_owner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    branch: &LuaIfStat,
) -> Option<LuaSignatureId> {
    let LuaExpr::NameExpr(condition) = branch.get_condition_expr()? else {
        return None;
    };
    let owner = unmodified_parameter_signature(db, file_id, &condition)?;
    matches!(
        infer_expr(db, cache, LuaExpr::NameExpr(condition)),
        Ok(LuaType::Unknown | LuaType::Any | LuaType::Boolean)
    )
    .then_some(owner)
}

fn unmodified_parameter_signature(
    db: &DbIndex,
    file_id: FileId,
    name: &LuaNameExpr,
) -> Option<LuaSignatureId> {
    let refs = db.get_reference_index().get_local_reference(&file_id)?;
    let decl_id = refs.get_decl_id(&name.get_range())?;
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    let LuaDeclExtra::Param { signature_id, .. } = decl.extra else {
        return None;
    };
    (!refs
        .get_decl_references(&decl_id)
        .is_some_and(|references| {
            references
                .cells
                .iter()
                .any(|cell| cell.is_write && cell.range.start() > decl.get_position())
        }))
    .then_some(signature_id)
}

/// Returns the optional replacement assignment only when the original
/// initializer also reaches this exact call site.
fn optional_callback_write_preserving_initializer(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    callback: &LuaNameExpr,
    decl_id: LuaDeclId,
    root: &glua_parser::LuaSyntaxNode,
    write_range: TextRange,
    call_position: TextSize,
) -> Option<LuaAssignStat> {
    let write = root
        .covering_element(write_range)
        .ancestors()
        .find_map(LuaNameExpr::cast)
        .filter(|name| name.get_range() == write_range)?;
    let assignment = write.ancestors::<LuaAssignStat>().next()?;
    let closure = callback.ancestors::<LuaClosureExpr>().next()?;
    let body = closure.get_block()?;
    let may_skip_write = if let Some(branch) = assignment.ancestors::<LuaIfStat>().next() {
        branch.get_range().end() <= call_position
            && branch.get_else_clause().is_none()
            && branch.get_else_if_clause_list().next().is_none()
            && body
                .get_stats()
                .any(|stat| stat.get_range() == branch.get_range())
            && branch
                .get_block()
                .is_some_and(|block| is_only_statement(&block, assignment.get_range()))
            && is_unmodified_unknown_parameter_test(db, cache, decl_id.file_id, &branch)
    } else if let Some(loop_stat) = assignment.ancestors::<LuaForStat>().next() {
        numeric_for_may_skip_callback_write(
            db,
            cache,
            decl_id,
            &closure,
            &body,
            &loop_stat,
            &assignment,
            callback,
        )
    } else {
        optional_local_callback_writer(db, cache, decl_id, &closure, &body, &assignment, callback)
    };
    if !may_skip_write {
        return None;
    }
    let tree = db.get_flow_index().get_flow_tree(&decl_id.file_id)?;
    let flow = tree.get_flow_id(callback.get_syntax_id())?;
    tree.reaching_definitions(decl_id, flow)
        .contains(&crate::LuaDefinitionId::Declaration(decl_id))
        .then_some(assignment)
}

fn is_only_statement(block: &LuaBlock, range: TextRange) -> bool {
    let mut stats = block.get_stats();
    stats.next().is_some_and(|stat| stat.get_range() == range) && stats.next().is_none()
}

/// A default-step numeric loop starting at 1 skips its body for a zero limit.
/// The flow binder does not prove a numeric loop runs at least once; require
/// this small setup/loop/call shape independently, with no earlier guards.
fn numeric_for_may_skip_callback_write(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl_id: LuaDeclId,
    closure: &LuaClosureExpr,
    body: &LuaBlock,
    loop_stat: &LuaForStat,
    assignment: &LuaAssignStat,
    callback: &LuaNameExpr,
) -> bool {
    let mut stats = body.get_stats();
    let (
        Some(LuaStat::LocalStat(setup)),
        Some(LuaStat::ForStat(body_loop)),
        Some(LuaStat::CallExprStat(invoke)),
    ) = (stats.next(), stats.next(), stats.next())
    else {
        return false;
    };
    if stats.next().is_some()
        || !is_single_callback_initializer(&setup, decl_id)
        || body_loop.get_range() != loop_stat.get_range()
        || !is_direct_self_dispatch(&invoke, callback)
        || !loop_stat
            .get_block()
            .is_some_and(|block| is_only_statement(&block, assignment.get_range()))
    {
        return false;
    }

    let mut bounds = loop_stat.get_iter_expr();
    let (Some(start), Some(limit)) = (bounds.next(), bounds.next()) else {
        return false;
    };
    let is_literal = |expr: &LuaExpr, text: &str| {
        matches!(expr, LuaExpr::LiteralExpr(literal)
            if matches!(literal.get_literal(), Some(LuaLiteralToken::Number(token))
                if token.is_int() && token.syntax().text() == text))
    };
    if bounds.next().is_some() || !is_literal(&start, "1") {
        return false;
    }
    if is_literal(&limit, "0") {
        return true;
    }

    let LuaExpr::NameExpr(name) = &limit else {
        return false;
    };
    let file_id = decl_id.file_id;
    unmodified_parameter_signature(db, file_id, name)
        == Some(LuaSignatureId::from_closure(file_id, closure))
        && matches!(
            infer_expr(db, cache, limit),
            Ok(LuaType::Unknown | LuaType::Any | LuaType::Integer | LuaType::Number)
        )
}

fn is_single_callback_initializer(setup: &LuaLocalStat, decl_id: LuaDeclId) -> bool {
    let mut names = setup.get_local_name_list();
    let mut values = setup.get_value_exprs();
    names
        .next()
        .is_some_and(|name| name.get_position() == decl_id.position)
        && names.next().is_none()
        && values.next().is_some()
        && values.next().is_none()
}

fn is_direct_self_dispatch(invoke: &LuaCallExprStat, callback: &LuaNameExpr) -> bool {
    let Some(call) = invoke.get_call_expr() else {
        return false;
    };
    call.get_prefix_expr()
        .is_some_and(|prefix| prefix.get_range() == callback.get_range())
        && call.get_args_list().is_some_and(|args| {
            let mut args = args.get_args();
            matches!(args.next(), Some(LuaExpr::NameExpr(receiver))
                if receiver.get_name_text().as_deref() == Some("self"))
                && args.next().is_none()
        })
}

/// The caller can skip a local helper that alone replaces its callback.
/// Prove the helper's unique direct invocation using its lexical binding;
/// the ordinary flow graph does not model general captured-write effects.
fn optional_local_callback_writer(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl_id: LuaDeclId,
    caller: &LuaClosureExpr,
    body: &LuaBlock,
    assignment: &LuaAssignStat,
    callback: &LuaNameExpr,
) -> bool {
    let mut stats = body.get_stats();
    let (
        Some(LuaStat::LocalStat(setup)),
        Some(LuaStat::LocalFuncStat(helper)),
        Some(LuaStat::IfStat(guard)),
        Some(LuaStat::CallExprStat(dispatch)),
    ) = (stats.next(), stats.next(), stats.next(), stats.next())
    else {
        return false;
    };
    if stats.next().is_some()
        || !is_single_callback_initializer(&setup, decl_id)
        || !is_direct_self_dispatch(&dispatch, callback)
        || guard.get_else_clause().is_some()
        || guard.get_else_if_clause_list().next().is_some()
    {
        return false;
    }

    let (Some(helper_name), Some(helper_closure), Some(guard_body)) = (
        helper.get_local_name(),
        helper.get_closure(),
        guard.get_block(),
    ) else {
        return false;
    };
    if !helper_closure
        .get_params_list()
        .is_some_and(|params| params.get_params().next().is_none())
        || !helper_closure
            .get_block()
            .is_some_and(|block| is_only_statement(&block, assignment.get_range()))
    {
        return false;
    }

    let (vars, values) = assignment.get_var_and_expr_list();
    let ([LuaVarExpr::NameExpr(captured)], [LuaExpr::ClosureExpr(_)]) =
        (vars.as_slice(), values.as_slice())
    else {
        return false;
    };
    let mut guard_stats = guard_body.get_stats();
    let (Some(LuaStat::CallExprStat(invoke)), None) = (guard_stats.next(), guard_stats.next())
    else {
        return false;
    };
    let Some(call) = invoke.get_call_expr() else {
        return false;
    };
    let Some(LuaExpr::NameExpr(callee)) = call.get_prefix_expr() else {
        return false;
    };
    if !call
        .get_args_list()
        .is_some_and(|args| !args.is_single_arg_no_parens() && args.get_args().next().is_none())
    {
        return false;
    }

    let file_id = decl_id.file_id;
    let helper_id = LuaDeclId::new(file_id, helper_name.get_position());
    let Some(refs) = db.get_reference_index().get_local_reference(&file_id) else {
        return false;
    };
    if refs.get_decl_id(&captured.get_range()) != Some(decl_id)
        || refs.get_decl_id(&callee.get_range()) != Some(helper_id)
    {
        return false;
    }
    let Some(uses) = refs.get_decl_references(&helper_id) else {
        return false;
    };
    let mut sites = uses.cells.iter();
    if !sites
        .next()
        .is_some_and(|site| !site.is_write && site.range == callee.get_range())
        || sites.next().is_some()
    {
        return false;
    }

    unknown_parameter_test_owner(db, cache, file_id, &guard)
        == Some(LuaSignatureId::from_closure(file_id, caller))
}

/// The files the include writes of `member_id` load whose value a later write
/// of the same scope replaced before `call_position`.
fn superseded_include_targets(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    caller_file_id: FileId,
    call_position: TextSize,
    member_id: LuaMemberId,
) -> Vec<FileId> {
    let Some(history) = member_history_item(db, member_id) else {
        return Vec::new();
    };
    let writes = history
        .get_member_ids()
        .into_iter()
        .filter(|write| write.file_id != caller_file_id || write.get_position() < call_position)
        .collect::<Vec<_>>();
    let possible = possible_member_assignments_by_scope(db, writes.clone());
    let mut visited = HashSet::default();
    writes
        .into_iter()
        .filter(|write| !possible.contains(write))
        .flat_map(|write| {
            include_targets_from_exact_member(
                db,
                cache,
                caller_file_id,
                call_position,
                write,
                &mut visited,
            )
        })
        .collect()
}

fn concrete_literal_index_member_key(
    db: &DbIndex,
    file_refs: &crate::FileReference,
    root: &glua_parser::LuaSyntaxNode,
    expr: &LuaExpr,
    call_position: TextSize,
) -> Option<LuaMemberKey> {
    let mut visiting = HashSet::default();
    concrete_literal_index_member_key_inner(db, file_refs, root, expr, call_position, &mut visiting)
}

fn concrete_literal_index_member_key_inner(
    db: &DbIndex,
    file_refs: &crate::FileReference,
    root: &glua_parser::LuaSyntaxNode,
    expr: &LuaExpr,
    call_position: TextSize,
    visiting: &mut HashSet<LuaDeclId>,
) -> Option<LuaMemberKey> {
    match expr {
        LuaExpr::ParenExpr(paren) => concrete_literal_index_member_key_inner(
            db,
            file_refs,
            root,
            &paren.get_expr()?,
            call_position,
            visiting,
        ),
        LuaExpr::LiteralExpr(literal) => match literal.get_literal()? {
            glua_parser::LuaLiteralToken::String(token) => Some(LuaMemberKey::Name(
                smol_str::SmolStr::new(token.get_value()).into(),
            )),
            glua_parser::LuaLiteralToken::Number(token) => match token.get_number_value() {
                glua_parser::NumberResult::Int(value) => Some(LuaMemberKey::Integer(value)),
                _ => None,
            },
            _ => None,
        },
        LuaExpr::NameExpr(name_expr) => {
            let decl_id = file_refs.get_decl_id(&name_expr.get_range())?;
            if !visiting.insert(decl_id) {
                return None;
            }
            let decl = db.get_decl_index().get_decl(&decl_id)?;
            if !matches!(decl.extra, LuaDeclExtra::Local { .. })
                || decl.get_position() > call_position
            {
                return None;
            }
            let value = decl
                .get_value_syntax_id()
                .and_then(|syntax_id| syntax_id.to_node_from_root(root))
                .and_then(LuaExpr::cast)?;
            if file_refs
                .get_decl_references(&decl_id)
                .is_some_and(|references| {
                    references.cells.iter().any(|cell| {
                        cell.is_write
                            && cell.range.start() >= value.get_range().end()
                            && cell.range.start() < call_position
                    })
                })
            {
                return None;
            }
            let result = concrete_literal_index_member_key_inner(
                db,
                file_refs,
                root,
                &value,
                call_position,
                visiting,
            );
            visiting.remove(&decl_id);
            result
        }
        _ => None,
    }
}

fn exact_source_member_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    source_expr: &LuaExpr,
) -> Option<LuaMemberId> {
    let member_id = match source_expr {
        LuaExpr::IndexExpr(index_expr) => {
            let semantic_decl = infer_expr_semantic_decl(
                db,
                cache,
                LuaExpr::IndexExpr(index_expr.clone()),
                Default::default(),
                Default::default(),
            );
            match semantic_decl {
                Some(LuaSemanticDeclId::Member(member_id)) => member_id,
                Some(_) => return None,
                None => exact_index_member_candidate(db, cache, index_expr)?,
            }
        }
        LuaExpr::ParenExpr(paren_expr) => {
            exact_source_member_id(db, cache, &paren_expr.get_expr()?)?
        }
        LuaExpr::CallExpr(call_expr) => {
            let signature_id = get_prefix_expr_signature_id(db, cache, call_expr)?;
            let guarded_arg_idx = exact_returned_arg_idx(db, call_expr, signature_id)?;
            let guarded_arg = call_expr.get_args_list()?.get_args().nth(guarded_arg_idx)?;
            exact_source_member_id(db, cache, &guarded_arg)?
        }
        _ => return None,
    };

    Some(member_id)
}

fn exact_index_member_candidate(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &glua_parser::LuaIndexExpr,
) -> Option<LuaMemberId> {
    let prefix_type = infer_expr(db, cache, index_expr.get_prefix_expr()?).ok()?;
    let owner = match prefix_type {
        LuaType::TableConst(table_id) => LuaMemberOwner::Element(table_id),
        LuaType::Def(type_id) | LuaType::Ref(type_id) => LuaMemberOwner::Type(type_id),
        _ => return None,
    };
    let member_key =
        crate::LuaMemberKey::from_index_key(db, cache, &index_expr.get_index_key()?).ok()?;
    let member_ids = db
        .get_member_index()
        .get_member_item(&owner, &member_key)?
        .get_member_ids();
    member_ids
        .into_iter()
        .min_by_key(|member_id| (member_id.file_id.id, u32::from(member_id.get_position())))
}

fn exact_returned_arg_idx(
    db: &DbIndex,
    call_expr: &LuaCallExpr,
    signature_id: LuaSignatureId,
) -> Option<usize> {
    if let Some(attribute) = find_signature_attribute_use(db, signature_id, RETURN_ALIAS_ATTRIBUTE)
    {
        let param = attribute
            .get_param_by_name("param")
            .or_else(|| attribute.args.first().and_then(|(_, typ)| typ.as_ref()));
        if let Some(LuaType::IntegerConst(param) | LuaType::DocIntegerConst(param)) = param {
            return usize::try_from(*param).ok();
        }
    }

    // Template correlation (`f<T>(value: T): T`) does not prove value identity.
    // Keep the embedded standard-library `assert` fallback for compatibility;
    // external declarations must opt in explicitly with `return_alias`.
    (call_expr.is_assert()
        && db
            .get_module_index()
            .get_workspace_id(signature_id.get_file_id())
            == Some(WorkspaceId::STD))
    .then_some(0)
}

fn stable_visible_member_id_at_call(
    db: &DbIndex,
    member_id: LuaMemberId,
    caller_file_id: FileId,
    call_position: TextSize,
) -> Option<LuaMemberId> {
    let history_item = member_history_item(db, member_id)?;
    stable_visible_member_id_from_history(db, &history_item, caller_file_id, call_position)
}

fn member_history_item(db: &DbIndex, member_id: LuaMemberId) -> Option<LuaMemberIndexItem> {
    let member = db.get_member_index().get_member(&member_id)?;
    let owner = db.get_member_index().get_current_owner(&member_id)?;
    let historical_ids = db
        .get_member_index()
        .get_current_owner_members_for_key(owner, member.get_key())
        .into_iter()
        .map(|member| member.get_id())
        .collect::<Vec<_>>();
    let history_item = match historical_ids.as_slice() {
        [] => return None,
        [member_id] => LuaMemberIndexItem::One(*member_id),
        _ => LuaMemberIndexItem::Many(historical_ids.into_boxed_slice()),
    };
    Some(history_item)
}

fn stable_visible_member_id_from_history(
    db: &DbIndex,
    history_item: &LuaMemberIndexItem,
    caller_file_id: FileId,
    call_position: TextSize,
) -> Option<LuaMemberId> {
    let visible_ids = history_item.visible_member_ids_with_realm_at_offset_from_history(
        db,
        &caller_file_id,
        call_position,
    );
    match visible_ids.as_slice() {
        [visible_id] => Some(*visible_id),
        [] => {
            // Same-file members assigned in a realm branch are hidden by the
            // general control-flow visibility rule once execution leaves that
            // branch. For this exact-source lookup, the caller's realm is
            // sufficient to recover a single earlier assignment. Multiple
            // compatible writes remain ambiguous and are rejected.
            let caller_mask = db
                .get_gmod_infer_index()
                .get_state_mask_at_offset(&caller_file_id, call_position);
            let compatible_ids = history_item
                .get_member_ids()
                .into_iter()
                .filter(|candidate_id| {
                    (candidate_id.file_id != caller_file_id
                        || candidate_id.get_position() < call_position)
                        && member_has_narrower_enclosing_realm(db, *candidate_id)
                        && caller_mask.is_compatible_with(
                            db.get_gmod_infer_index().get_state_mask_at_offset(
                                &candidate_id.file_id,
                                candidate_id.get_position(),
                            ),
                        )
                })
                .collect::<Vec<_>>();
            let [compatible_id] = compatible_ids.as_slice() else {
                return None;
            };
            Some(*compatible_id)
        }
        _ => None,
    }
}

fn member_has_narrower_enclosing_realm(db: &DbIndex, member_id: LuaMemberId) -> bool {
    let infer_index = db.get_gmod_infer_index();
    let member_mask =
        infer_index.get_state_mask_at_offset(&member_id.file_id, member_id.get_position());
    if member_mask.is_empty() {
        return false;
    }
    let Some(node) = db
        .get_vfs()
        .syntax_node_around(&member_id.file_id, member_id.get_syntax_id())
    else {
        return false;
    };

    node.ancestors().filter_map(LuaIfStat::cast).any(|if_stat| {
        infer_index.get_state_mask_at_offset(&member_id.file_id, if_stat.get_position())
            != member_mask
    })
}

fn include_targets_from_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    caller_file_id: FileId,
    call_position: TextSize,
    member_id: LuaMemberId,
    visited: &mut HashSet<LuaMemberId>,
) -> Vec<FileId> {
    let Some(history) = member_history_item(db, member_id) else {
        return Vec::new();
    };
    let candidate_member_ids =
        history.visible_member_ids_with_realm_at_offset(db, &caller_file_id, call_position);
    let candidate_member_ids = possible_member_assignments_by_scope(db, candidate_member_ids);
    let mut targets = Vec::new();
    for candidate_member_id in candidate_member_ids {
        targets.extend(include_targets_from_exact_member(
            db,
            cache,
            caller_file_id,
            call_position,
            candidate_member_id,
            visited,
        ));
    }
    targets.sort_unstable();
    targets.dedup();
    targets
}

fn possible_member_assignments_by_scope(
    db: &DbIndex,
    mut member_ids: Vec<LuaMemberId>,
) -> Vec<LuaMemberId> {
    member_ids.sort_unstable_by_key(|member_id| {
        let scope = db
            .get_member_index()
            .member_function_scope_range(*member_id);
        (
            member_id.file_id.id,
            scope.map(|range| range.start()),
            scope.map(|range| range.end()),
            member_id.get_position(),
        )
    });

    let mut possible_ids = Vec::with_capacity(member_ids.len());
    let mut current_scope = None;
    let mut current_scope_start = 0;
    for member_id in member_ids {
        let scope = (
            member_id.file_id,
            db.get_member_index().member_function_scope_range(member_id),
        );
        if current_scope != Some(scope) {
            current_scope = Some(scope);
            current_scope_start = possible_ids.len();
        }

        if !db
            .get_member_index()
            .is_non_overwriting_assignment_member(member_id)
        {
            possible_ids.truncate(current_scope_start);
        }
        possible_ids.push(member_id);
    }
    possible_ids
}

fn include_targets_from_exact_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    caller_file_id: FileId,
    call_position: TextSize,
    member_id: LuaMemberId,
    visited: &mut HashSet<LuaMemberId>,
) -> Vec<FileId> {
    if !visited.insert(member_id) {
        return Vec::new();
    }

    let Some(value_expr) = get_member_value_expr(db, member_id) else {
        return Vec::new();
    };
    let mut targets = match value_expr {
        LuaExpr::CallExpr(call_expr) => {
            if let Some(target_file_id) =
                dependency_target_from_value_call(db, member_id.file_id, &call_expr)
            {
                vec![target_file_id]
            } else if let Some(signature_id) = get_prefix_expr_signature_id(db, cache, &call_expr)
                && let Some(returned_arg_idx) = exact_returned_arg_idx(db, &call_expr, signature_id)
                && let Some(returned_arg) = call_expr
                    .get_args_list()
                    .and_then(|args| args.get_args().nth(returned_arg_idx))
                && let Some(next_member_id) = exact_source_member_id(db, cache, &returned_arg)
            {
                include_targets_from_member(
                    db,
                    cache,
                    caller_file_id,
                    call_position,
                    next_member_id,
                    visited,
                )
            } else {
                Vec::new()
            }
        }
        LuaExpr::IndexExpr(index_expr) => {
            if matches!(index_expr.get_index_key(), Some(LuaIndexKey::Expr(_))) {
                include_targets_from_dynamic_table_members(
                    db,
                    cache,
                    caller_file_id,
                    call_position,
                    &index_expr,
                    visited,
                )
            } else {
                let Some(LuaSemanticDeclId::Member(next_member_id)) = infer_expr_semantic_decl(
                    db,
                    cache,
                    LuaExpr::IndexExpr(index_expr),
                    Default::default(),
                    Default::default(),
                ) else {
                    return Vec::new();
                };
                include_targets_from_member(
                    db,
                    cache,
                    caller_file_id,
                    call_position,
                    next_member_id,
                    visited,
                )
            }
        }
        _ => Vec::new(),
    };
    targets.sort_unstable();
    targets.dedup();
    targets
}

fn include_targets_from_dynamic_table_members(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    caller_file_id: FileId,
    call_position: TextSize,
    index_expr: &glua_parser::LuaIndexExpr,
    visited: &mut HashSet<LuaMemberId>,
) -> Vec<FileId> {
    let Some(source_table_expr) = index_expr.get_prefix_expr() else {
        return Vec::new();
    };
    let Some(source_member_id) = exact_source_member_id(db, cache, &source_table_expr) else {
        return Vec::new();
    };
    let Some(source_history) = member_history_item(db, source_member_id) else {
        return Vec::new();
    };
    if source_history.get_member_ids().len() != 1
        || !matches!(
            get_member_value_expr(db, source_member_id),
            Some(LuaExpr::TableExpr(_))
        )
    {
        return Vec::new();
    }

    let Ok(LuaType::TableConst(table_id)) = infer_expr(db, cache, source_table_expr) else {
        return Vec::new();
    };
    let Some(members) = db
        .get_member_index()
        .get_members(&LuaMemberOwner::Element(table_id))
    else {
        return Vec::new();
    };
    let mut member_ids = members
        .into_iter()
        .map(|member| member.get_id())
        .collect::<Vec<_>>();
    member_ids.sort_unstable_by_key(|member_id| (member_id.file_id.id, member_id.get_position()));
    member_ids.dedup();

    let mut targets = Vec::new();
    for member_id in member_ids {
        if stable_visible_member_id_at_call(db, member_id, caller_file_id, call_position)
            != Some(member_id)
        {
            continue;
        }
        targets.extend(include_targets_from_member(
            db,
            cache,
            caller_file_id,
            call_position,
            member_id,
            visited,
        ));
    }
    targets.sort_unstable();
    targets.dedup();
    targets
}

fn dependency_target_from_value_call(
    db: &DbIndex,
    source_file_id: FileId,
    value_call: &LuaCallExpr,
) -> Option<FileId> {
    let compilefile_call_range = direct_called_prefix(value_call).map(|call| call.get_range());
    let mut target_file_ids = db
        .get_file_dependencies_index()
        .get_dependency_sites(&source_file_id)?
        .iter()
        .filter_map(|site| {
            let is_exact_call = match site.kind {
                LuaDependencyKind::Include => site.call_range == value_call.get_range(),
                LuaDependencyKind::CompileFile => compilefile_call_range == Some(site.call_range),
                _ => false,
            };
            is_exact_call.then_some(site.target_file_id).flatten()
        })
        .collect::<Vec<_>>();
    target_file_ids.sort_unstable();
    target_file_ids.dedup();
    let [target_file_id] = target_file_ids.as_slice() else {
        return None;
    };
    Some(*target_file_id)
}

fn write_only_replaces_absent_callback(
    root: &glua_parser::LuaSyntaxNode,
    write_range: TextRange,
    callback_name: &LuaNameExpr,
) -> bool {
    let Some(callback_name) = callback_name.get_name_text() else {
        return false;
    };
    let Some(write_name) = root
        .covering_element(write_range)
        .ancestors()
        .find_map(LuaNameExpr::cast)
        .filter(|name_expr| name_expr.get_range() == write_range)
    else {
        return false;
    };

    // `if not callback then callback = fallback end` cannot replace the mixin callback on
    // a path where that callback is subsequently invoked.
    write_name.ancestors::<LuaIfStat>().any(|if_stat| {
        let Some(block_range) = if_stat.get_block().map(|block| block.get_range()) else {
            return false;
        };
        if block_range.start() > write_range.start() || block_range.end() < write_range.end() {
            return false;
        }
        let Some(LuaExpr::UnaryExpr(condition)) = if_stat.get_condition_expr() else {
            return false;
        };
        condition
            .get_op_token()
            .is_some_and(|op| op.get_op() == glua_parser::UnaryOperator::OpNot)
            && matches!(
                condition.get_expr(),
                Some(LuaExpr::NameExpr(name_expr))
                    if name_expr.get_name_text().as_deref() == Some(callback_name.as_str())
            )
    })
}

fn direct_called_prefix(call_expr: &LuaCallExpr) -> Option<LuaCallExpr> {
    if !is_zero_arg_call(call_expr) {
        return None;
    }
    let mut prefix_expr = call_expr.get_prefix_expr()?;
    loop {
        match prefix_expr {
            LuaExpr::CallExpr(loader_call) => return Some(loader_call),
            LuaExpr::ParenExpr(paren_expr) => prefix_expr = paren_expr.get_expr()?,
            _ => return None,
        }
    }
}

fn returned_table_info(
    db: &DbIndex,
    scope: &mut CallScope,
    target_file_id: FileId,
) -> Option<Arc<ReturnedTableInfo>> {
    scope
        .returned_tables
        .entry(target_file_id)
        .or_insert_with(|| {
            let owner = returned_local_table_owner(db, target_file_id)?;
            let members = db.get_member_index().get_members(&owner)?;
            let member_signatures = members
                .into_iter()
                .filter_map(|member| {
                    let member_id = member.get_id();
                    let LuaExpr::ClosureExpr(closure) = get_member_value_expr(db, member_id)?
                    else {
                        return None;
                    };
                    let signature_id = LuaSignatureId::from_closure(target_file_id, &closure);
                    let signature = db.get_signature_index().get_declared(&signature_id)?;
                    let receiver_param_idx = if signature.is_colon_define {
                        signature.params.len()
                    } else if signature
                        .params
                        .first()
                        .is_some_and(|param| param == "self")
                    {
                        0
                    } else {
                        return None;
                    };
                    if get_mutated_params(db, target_file_id, &closure, signature.is_colon_define)
                        .contains(&receiver_param_idx)
                    {
                        return None;
                    }
                    Some(ReturnedMemberSignature {
                        member_id,
                        signature_id,
                        history: member_history_item(db, member_id)?,
                    })
                })
                .collect();
            Some(Arc::new(ReturnedTableInfo { member_signatures }))
        })
        .clone()
}

fn returned_local_table_owner(db: &DbIndex, file_id: FileId) -> Option<LuaMemberOwner> {
    let root = db.get_vfs().get_syntax_tree(&file_id)?.get_red_root();
    let mut return_stats = root
        .descendants_of::<LuaReturnStat>()
        .filter(|return_stat| return_stat.ancestors::<LuaClosureExpr>().next().is_none());
    let return_stat = return_stats.next()?;
    if return_stats.next().is_some() {
        return None;
    }
    let mut return_exprs = return_stat.get_expr_list();
    let LuaExpr::NameExpr(return_name) = return_exprs.next()? else {
        return None;
    };
    if return_exprs.next().is_some() {
        return None;
    }

    let file_refs = db.get_reference_index().get_local_reference(&file_id)?;
    let decl_id = file_refs.get_decl_id(&return_name.get_range())?;
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    if !matches!(decl.extra, LuaDeclExtra::Local { .. })
        || file_refs
            .get_decl_references(&decl_id)
            .is_some_and(|references| references.mutable)
    {
        return None;
    }
    let LuaExpr::TableExpr(table_expr) = decl
        .get_value_syntax_id()
        .and_then(|syntax_id| syntax_id.to_node_from_root(&root))
        .and_then(LuaExpr::cast)?
    else {
        return None;
    };
    Some(LuaMemberOwner::Element(InFiled::new(
        file_id,
        table_expr.get_range(),
    )))
}

fn is_self_name_expr(expr: &LuaExpr) -> bool {
    matches!(expr, LuaExpr::NameExpr(name) if name.get_name_text().as_deref() == Some("self"))
}

fn signature_id_from_name_expr(
    db: &DbIndex,
    file_id: FileId,
    name_expr: &LuaNameExpr,
    call_position: TextSize,
) -> Option<LuaSignatureId> {
    let name = name_expr.get_name_text()?;
    let signature_id = source_signature_at(db, file_id, name.as_str(), call_position)?;

    if name_expr_resolves_to_different_local_decl(db, file_id, name_expr, signature_id) {
        return None;
    }

    Some(signature_id)
}

fn name_expr_resolves_to_different_local_decl(
    db: &DbIndex,
    file_id: FileId,
    name_expr: &LuaNameExpr,
    signature_id: LuaSignatureId,
) -> bool {
    let Some(call_decl_id) = db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))
    else {
        return false;
    };

    let Some(call_decl) = db.get_decl_index().get_decl(&call_decl_id) else {
        return false;
    };
    // Source signatures in the raw path map come from function statements, so this
    // currently rejects any local shadow. The signature comparison keeps the rule
    // correct if local-function signatures are ever added to the same map.
    matches!(call_decl.extra, LuaDeclExtra::Local { .. })
        && db.get_signature_index().local_func_decl_for(&signature_id) != Some(call_decl_id)
}

fn is_call_site_realm_compatible(
    db: &DbIndex,
    caller_file_id: FileId,
    caller_position: TextSize,
    signature_id: LuaSignatureId,
) -> bool {
    if !db.get_emmyrc().gmod.enabled {
        return true;
    }

    let infer_index = db.get_gmod_infer_index();
    let caller_mask = infer_index.get_state_mask_at_offset(&caller_file_id, caller_position);
    let candidate_mask = infer_index
        .get_state_mask_at_offset(&signature_id.get_file_id(), signature_id.get_position());
    caller_mask.is_compatible_with(candidate_mask)
}

fn argument_type_is_usable(
    signature: &crate::LuaSignature,
    param_idx: usize,
    typ: &LuaType,
) -> bool {
    match typ {
        LuaType::Any | LuaType::Unknown | LuaType::Never => return false,
        LuaType::Union(union)
            if !union
                .types()
                .all(|typ| argument_type_is_usable(signature, param_idx, typ)) =>
        {
            return false;
        }
        LuaType::MultiLineUnion(union)
            if !union
                .get_unions()
                .iter()
                .all(|(typ, _)| argument_type_is_usable(signature, param_idx, typ)) =>
        {
            return false;
        }
        _ => {}
    }
    let is_receiver = if signature.is_colon_define {
        param_idx == signature.params.len()
    } else {
        param_idx == 0 && signature.params.first().is_some_and(|name| name == "self")
    };
    !is_receiver || crate::semantic::is_concrete_self_receiver_type(typ)
}

fn infer_supported_call_site_arg_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    arg: LuaExpr,
    calls_with_args: bool,
    fills_fields: bool,
) -> Option<(LuaType, LuaInferenceProvenanceKind)> {
    // A table a function fills fields into is only that caller's input, unless it is the
    // caller's receiver, which those members extend. An inline table literal cannot be
    // referenced after the call, so members installed on the parameter never reach a caller
    // through it.
    let is_receiver = is_receiver_self(db, file_id, &arg);
    let is_inline_table =
        calls_with_args && matches!(unparenthesized(arg.clone()), LuaExpr::TableExpr(_));
    infer_call_site_arg_value(db, cache, scope, file_id, arg, calls_with_args).filter(|(typ, _)| {
        is_receiver || (!is_inline_table && !(fills_fields && holds_table_const(typ)))
    })
}

/// Whether `expr` names its function's receiver: an implicit `self` or a leading `self` parameter.
fn is_receiver_self(db: &DbIndex, file_id: FileId, expr: &LuaExpr) -> bool {
    let LuaExpr::NameExpr(name_expr) = expr else {
        return false;
    };
    name_expr.get_name_text().as_deref() == Some("self")
        && db
            .get_reference_index()
            .get_var_reference_decl(&file_id, name_expr.get_range())
            .and_then(|decl_id| db.get_decl_index().get_decl(&decl_id))
            .is_some_and(|decl| {
                matches!(
                    &decl.extra,
                    LuaDeclExtra::Param { idx: 0, .. } | LuaDeclExtra::ImplicitSelf { .. }
                )
            })
}

fn infer_call_site_arg_value(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    arg: LuaExpr,
    calls_with_args: bool,
) -> Option<(LuaType, LuaInferenceProvenanceKind)> {
    if is_self_name_expr(&arg) {
        let typ = infer_expr(db, cache, arg).ok()?;
        return (!typ.is_unknown() && !typ.is_any() && !typ.is_never())
            .then_some((typ, LuaInferenceProvenanceKind::ContextualUnknown));
    }
    let value = infer_call_site_value_type(
        db,
        cache,
        scope,
        file_id,
        arg.clone(),
        0,
        calls_with_args,
        &mut HashSet::default(),
    );
    if !calls_with_args {
        return value;
    }
    // A name or field inference is certain of types an installer the call passes it to.
    value.or_else(|| {
        let arg = unparenthesized(arg);
        if !matches!(arg, LuaExpr::NameExpr(_) | LuaExpr::IndexExpr(_)) {
            return None;
        }
        let fact = crate::semantic::infer_expr_fact_with_cache(db, cache, arg);
        let typ = fact.typ();
        (fact.confidence() >= LuaInferenceConfidence::Certain
            && !typ.is_unknown()
            && !typ.is_any()
            && !typ.is_never()
            && !matches!(typ, LuaType::Variadic(_)))
        .then(|| (typ.clone(), LuaInferenceProvenanceKind::ConcreteValue))
    })
}

fn holds_table_const(typ: &LuaType) -> bool {
    match typ {
        LuaType::TableConst(_) => true,
        LuaType::Union(union) => union.types().any(holds_table_const),
        _ => false,
    }
}

fn unparenthesized(mut expr: LuaExpr) -> LuaExpr {
    while let LuaExpr::ParenExpr(paren) = &expr {
        let Some(inner) = paren.get_expr() else {
            break;
        };
        expr = inner;
    }
    expr
}

/// A local's value does not depend on which lookup reached it: any alias cycle
/// reachable from it fails the whole lookup, so each local is folded once per scope.
fn infer_call_site_value_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    scope: &mut CallScope,
    file_id: FileId,
    expr: LuaExpr,
    value_idx: usize,
    calls_with_args: bool,
    visiting: &mut HashSet<LuaDeclId>,
) -> Option<(LuaType, LuaInferenceProvenanceKind)> {
    match expr {
        LuaExpr::LiteralExpr(ref literal)
            if matches!(
                literal.get_literal(),
                Some(glua_parser::LuaLiteralToken::Dots(_))
            ) =>
        {
            None
        }
        LuaExpr::LiteralExpr(_) | LuaExpr::TableExpr(_) => {
            let typ = if value_idx == 0 {
                infer_expr(db, cache, expr).ok()?
            } else {
                LuaType::Nil
            };
            Some((typ, LuaInferenceProvenanceKind::ConcreteValue))
        }
        LuaExpr::CallExpr(ref call) => {
            let fact = crate::semantic::infer_expr_fact_with_cache(db, cache, expr.clone());
            // A call that takes arguments is evidence for an installer parameter, and only
            // when its result is certain.
            let accepted = is_zero_arg_call(call)
                || (calls_with_args && fact.confidence() >= LuaInferenceConfidence::Certain);
            if !accepted {
                return None;
            }
            let types = crate::semantic::infer_expr_list_types(
                db,
                cache,
                &[expr],
                Some(value_idx + 1),
                infer_expr,
            )
            .ok()?;
            let typ = types
                .get(value_idx)
                .map_or(LuaType::Nil, |(typ, _)| typ.clone());
            let kind = if fact.confidence() >= LuaInferenceConfidence::Certain {
                LuaInferenceProvenanceKind::ConcreteValue
            } else {
                LuaInferenceProvenanceKind::ContextualUnknown
            };
            Some((typ, kind))
        }
        LuaExpr::NameExpr(name) => {
            if value_idx != 0 {
                return Some((LuaType::Nil, LuaInferenceProvenanceKind::ConcreteValue));
            }
            let refs = db.get_reference_index().get_local_reference(&file_id)?;
            let decl_id = refs.get_decl_id(&name.get_range())?;
            let decl = db.get_decl_index().get_decl(&decl_id)?;
            if !matches!(decl.extra, LuaDeclExtra::Local { .. }) {
                return None;
            }
            if let Some(typ) = db
                .get_type_index()
                .get_type_cache(&decl_id.into())
                .filter(|cache| cache.is_doc())
            {
                return Some((
                    typ.as_type().clone(),
                    LuaInferenceProvenanceKind::ExplicitAnnotation,
                ));
            }
            if let Some(result) = scope.local_values.get(&(decl_id, calls_with_args)) {
                return result.clone();
            }
            if !visiting.insert(decl_id) {
                return None;
            }
            let result = (|| {
                let initializer = decl.get_initializer()?;
                let value = db
                    .get_vfs()
                    .syntax_node_around(&file_id, initializer.get_expr_syntax_id())
                    .and_then(LuaExpr::cast)?;
                let (mut typ, mut kind) = infer_call_site_value_type(
                    db,
                    cache,
                    scope,
                    file_id,
                    value,
                    initializer.get_ret_idx(),
                    calls_with_args,
                    visiting,
                )?;
                let mut writes = refs
                    .get_decl_references(&decl_id)?
                    .cells
                    .iter()
                    .filter(|cell| cell.is_write && cell.range != decl.get_range())
                    .collect::<Vec<_>>();
                writes.sort_unstable_by_key(|cell| cell.range.start());
                for write in writes {
                    let tree = db.get_vfs().syntax_tree_around(&file_id, write.range)?;
                    let name = tree
                        .get_red_root()
                        .covering_element(write.range)
                        .ancestors()
                        .find_map(LuaNameExpr::cast)?;
                    let assign = name.get_parent::<LuaAssignStat>()?;
                    let (vars, values) = assign.get_var_and_expr_list();
                    let idx = vars.iter().position(|var| var.get_range() == write.range)?;
                    let expr_idx = idx.min(values.len().checked_sub(1)?);
                    let (assigned, assigned_kind) = infer_call_site_value_type(
                        db,
                        cache,
                        scope,
                        file_id,
                        values[expr_idx].clone(),
                        idx - expr_idx,
                        calls_with_args,
                        visiting,
                    )?;
                    typ = TypeOps::Union.apply(db, &typ, &assigned);
                    if assigned_kind == LuaInferenceProvenanceKind::ContextualUnknown {
                        kind = assigned_kind;
                    } else if kind != LuaInferenceProvenanceKind::ContextualUnknown
                        && kind != assigned_kind
                    {
                        kind = LuaInferenceProvenanceKind::ConcreteValue;
                    }
                }
                Some((typ, kind))
            })();
            visiting.remove(&decl_id);
            scope
                .local_values
                .insert((decl_id, calls_with_args), result.clone());
            result
        }
        _ => None,
    }
}

/// The exact-receiver contribution only accepts a single concrete type: a
/// widened or composite receiver proves nothing about the callee's `self`.
fn exact_receiver_type_is_usable(typ: &LuaType) -> bool {
    !typ.is_unknown()
        && !typ.is_any()
        && !typ.is_never()
        && !matches!(typ, LuaType::Union(_) | LuaType::Intersection(_))
}

fn is_zero_arg_call(call_expr: &LuaCallExpr) -> bool {
    call_expr
        .get_args_list()
        .is_none_or(|args| args.get_args().next().is_none())
}

#[cfg(test)]
mod installer_concat_tests {
    use super::*;

    #[test]
    fn ordinary_concatenation_retains_all_keys() {
        let keys = |part: &[&str]| {
            InstallerKeyEval::values(
                part.iter()
                    .map(|word| InstallerKeyValue::String((*word).into()))
                    .collect(),
            )
        };
        let result = concat_installer_keys([keys(&["CAR_", "BUS_"]), keys(&["red", "blue"])]);
        assert!(!result.open);
        assert_eq!(
            result.values,
            ["BUS_blue", "BUS_red", "CAR_blue", "CAR_red"]
                .map(|key| InstallerKeyValue::String(key.into()))
        );
    }

    #[test]
    fn concats_over_the_key_budget_remain_open_without_partial_keys() {
        let mut prefixes = vec!["prefix".into(); MAX_INSTALLER_CONCAT_KEYS];
        let suffixes = vec!["suffix".into()];
        assert_eq!(
            installer_concat_capacity(&prefixes, &suffixes),
            Some(MAX_INSTALLER_CONCAT_KEYS)
        );
        prefixes.push("extra".into());
        assert!(installer_concat_capacity(&prefixes, &suffixes).is_none());
        let alternatives = InstallerKeyEval::values(
            (0..=MAX_INSTALLER_CONCAT_KEYS)
                .map(|key| InstallerKeyValue::Integer(key as i64))
                .collect(),
        );
        let result = concat_installer_keys([alternatives]);
        assert!(result.open && result.values.is_empty());
    }
}
