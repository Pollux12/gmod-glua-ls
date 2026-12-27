//! Resolves each call's callee in a derivation of its own, for the passes
//! that read it: call-site parameters and net helpers.

use glua_parser::{LuaAstNode, LuaCallExpr, LuaExpr, LuaSyntaxId};

use crate::semantic::{get_prefix_expr_signature_id, infer_expr};
use crate::{
    CacheOptions, DbIndex, FileId, LuaAnalysisPhase, LuaCallTarget, LuaInferCache, LuaSignatureId,
};

/// The view the per-file passes infer callees under: after the statements,
/// with dynamic fields, and without the call-site parameter facts one of them
/// produces.
pub(crate) fn pass_view() -> CacheOptions {
    CacheOptions {
        analysis_phase: LuaAnalysisPhase::Force,
        dynamic_fields_visible: true,
        call_site_params_visible: false,
    }
}

/// The call `syntax_id` names in `file_id`, if the file still has it, reading
/// only the top-level statement that holds it.
pub(super) fn call_at(
    db: &DbIndex,
    file_id: FileId,
    syntax_id: LuaSyntaxId,
) -> Option<LuaCallExpr> {
    LuaCallExpr::cast(db.get_vfs().syntax_node_around(&file_id, syntax_id)?)
}

/// Resolves the call `syntax_id` names with `cache`, which infers under the
/// view [`pass_view`] names, and stores what it targets.
pub(super) fn derive_call_target(
    db: &mut DbIndex,
    cache: &mut LuaInferCache,
    syntax_id: LuaSyntaxId,
) {
    let file_id = cache.get_file_id();
    let Some(call_expr) = call_at(db, file_id, syntax_id) else {
        return;
    };
    let target = resolve_call_target(db, cache, &call_expr);
    let role_signature = target.unique_then_declared().find(|signature_id| {
        db.get_signature_index()
            .get_declared(signature_id)
            .is_some_and(|signature| signature.has_call_arg_roles())
    });
    db.get_call_target_index_mut().set_target(
        file_id,
        call_expr.get_range(),
        target,
        role_signature,
    );
}

/// What `call_expr` targets, inferred with `cache`.
pub(crate) fn resolve_call_target(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
) -> LuaCallTarget {
    let file_id = cache.get_file_id();
    let declared = get_prefix_expr_signature_id(db, cache, call_expr);
    let prefix = call_expr.get_prefix_expr();
    let need_prefix_type = declared.is_none()
        || matches!(&prefix, Some(prefix @ LuaExpr::IndexExpr(_))
            if super::gmod::is_annotated_net_operation(db, prefix))
        || matches!(
            &prefix,
            Some(LuaExpr::NameExpr(name_expr))
                if db
                    .get_reference_index()
                    .get_local_reference(&file_id)
                    .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))
                    .is_some()
        );
    let prefix_type = if need_prefix_type {
        prefix.and_then(|prefix| infer_expr(db, cache, prefix).ok())
    } else {
        None
    };
    LuaCallTarget::new(declared, prefix_type.as_ref())
        .with_hook_callbacks(hook_callbacks_of(db, file_id, call_expr))
}

/// Visible callable signatures of an ambiguous member declaration, used only
/// when the declaration has more than one callable member in its history.
pub(super) fn ambiguous_declared_member_signature_ids(
    db: &DbIndex,
    file_id: FileId,
    call_position: rowan::TextSize,
    signature_id: LuaSignatureId,
) -> Option<Vec<LuaSignatureId>> {
    if db
        .get_signature_index()
        .local_func_decl_for(&signature_id)
        .is_some()
    {
        return None;
    }
    let signature_file = signature_id.get_file_id();
    let Some(tree) = db.get_vfs().syntax_tree_unread(&signature_file) else {
        db.get_member_index().note_member_file_read(signature_file);
        return None;
    };
    let Some(leaf) = tree
        .get_red_root()
        .token_at_offset(signature_id.get_position())
        .right_biased()
    else {
        db.get_member_index().note_member_file_read(signature_file);
        return None;
    };
    let Some(func_stat) = leaf
        .parent_ancestors()
        .find_map(glua_parser::LuaFuncStat::cast)
    else {
        db.get_member_index().note_member_file_read(signature_file);
        return None;
    };
    let Some(func_name) = func_stat.get_func_name() else {
        db.get_member_index().note_member_file_read(signature_file);
        return None;
    };
    let glua_parser::LuaVarExpr::IndexExpr(func_name) = func_name else {
        db.get_member_index().note_member_file_read(signature_file);
        return None;
    };
    let member_id = crate::LuaMemberId::new(func_name.get_syntax_id(), signature_id.get_file_id());
    let item = db
        .get_member_index()
        .get_member_item_by_member_id(member_id)?;
    if item.is_one() {
        return None;
    }
    let visible = item.visible_member_ids_with_realm_at_offset(db, &file_id, call_position);
    let mut signature_ids = Vec::new();
    for member_id in visible {
        let Some(expr) = crate::get_member_value_expr(db, member_id) else {
            continue;
        };
        if let LuaExpr::ClosureExpr(closure) = expr {
            signature_ids.push(LuaSignatureId::from_closure(member_id.file_id, &closure));
        }
    }
    signature_ids.sort_unstable_by_key(|id| (id.get_file_id().id, id.get_position()));
    signature_ids.dedup();
    (signature_ids.len() > 1 && signature_ids.contains(&signature_id)).then_some(signature_ids)
}

/// The closures `hook.Add` registers under the literal name `call_expr` emits.
fn hook_callbacks_of(
    db: &DbIndex,
    file_id: FileId,
    call_expr: &LuaCallExpr,
) -> Vec<LuaSignatureId> {
    let gmod_infer = db.get_gmod_infer_index();
    let Some(hook_name) = gmod_infer.hook_emit_name(&file_id, call_expr.get_syntax_id()) else {
        return Vec::new();
    };

    let mut callbacks = Vec::new();
    for &(add_file_id, syntax_id, callback_idx) in gmod_infer.hook_add_sites(hook_name) {
        let Some(add_call) = call_at(db, add_file_id, syntax_id) else {
            continue;
        };
        if let Some(LuaExpr::ClosureExpr(closure)) = add_call
            .get_args_list()
            .and_then(|args| args.get_args().nth(callback_idx))
        {
            callbacks.push(LuaSignatureId::from_closure(add_file_id, &closure));
        }
    }
    callbacks
}

/// What `call_expr`, one of `file_id`'s calls, targets, for a pass ranked after
/// the `CallTarget` derivations and starting at the same stage, so that the
/// call's ran first.
pub(super) fn call_target_of(
    db: &DbIndex,
    file_id: FileId,
    call_expr: &LuaCallExpr,
) -> Option<LuaCallTarget> {
    let target = db
        .get_call_target_index()
        .target(file_id, call_expr.get_range());
    debug_assert!(
        target.is_some(),
        "{file_id:?}'s call target at {:?} resolves first",
        call_expr.get_range()
    );
    target
}

/// Under `GLUALS_CHECK_CACHE`, once a re-analysis settled: reports every
/// stored call target that resolving its call again finds different.
pub(super) fn check_settled_call_targets(db: &DbIndex) {
    if !crate::db_index::derivation::check_cache() {
        return;
    }
    let mut file_ids = db.get_vfs().get_all_local_file_ids();
    file_ids.sort_unstable();
    for file_id in file_ids {
        let Some(root) = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .map(|tree| tree.get_chunk_node())
        else {
            continue;
        };
        let mut cache = LuaInferCache::new(file_id, pass_view());
        for call_expr in root.descendants::<LuaCallExpr>() {
            let range = call_expr.get_range();
            let Some(stored) = db.get_call_target_index().target(file_id, range) else {
                continue;
            };
            let fresh = resolve_call_target(db, &mut cache, &call_expr);
            if stored != fresh {
                eprintln!(
                    "[cache] call target mismatch {file_id:?} {range:?} stored={stored:?} fresh={fresh:?}",
                );
            }
        }
    }
}
