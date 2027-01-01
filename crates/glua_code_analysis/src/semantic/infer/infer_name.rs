use glua_parser::{
    LuaAstNode, LuaAstToken, LuaBlock, LuaCallExpr, LuaChunk, LuaClosureExpr, LuaExpr,
    LuaForRangeStat, LuaFuncStat, LuaIndexExpr, LuaIndexKey, LuaLocalFuncStat, LuaLocalStat,
    LuaNameExpr, LuaReturnStat, LuaStat, LuaSyntaxId, LuaSyntaxNode, LuaTableExpr, LuaTableField,
    LuaVarExpr, PathTrait,
};
use rowan::{TextRange, TextSize};
use std::sync::Arc;

use super::{
    InferFailReason, InferResult, infer_expr, infer_table_field_value_should_be,
    infer_table_should_be,
};
use crate::semantic::local_initializer_expr;
use crate::{
    CacheEntry, FileId, GmodStateMask, LuaArrayLen, LuaArrayType, LuaDecl, LuaDeclExtra, LuaDeclId,
    LuaInferCache, LuaMemberId, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId, LuaType,
    LuaTypeDeclId, ScriptedSingletons, SemanticDeclLevel, TypeOps,
    compilation::analyzer::{
        gmod::{
            detect_file_gamemode_scope, get_scripted_class_type_decl_id,
            name_expr_resolves_to_scoped_authoring_table,
        },
        in_dead_code, infer_for_range_iter_expr_func, is_bound_setmetatable_call,
    },
    db_index::{DbIndex, LuaDeclOrMemberId, LuaSignature, LuaSignatureId},
    infer_node_semantic_decl,
    semantic::{
        infer::narrow::{
            SelfRefId, VarRefId, infer_expr_narrow_type, infer_expr_narrow_type_with_self_base,
            remove_false_or_nil,
        },
        member::{
            find_members_with_key, find_members_with_key_in_workspace_for_file_at_offset,
            merge_open_table_types, visible_super_types_in_workspace_for_file_at_offset,
        },
        resolve_registered_vgui_method_context_for_func,
        semantic_info::resolve_global_decl_id,
    },
};

pub fn infer_name_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: LuaNameExpr,
) -> InferResult {
    let name_token = name_expr.get_name_token().ok_or(InferFailReason::None)?;
    let name = name_token.get_name_text();
    match name {
        "self" => {
            return infer_self(db, cache, name_expr);
        }
        "_G" | "_ENV" => return Ok(LuaType::Global),
        _ => {}
    }

    let file_id = cache.get_file_id();
    let references_index = db.get_reference_index();
    let range = name_expr.get_range();
    let decl_id = references_index
        .get_local_reference(&file_id)
        .and_then(|file_ref| file_ref.get_decl_id(&range));

    let decl = decl_id.and_then(|id| db.get_decl_index().get_decl(&id));
    let reads_local = decl.is_some_and(LuaDecl::is_local);
    // A loader-created scratch slot is local to the loaded file's
    // execution context. A same-spelled lexical local still takes precedence.
    if !reads_local
        && db.get_emmyrc().gmod.enabled
        && let Some(class) =
            db.get_gmod_infer_index()
                .loader_binding_for_slot(file_id, name, range.start())
        && name_expr.ancestors::<LuaClosureExpr>().next().is_none()
    {
        return Ok(LuaType::Def(class.clone()));
    }
    // `local x = foo` cannot see a `foo` declared further down the same file,
    // so those declarations are filtered out of every global lookup below —
    // including the one the resolved `decl_id` would otherwise point at.
    let skip_later_decls_in_current_file =
        !reads_local && reads_global_declared_later_in_file(db, file_id, &name_expr, name);
    let decl_id = decl_id.filter(|id| {
        !(skip_later_decls_in_current_file
            && id.file_id == file_id
            && id.position > name_expr.get_position())
    });

    let result = if let Some(decl_id) = decl_id {
        if decl.is_some_and(LuaDecl::is_global)
            && let Some(class_decl_id) =
                resolve_global_singleton_scripted_type_decl_id(db, cache, name)
        {
            Ok(LuaType::Def(class_decl_id))
        } else {
            infer_local_decl_name_type(db, cache, &name_expr, decl_id)
        }
    } else {
        if let Some(implicit_module_type) =
            infer_legacy_module_implicit_type(db, file_id, name_expr.get_position(), name)
        {
            return Ok(implicit_module_type);
        }

        if let Some(class_decl_id) = resolve_global_singleton_scripted_type_decl_id(db, cache, name)
        {
            return Ok(LuaType::Def(class_decl_id));
        }

        if let Some(class_decl_id) =
            name_expr_resolves_to_scoped_authoring_table(db, file_id, &name_expr)
        {
            return Ok(LuaType::Def(class_decl_id));
        }

        // The var-ref path narrows through the decl the reference index found,
        // which here is the very declaration this read cannot have seen, so it
        // would reintroduce what the filter removes. Go straight to the
        // filtered global lookup.
        if skip_later_decls_in_current_file {
            infer_global_type_impl(
                db,
                Some(file_id),
                Some(name_expr.get_position()),
                name,
                true,
            )
        } else {
            match get_name_expr_var_ref_id(db, cache, &name_expr) {
                Some(var_ref_id) => {
                    let narrow_res = infer_expr_narrow_type(
                        db,
                        cache,
                        LuaExpr::NameExpr(name_expr.clone()),
                        var_ref_id,
                    );
                    if decl_id.is_none()
                        && let Ok(typ) = &narrow_res
                        && let Some(global_type) =
                            positional_global_table_fallback(db, cache, &name_expr, typ)
                    {
                        return Ok(global_type);
                    }
                    narrow_res.or_else(|_| {
                        infer_global_type_cached(db, cache, Some(name_expr.get_position()), name)
                    })
                }
                None => infer_global_type_cached(db, cache, Some(name_expr.get_position()), name),
            }
        }
    };

    if let Some(decl_id) = decl_id
        && result.as_ref().is_ok_and(|typ| typ.contain_tpl())
        && let Some(iter_type) =
            try_infer_enclosing_for_range_iter_type(db, cache, name_expr.syntax(), decl_id)
    {
        return Ok(iter_type);
    }

    // When the inferred type contains unresolved SelfInfer (e.g. from
    // `local selfTbl = GetTable(self)` where the call's SelfInfer wasn't
    // resolved during compilation), resolve it using the enclosing method's
    // self type.
    if let Ok(ref typ) = result {
        if contains_self_infer(typ) {
            if let Some(self_type) = infer_enclosing_self_type(db, cache, &name_expr) {
                return Ok(resolve_self_infer(typ, &self_type));
            }
        }
    }

    result
}

pub(crate) fn resolve_global_singleton_scripted_type_decl_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name: &str,
) -> Option<LuaTypeDeclId> {
    let file_id = cache.get_file_id();
    let singletons = cache
        .scripted_global_singleton_type_cache
        .get_or_insert_with(|| scripted_singletons(db, file_id));
    if singletons.gamemode_names.contains(name)
        && let Some(type_decl_id) = file_gamemode_class(db, cache)
    {
        return Some(type_decl_id);
    }
    cache
        .scripted_global_singleton_type_cache
        .as_ref()?
        .classes
        .get(name)
        .cloned()
}

/// The global singleton names the config's scripted-class scopes bind.
fn scripted_singletons(db: &DbIndex, file_id: FileId) -> ScriptedSingletons {
    let mut singletons = ScriptedSingletons::default();
    let emmyrc = db.get_file_emmyrc(file_id);
    if !emmyrc.gmod.enabled {
        return singletons;
    }
    let definitions = emmyrc
        .gmod
        .scripted_class_scopes
        .resolved_definitions_slice();
    for definition in definitions
        .iter()
        .filter(|definition| definition.is_global_singleton)
    {
        let class_name = definition
            .fixed_class_name
            .as_deref()
            .unwrap_or(&definition.class_global);
        let type_decl_id = get_scripted_class_type_decl_id(&definition.class_global, class_name);
        singletons
            .classes
            .insert(definition.class_global.clone(), type_decl_id.clone());
        for alias in &definition.aliases {
            singletons
                .classes
                .insert(alias.clone(), type_decl_id.clone());
        }
    }
    // A file inside a gamemode folder scopes `GM`/`GAMEMODE` to that
    // gamemode's class: the runtime global `GAMEMODE` is the gamemode table,
    // so plugin and entity files see the same members `gamemode/**` files
    // author.
    if let Some(definition) = definitions
        .iter()
        .find(|definition| definition.id == "gamemodes")
    {
        singletons
            .gamemode_names
            .insert(definition.class_global.clone());
        singletons
            .gamemode_names
            .extend(definition.aliases.iter().cloned());
        if definition.class_global == "GM" {
            singletons.gamemode_names.insert("GAMEMODE".to_string());
        }
    }
    singletons
}

/// The class of the gamemode the cache's file belongs to.
fn file_gamemode_class(db: &DbIndex, cache: &mut LuaInferCache) -> Option<LuaTypeDeclId> {
    if let Some(class) = cache.tracked_get(|cache| &mut cache.gamemode_class_cache, &()) {
        return class;
    }
    let frame = crate::db_index::derivation::open_frame();
    let class = detect_file_gamemode_scope(db, cache.get_file_id()).map(|(_, scope_match)| {
        get_scripted_class_type_decl_id(&scope_match.global_name, &scope_match.class_name)
    });
    cache.tracked_insert(
        |cache| &mut cache.gamemode_class_cache,
        (),
        class.clone(),
        frame,
    );
    class
}

fn infer_local_decl_name_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
    decl_id: LuaDeclId,
) -> InferResult {
    let var_ref_id = VarRefId::VarRef(decl_id);
    let result =
        infer_expr_narrow_type(db, cache, LuaExpr::NameExpr(name_expr.clone()), var_ref_id);

    let is_global = db
        .get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.is_global());

    if is_global
        && let Ok(typ) = &result
        && let Some(global_type) = positional_global_table_fallback(db, cache, name_expr, typ)
    {
        return Ok(global_type);
    }

    if let Ok(typ) = &result
        && let Some(initializer_type) = try_local_decl_initializer_fallback_type(
            db,
            cache,
            decl_id,
            typ,
            name_expr.get_position(),
        )
    {
        if is_global
            && let Some(global_type) =
                positional_global_table_fallback(db, cache, name_expr, &initializer_type)
        {
            return Ok(global_type);
        }
        return Ok(initializer_type);
    }

    if let Ok(typ) = &result
        && let Some(transformed) =
            try_in_place_ipairs_transform_element_type(db, cache, name_expr, decl_id, typ)
    {
        return Ok(transformed);
    }

    result
}

fn positional_global_table_fallback(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
    typ: &LuaType,
) -> Option<LuaType> {
    if !typ.is_nil() && !matches!(typ, LuaType::TableConst(_) | LuaType::MergedTable(_)) {
        return None;
    }
    let name_token = name_expr.get_name_token()?;
    let name = name_token.get_name_text();
    let global_type =
        infer_global_type_cached(db, cache, Some(name_expr.get_position()), name).ok()?;
    (global_type.is_custom_type()
        || (!global_type.is_nil()
            && !global_type.is_nullable()
            && !global_type.is_unknown()
            && !matches!(global_type, LuaType::Any | LuaType::Never)))
    .then_some(global_type)
}

/// Recognises the in-place `ipairs` transform idiom
/// `for k, v in ipairs(arr) do arr[k] = expr end` and returns the array type the
/// loop leaves behind for a read that follows it. `ipairs` walks exactly the
/// array's sequential part and the body rewrites every element it visits, so
/// after the loop each element is the RHS type -- provable coverage, not a
/// guess. The read has to sit past the loop's end; the loop's own header and
/// body still see the pre-transform element type.
fn try_in_place_ipairs_transform_element_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
    decl_id: LuaDeclId,
    current_type: &LuaType,
) -> Option<LuaType> {
    let LuaType::Array(array) = current_type else {
        return None;
    };
    let file_id = cache.get_file_id();
    if decl_id.file_id != file_id {
        return None;
    }

    if !cache.in_place_ipairs_transform_cache.contains_key(&decl_id) {
        // Seed `None` before computing: inferring the loop's RHS re-reads the
        // array (through `ipairs`), and those reads sit inside the loop, so they
        // must resolve to the pre-transform element type rather than re-enter
        // this recogniser.
        cache.in_place_ipairs_transform_cache.insert(decl_id, None);
        let computed = compute_in_place_ipairs_transform(db, cache, decl_id, file_id);
        cache
            .in_place_ipairs_transform_cache
            .insert(decl_id, computed);
    }

    let (loop_end, element_type) = cache
        .in_place_ipairs_transform_cache
        .get(&decl_id)?
        .clone()?;

    let read_position = name_expr.get_position();
    if read_position < loop_end || is_written_between(db, decl_id, loop_end, read_position) {
        return None;
    }
    // Rewriting the elements should not disable callback bounds checking.
    let len = match array.get_len() {
        LuaArrayLen::CallbackMin(min) => LuaArrayLen::CallbackMin(*min),
        _ => LuaArrayLen::None,
    };
    Some(LuaType::Array(Arc::new(LuaArrayType::new(
        element_type,
        len,
    ))))
}

/// Whether `decl_id` is assigned anywhere from `start` up to `end`.
fn is_written_between(db: &DbIndex, decl_id: LuaDeclId, start: TextSize, end: TextSize) -> bool {
    db.get_reference_index()
        .get_local_reference(&decl_id.file_id)
        .and_then(|references| references.get_decl_references(&decl_id))
        .is_some_and(|references| {
            references.cells.iter().any(|cell| {
                cell.is_write && cell.range.start() >= start && cell.range.start() < end
            })
        })
}

/// Scans the array local's declaring block once for the in-place `ipairs`
/// transform loop and returns where it ends together with the element type it
/// leaves, or `None` when the block holds no such loop.
fn compute_in_place_ipairs_transform(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl_id: LuaDeclId,
    file_id: FileId,
) -> Option<(TextSize, LuaType)> {
    let root = db.get_vfs().get_syntax_tree(&file_id)?.get_red_root();
    let decl_token = root.token_at_offset(decl_id.position).right_biased()?;
    let block = decl_token.parent_ancestors().find_map(LuaBlock::cast)?;

    for stat in block.get_stats() {
        let LuaStat::ForRangeStat(for_range) = stat else {
            continue;
        };
        if for_range.get_position() <= decl_id.position {
            continue;
        }
        if let Some(element_type) =
            ipairs_transform_element_type(db, cache, &for_range, decl_id, file_id)
        {
            return Some((for_range.get_range().end(), element_type));
        }
    }
    None
}

/// The element type a `for k, v in ipairs(arr) do arr[k] = expr end` loop writes,
/// or `None` when the loop is not that exact shape over `decl_id`. The body's
/// write must be an unconditional direct child and the body itself must have no
/// control flow that skips or exits elements, so every visited element really
/// takes the RHS type.
fn ipairs_transform_element_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    for_range: &LuaForRangeStat,
    decl_id: LuaDeclId,
    file_id: FileId,
) -> Option<LuaType> {
    let iter_exprs = for_range.get_expr_list().collect::<Vec<_>>();
    let [LuaExpr::CallExpr(iter_call)] = iter_exprs.as_slice() else {
        return None;
    };
    if !is_global_ipairs_call(db, cache, file_id, iter_call) {
        return None;
    }

    let body = for_range.get_block()?;
    if loop_body_has_partial_coverage_risk(&body) {
        return None;
    }

    let iter_args = iter_call.get_args_list()?.get_args().collect::<Vec<_>>();
    let [LuaExpr::NameExpr(iter_arg)] = iter_args.as_slice() else {
        return None;
    };
    if !name_expr_resolves_to_decl(db, file_id, iter_arg, decl_id) {
        return None;
    }

    let key_name = for_range
        .get_var_name_list()
        .next()?
        .get_name_text()
        .to_string();

    let mut transform_rhs = None;
    for stat in body.get_stats() {
        let LuaStat::AssignStat(assign) = stat else {
            continue;
        };
        let (vars, exprs) = assign.get_var_and_expr_list();
        let ([LuaVarExpr::IndexExpr(index_expr)], [rhs]) = (vars.as_slice(), exprs.as_slice())
        else {
            continue;
        };
        let Some(LuaExpr::NameExpr(prefix)) = index_expr.get_prefix_expr() else {
            continue;
        };
        if !name_expr_resolves_to_decl(db, file_id, &prefix, decl_id) {
            continue;
        }
        let Some(LuaIndexKey::Expr(LuaExpr::NameExpr(key))) = index_expr.get_index_key() else {
            continue;
        };
        if key.get_name_text().as_deref() != Some(key_name.as_str()) {
            continue;
        }
        transform_rhs = Some(rhs.clone());
        break;
    }

    let element_type = infer_expr(db, cache, transform_rhs?).ok()?;
    (!element_type.is_unknown()).then_some(element_type)
}

/// Matches a bare `ipairs(...)` call that really resolves to the global builtin:
/// an `_G.ipairs(...)` index call, a local/param shadow, or a user-workspace
/// global redefinition of `ipairs` all fail, so their loops never get the
/// transform. The global must resolve to a declaration in the std or library
/// workspace; unresolved names and main/remote definitions are rejected.
fn is_global_ipairs_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    call: &LuaCallExpr,
) -> bool {
    let Some(LuaExpr::NameExpr(name_expr)) = call.get_prefix_expr() else {
        return false;
    };
    if name_expr.get_name_text().as_deref() != Some("ipairs") {
        return false;
    }

    if db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|file_ref| file_ref.get_decl_id(&name_expr.get_range()))
        .is_some()
    {
        return false;
    }

    match resolve_global_decl_id(db, cache, "ipairs", Some(&name_expr)) {
        None => false,
        Some(decl_id) => db
            .get_module_index()
            .get_workspace_id(decl_id.file_id)
            .is_some_and(|workspace_id| {
                let module_index = db.get_module_index();
                module_index.is_std_workspace_id(workspace_id)
                    || module_index.is_library_workspace_id(workspace_id)
            }),
    }
}

/// Whether the loop body contains control flow that can skip or exit elements,
/// which would leave parts of the array unrewritten by the transform's
/// unconditional element write. Mirrors the rejected-control-flow scan in the
/// numeric range population analyzer: nested closures are transparent, since
/// their control flow never escapes the enclosing loop.
fn loop_body_has_partial_coverage_risk(body: &LuaBlock) -> bool {
    for stat in body.descendants::<LuaStat>() {
        if is_node_in_nested_closure(stat.syntax(), body.syntax()) {
            continue;
        }
        match stat {
            LuaStat::BreakStat(_)
            | LuaStat::ReturnStat(_)
            | LuaStat::GotoStat(_)
            | LuaStat::LabelStat(_)
            | LuaStat::IfStat(_)
            | LuaStat::WhileStat(_)
            | LuaStat::RepeatStat(_)
            | LuaStat::ForStat(_)
            | LuaStat::ForRangeStat(_) => return true,
            _ => {}
        }
    }
    false
}

fn is_node_in_nested_closure(node: &LuaSyntaxNode, boundary: &LuaSyntaxNode) -> bool {
    node.ancestors()
        .take_while(|ancestor| ancestor != boundary)
        .any(|ancestor| LuaClosureExpr::can_cast(ancestor.kind().into()))
}

fn name_expr_resolves_to_decl(
    db: &DbIndex,
    file_id: FileId,
    name_expr: &LuaNameExpr,
    decl_id: LuaDeclId,
) -> bool {
    db.get_reference_index()
        .get_var_reference_decl(&file_id, name_expr.get_range())
        == Some(decl_id)
}

/// The `for ... in` loop around `name_expr` that declares `decl_id`, with the
/// variable's index among the loop's.
pub(crate) fn declaring_for_range(
    node: &LuaSyntaxNode,
    decl_id: LuaDeclId,
) -> Option<(LuaForRangeStat, usize)> {
    node.ancestors()
        .filter_map(LuaForRangeStat::cast)
        .find_map(|for_range| {
            let var_idx = for_range
                .get_var_name_list()
                .position(|var_name| var_name.get_position() == decl_id.position)?;
            Some((for_range, var_idx))
        })
}

/// The type of the loop variable `decl_id`, inferred from its loop's
/// iterator under `cache`'s view.
pub(crate) fn try_infer_enclosing_for_range_iter_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    node: &LuaSyntaxNode,
    decl_id: LuaDeclId,
) -> Option<LuaType> {
    if let Some(cached) = cache.for_range_iter_var_type_cache.get(&decl_id).cloned() {
        return match cached {
            CacheEntry::Cache(typ) => Some(typ),
            CacheEntry::Ready => {
                cache.cut_recursion();
                None
            }
            CacheEntry::Error(_) => None,
        };
    }

    let (for_range, var_idx) = declaring_for_range(node, decl_id)?;
    let iter_exprs = for_range.get_expr_list().collect::<Vec<_>>();
    cache
        .for_range_iter_var_type_cache
        .insert(decl_id, CacheEntry::Ready);
    let iter_var_types = match infer_for_range_iter_expr_func(db, cache, &iter_exprs) {
        Ok(iter_var_types) => iter_var_types,
        Err(reason) => {
            cache
                .for_range_iter_var_type_cache
                .insert(decl_id, CacheEntry::error(reason));
            return None;
        }
    };
    let ret_type = iter_var_types
        .get_type(var_idx)
        .cloned()
        .unwrap_or(LuaType::Unknown);
    let ret_type = if ret_type.contain_tpl() {
        if let Some(Some(proven)) = iter_var_types.settled_overrides.get(var_idx) {
            proven.clone()
        } else {
            ret_type
        }
    } else {
        ret_type
    };
    let ret_type = TypeOps::Remove.apply(db, &ret_type, &LuaType::Nil);
    cache
        .for_range_iter_var_type_cache
        .insert(decl_id, CacheEntry::Cache(ret_type.clone()));

    Some(ret_type)
}

pub(crate) fn try_local_decl_initializer_fallback_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl_id: LuaDeclId,
    current_type: &LuaType,
    query_position: TextSize,
) -> Option<LuaType> {
    if current_type.is_never() {
        if has_local_reassignment_between(db, cache, decl_id, query_position) {
            return None;
        }

        return try_infer_local_initializer_type(db, cache, decl_id);
    }

    if let Some(alias_type) = try_infer_flow_sensitive_alias_initializer_type(
        db,
        cache,
        decl_id,
        current_type,
        query_position,
    ) {
        return Some(alias_type);
    }

    if !((current_type.is_unknown() || current_type.is_nil())
        && local_decl_type_cache_is_inferred(db, decl_id)
        && is_gmod_dynamic_initializer(db, decl_id))
    {
        return None;
    }

    if has_local_reassignment_between(db, cache, decl_id, query_position) {
        return None;
    }

    let initializer_type = try_infer_local_initializer_type(db, cache, decl_id)?;
    initializer_type_is_informative(&initializer_type).then_some(initializer_type)
}

/// Whether re-reading the declaration's initializer can improve on a narrowed
/// type. A type whose only content once the falsy arms are removed is `unknown`
/// says nothing the narrowed type does not already say, and substituting it
/// would put back the `nil` a guard has just discharged.
fn initializer_type_is_informative(initializer_type: &LuaType) -> bool {
    !initializer_type.is_never()
        && !initializer_type.is_nil()
        && !remove_false_or_nil(initializer_type.clone()).is_unknown()
}

fn try_infer_flow_sensitive_alias_initializer_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl_id: LuaDeclId,
    current_type: &LuaType,
    query_position: TextSize,
) -> Option<LuaType> {
    if !(current_type.is_unknown() || current_type.is_nil() || current_type.is_table()) {
        return None;
    }

    if has_local_reassignment_between(db, cache, decl_id, query_position) {
        return None;
    }

    let (_, initializer_expr) = local_initializer_expr(db, decl_id)?;
    if !matches!(
        initializer_expr,
        LuaExpr::NameExpr(_) | LuaExpr::IndexExpr(_)
    ) {
        return None;
    }

    let initializer_ref =
        super::narrow::get_var_expr_var_ref_id(db, cache, initializer_expr.clone())?;
    if !db.get_flow_index().has_special_call_effect_before(
        &decl_id.file_id,
        decl_id.position,
        &initializer_ref,
    ) {
        return None;
    }

    let initializer_type = infer_expr(db, cache, initializer_expr).ok()?;
    (initializer_type_is_informative(&initializer_type) && !initializer_type.is_table())
        .then_some(initializer_type)
}

fn has_local_reassignment_between(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl_id: LuaDeclId,
    query_position: TextSize,
) -> bool {
    if query_position <= decl_id.position {
        return false;
    }

    db.get_reference_index()
        .first_local_reassignment(cache.get_file_id(), &decl_id)
        .is_some_and(|position| position < query_position)
}

fn try_infer_local_initializer_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl_id: LuaDeclId,
) -> Option<LuaType> {
    let (initializer_ret_idx, expr) = local_initializer_expr(db, decl_id)?;
    let initializer_is_call = matches!(&expr, LuaExpr::CallExpr(_));
    let init_type = match infer_expr(db, cache, expr).ok()? {
        LuaType::Variadic(variadic) => variadic
            .get_type(initializer_ret_idx)
            .cloned()
            .unwrap_or(LuaType::Nil),
        ty if initializer_ret_idx == 0 => ty,
        LuaType::Unknown if initializer_is_call => LuaType::Unknown,
        _ => LuaType::Nil,
    };

    (!init_type.is_never() && !init_type.is_nil()).then_some(init_type)
}

fn local_decl_type_cache_is_inferred(db: &DbIndex, decl_id: LuaDeclId) -> bool {
    db.get_type_index()
        .get_type_cache(&decl_id.into())
        .is_some_and(|type_cache| type_cache.is_infer())
}

fn is_gmod_dynamic_initializer(db: &DbIndex, decl_id: LuaDeclId) -> bool {
    let gmod = &db.get_file_emmyrc(decl_id.file_id).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return false;
    }

    matches!(
        local_initializer_expr(db, decl_id),
        Some((_, LuaExpr::CallExpr(_) | LuaExpr::IndexExpr(_)))
    )
}

fn infer_self(db: &DbIndex, cache: &mut LuaInferCache, name_expr: LuaNameExpr) -> InferResult {
    let var_ref_id = get_name_expr_var_ref_id(db, cache, &name_expr);
    let self_ref_id = match var_ref_id {
        Some(VarRefId::SelfRef(self_ref_id)) => Some(self_ref_id),
        // Receiver-id resolution can fail even when the receiver's type is
        // still derivable: `find_self_receiver_id` resolves the colon-method
        // prefix through semantic-decl lookup, which has no route for a
        // shapeless (bare `table`) intermediate link — e.g. after the settled
        // widening of a guarded `x.y = x.y or {}` bootstrap. The seed below
        // re-derives the receiver type through prefix inference, which does
        // resolve such chains, so fall back to it instead of erroring: an
        // error here silently empties `self.` member completions and hover.
        _ => None,
    };

    // Compute a region-aware base for the implicit `self` (the colon-method
    // receiver inferred at its own position). For reused locals reassigned per
    // region this yields the correct per-region class; for stable globals it
    // yields the same declared type the generic path would. We then run the
    // normal flow-narrowing pipeline on top of this base, so guards like
    // `if self == self.parent then ... end` still narrow correctly.
    //
    // The base is only used when concrete (Def/Ref/TableConst/Instance/...),
    // so generic `SelfInfer`/declared-parameter `self` still falls through to
    // the canonical `get_var_ref_type` resolution.
    let base_seed = infer_implicit_method_self_type(db, cache, &name_expr);
    let Some(self_ref_id) = self_ref_id else {
        return base_seed.ok_or(InferFailReason::None);
    };

    infer_expr_narrow_type_with_self_base(
        db,
        cache,
        LuaExpr::NameExpr(name_expr),
        VarRefId::SelfRef(self_ref_id),
        base_seed,
    )
}

/// Resolves the type of an implicit `self` inside a colon method by binding it
/// to the method's receiver (the colon-method prefix), so `self` always agrees
/// with the parent it is defined within — including reused locals reassigned to
/// distinct tables/classes per region.
///
/// Resolution order:
/// 1. Scoped authoring tables (ENT/SWEP/GM) resolve by their scoped class
///    metadata (one class per file).
/// 2. Otherwise infer the enclosing colon-method prefix expression *at its
///    position* (region-aware via flow + GMod table-literal class binding) and
///    use it when it yields a concrete receiver type.
///
/// Returns `None` for explicit (non-implicit) `self`, or when no concrete
/// receiver type can be derived, so callers fall back to the generic
/// declaration/member `SelfRef` path.
fn infer_implicit_method_self_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<LuaType> {
    let file_id = cache.get_file_id();
    let decl_tree = db.get_decl_index().get_decl_tree(&file_id)?;
    let self_decl = decl_tree.find_local_decl("self", name_expr.get_position())?;
    if !self_decl.is_implicit_self() {
        return None;
    }

    let func_stat = enclosing_func_stats(name_expr).next()?;
    let func_syntax_id = func_stat.get_syntax_id();

    // Cache the unified result (including a negative result) for subsequent
    // `self` references in the same method body. A result that consulted the
    // call-site gate is only reused under the same view.
    cache.watch_reuse();
    if let Some(cached) = cache.tracked_get(|cache| &mut cache.self_type_cache, &func_syntax_id) {
        cache.check_reuse(func_syntax_id, &cached, |fresh| {
            Some(infer_implicit_method_self_type_inner(db, fresh, name_expr))
        });
        return cached;
    }

    let frame = crate::db_index::derivation::open_frame();
    let result = infer_implicit_method_self_type_inner(db, cache, name_expr);
    cache.tracked_insert(
        |cache| &mut cache.self_type_cache,
        func_syntax_id,
        result.clone(),
        frame,
    );
    result
}

fn infer_implicit_method_self_type_inner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<LuaType> {
    let func_stat = enclosing_colon_func_stat(name_expr)?;
    if let Some(authoritative_type) = infer_authoritative_method_self_type(db, cache, &func_stat) {
        return Some(authoritative_type);
    }

    // A colon method selected as a raw table member can be invoked with an
    // explicit receiver (`callback(self, ...)`). Call-site analysis stores that
    // receiver in the synthetic slot immediately after the explicit params.
    if let Some(call_site_type) = infer_implicit_self_type_from_call_site(db, cache, name_expr) {
        return Some(call_site_type);
    }

    // General case: infer the enclosing colon-method prefix at its position.
    //    This is region-aware, so a reused local resolves `self` to the class
    //    of the table backing the current region.
    let prefix_type = infer_method_prefix_type(db, cache, &func_stat)?;
    if is_concrete_self_receiver_type(&prefix_type) {
        return Some(prefix_type);
    }
    if prefix_type.is_unknown()
        || TypeOps::Remove.apply(db, &prefix_type, &LuaType::Nil) == LuaType::Table
    {
        return Some(LuaType::Unknown);
    }
    None
}

fn infer_implicit_self_type_from_call_site(
    db: &DbIndex,
    cache: &LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<LuaType> {
    let file_id = cache.get_file_id();
    let closure = name_expr.ancestors::<LuaClosureExpr>().next()?;
    let signature_id = LuaSignatureId::from_closure(file_id, &closure);
    let signature = db.get_signature_index().get(&signature_id)?;
    if !signature.is_colon_define {
        return None;
    }
    if !cache.call_site_params_visible() {
        return None;
    }
    db.get_call_site_param_index()
        .get_inferred_param(&signature_id, signature.params.len())
        .filter(|typ| is_concrete_self_receiver_type(typ))
        .cloned()
}

pub(crate) fn infer_authoritative_method_self_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    func_stat: &LuaFuncStat,
) -> Option<LuaType> {
    let func_name = func_stat.get_func_name()?;
    let LuaVarExpr::IndexExpr(index_expr) = func_name else {
        return None;
    };
    if !index_expr.get_index_token()?.is_colon() {
        return None;
    }

    if let Some(LuaExpr::NameExpr(prefix_name_expr)) = index_expr.get_prefix_expr()
        && let Some(class_decl_id) =
            name_expr_resolves_to_scoped_authoring_table(db, cache.get_file_id(), &prefix_name_expr)
    {
        return Some(LuaType::Def(class_decl_id));
    }

    if let Some(context) =
        resolve_registered_vgui_method_context_for_func(db, cache.get_file_id(), func_stat)
    {
        return Some(LuaType::Def(LuaTypeDeclId::global(&context.panel_name)));
    }

    let prefix_type = infer_method_prefix_type(db, cache, func_stat)?;
    is_authoritative_self_receiver_type(&prefix_type).then_some(prefix_type)
}

pub(crate) fn is_authoritative_self_receiver_type(typ: &LuaType) -> bool {
    match typ {
        LuaType::Def(_) | LuaType::Ref(_) => true,
        LuaType::Instance(instance) => is_authoritative_self_receiver_type(instance.get_base()),
        _ => false,
    }
}

/// Returns true when `typ` is a concrete receiver type suitable to be used
/// directly as an implicit `self` type. Rejects unconstrained/unknown types so
/// the caller falls back to the generic `SelfRef` resolution path (preserving
/// generic `SelfInfer` and declared-parameter behavior).
pub(crate) fn is_concrete_self_receiver_type(typ: &LuaType) -> bool {
    match typ {
        LuaType::Def(_)
        | LuaType::Ref(_)
        | LuaType::TableConst(_)
        | LuaType::Instance(_)
        | LuaType::Object(_) => true,
        LuaType::Union(union) => union.types().any(is_concrete_self_receiver_type),
        _ => false,
    }
}

pub fn get_name_expr_var_ref_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<VarRefId> {
    let syntax_id = name_expr.get_syntax_id();
    if let Some(var_ref_id) =
        cache.tracked_get(|cache| &mut cache.expr_var_ref_id_cache, &syntax_id)
    {
        return var_ref_id;
    }

    let frame = crate::db_index::derivation::open_frame();
    let var_ref_id = name_expr_var_ref_id_uncached(db, cache, name_expr);
    cache.insert_expr_var_ref(syntax_id, var_ref_id.clone(), frame);
    var_ref_id
}

fn name_expr_var_ref_id_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<VarRefId> {
    let name_token = name_expr.get_name_token()?;
    let name = name_token.get_name_text();
    let var_ref_id = match name {
        "self" => {
            let self_ref_id = find_self_ref_id(db, cache, name_expr)?;
            VarRefId::SelfRef(self_ref_id)
        }
        _ => {
            let file_id = cache.get_file_id();
            let references_index = db.get_reference_index();
            let range = name_expr.get_range();
            if let Some(decl_id) = references_index
                .get_local_reference(&file_id)
                .and_then(|file_ref| file_ref.get_decl_id(&range))
            {
                VarRefId::VarRef(decl_id)
            } else if let Some(global_decl_id) =
                resolve_global_decl_id(db, cache, name, Some(name_expr))
            {
                VarRefId::VarRef(global_decl_id)
            } else {
                VarRefId::GlobalName(
                    crate::db_index::intern_smol_str(name),
                    name_expr.get_position(),
                )
            }
        }
    };
    Some(var_ref_id)
}

pub fn infer_param(db: &DbIndex, decl: &LuaDecl) -> InferResult {
    infer_param_inner(db, None, decl, true).map(|(typ, _)| typ)
}

/// What declares or contracts the param `decl`, leaving out what its callers pass.
fn infer_param_contract(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl: &LuaDecl,
) -> Option<LuaType> {
    infer_param_inner(db, Some(cache), decl, false)
        .ok()
        .map(|(typ, _)| typ)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ParamInferenceSource {
    Explicit,
    Concrete,
    Contextual,
    NameFallback,
}

impl ParamInferenceSource {
    pub(crate) fn is_weak(self) -> bool {
        matches!(self, Self::Contextual | Self::NameFallback)
    }
}

fn infer_param_inner(
    db: &DbIndex,
    mut cache: Option<&mut LuaInferCache>,
    decl: &LuaDecl,
    with_callers: bool,
) -> Result<(LuaType, ParamInferenceSource), InferFailReason> {
    let (param_idx, signature_id, member_id) = match &decl.extra {
        LuaDeclExtra::Param {
            idx,
            signature_id,
            owner_member_id: closure_owner_syntax_id,
        } => (
            *idx,
            *signature_id,
            closure_owner_syntax_id.as_deref().copied(),
        ),
        _ => unreachable!(),
    };

    if param_idx == 0
        && let Some(member_id) = member_id
        && let Some(cache) = cache.as_mut()
        && member_id.file_id == cache.get_file_id()
        && db
            .get_signature_index()
            .get(&signature_id)
            .is_some_and(|signature| {
                !signature.is_colon_define
                    && (signature.params_filled_from_slot
                        || signature.get_param_info_by_id(0).is_none())
            })
        && let Some(receiver) = metamethod_receiver_type(db, cache, member_id)
    {
        return Ok((receiver, ParamInferenceSource::Concrete));
    }

    let mut colon_define = false;
    if let Some(signature) = db.get_signature_index().get_declared(&signature_id) {
        colon_define = signature.is_colon_define;
        if let Some(param_info) = signature.get_param_info_by_id(param_idx) {
            let mut typ = param_info.type_ref.clone();
            if param_info.nullable && !typ.is_nullable() {
                typ = TypeOps::Union.apply(db, &typ, &LuaType::Nil);
            }

            typ = union_signature_overload_param_types(
                db,
                signature,
                typ,
                param_idx,
                colon_define,
                false,
            );

            if let Some(member_id) = member_id
                && let Some(sibling_type) = find_param_type_from_sibling_members(
                    db,
                    member_id,
                    param_idx,
                    colon_define,
                    false,
                    Some(&typ),
                )
            {
                typ = TypeOps::Union.apply(db, &typ, &sibling_type);
            }

            let source = if param_idx == 0 && signature.receiver_filled_from_slot {
                ParamInferenceSource::Contextual
            } else {
                ParamInferenceSource::Explicit
            };
            return Ok((typ, source));
        }
    }

    if let Some(current_member_id) = member_id {
        let member_decl_type = find_decl_member_type(db, current_member_id)?;
        let param_type = find_param_type_from_type(
            db,
            member_decl_type,
            param_idx,
            colon_define,
            decl.get_name() == "...",
        );
        if let Some(param_type) = param_type {
            return Ok((param_type, ParamInferenceSource::Concrete));
        }

        if let Some(param_type) = find_param_type_from_inherited_members(
            db,
            current_member_id,
            param_idx,
            colon_define,
            decl.get_name() == "...",
            decl.get_file_id(),
            decl.get_position(),
        ) {
            return Ok((param_type, ParamInferenceSource::Concrete));
        }

        if let Some(param_type) = find_param_type_from_sibling_members(
            db,
            current_member_id,
            param_idx,
            colon_define,
            decl.get_name() == "...",
            None,
        ) {
            return Ok((param_type, ParamInferenceSource::Concrete));
        }

        if let Some(cache) = cache.as_mut()
            && let Some(param_type) = find_param_type_from_contextual_member(
                db,
                cache,
                current_member_id,
                param_idx,
                colon_define,
                decl.get_name() == "self",
                decl.get_name() == "...",
            )
        {
            return Ok((param_type, ParamInferenceSource::Contextual));
        }

        if let Some(param_type) = find_param_type_from_outer_factory_member(
            db,
            current_member_id,
            param_idx,
            colon_define,
            decl.get_name() == "...",
        ) {
            return Ok((param_type, ParamInferenceSource::Concrete));
        }
    }

    if let Some(file_hint_type) = infer_param_type_from_file_hint(db, decl) {
        return Ok((file_hint_type, ParamInferenceSource::Explicit));
    }

    let local_callback = cache.as_mut().and_then(|cache| {
        infer_param_type_from_callback_slots(db, cache, decl, signature_id, param_idx)
    });
    if (!with_callers
        || cache
            .as_ref()
            .is_some_and(|cache| !cache.call_site_params_visible()))
        && let Some(typ) = local_callback
    {
        return Ok((typ, ParamInferenceSource::Concrete));
    }

    // The earlier callee/installer view must not read even the absent
    // callback fact: it is an output of that call-site analysis.
    let callback_type = if local_callback.is_none()
        && cache
            .as_ref()
            .is_none_or(|cache| cache.call_site_params_visible())
        && (with_callers || is_call_argument_closure(db, signature_id))
    {
        db.get_call_site_param_index()
            .callback_param(signature_id, param_idx)
    } else {
        None
    };

    // A closure passed as an argument holds what its callee passes it; any other
    // function's call-site facts are what its callers pass.
    if local_callback.is_none()
        && let Some(call_site_type) = db
            .get_call_site_param_index()
            .get_inferred_param(&signature_id, param_idx)
        && (with_callers || is_call_argument_closure(db, signature_id))
    {
        let source = db
            .get_call_site_param_index()
            .get_inferred_param_fact(&signature_id, param_idx)
            .map_or(ParamInferenceSource::Concrete, |fact| {
                let concrete_provenance = !fact.provenance().is_empty()
                    && fact.provenance().iter().all(|step| {
                        matches!(
                            step.event.kind,
                            crate::LuaInferenceProvenanceKind::ConcreteValue
                                | crate::LuaInferenceProvenanceKind::ExplicitAnnotation
                        )
                    });
                if fact.confidence() >= crate::LuaInferenceConfidence::Certain
                    || (concrete_provenance)
                {
                    ParamInferenceSource::Concrete
                } else {
                    ParamInferenceSource::Contextual
                }
            });
        let typ = callback_type.map_or_else(
            || call_site_type.clone(),
            |callback| TypeOps::Union.apply(db, call_site_type, callback),
        );
        return Ok((typ, source));
    }
    let callback_type = local_callback.as_ref().or(callback_type);
    // An inline registration closure has no independently declared direct calls.
    if !with_callers || callback_type.is_some() && is_call_argument_closure(db, signature_id) {
        return callback_type
            .cloned()
            .map(|typ| (typ, ParamInferenceSource::Concrete))
            .ok_or(InferFailReason::None);
    }

    // A named function may be both registered and called directly. A
    // registration adds an invocation contract; it cannot erase callers.
    let with_callback = |direct: LuaType| match callback_type {
        Some(callback) => TypeOps::Union.apply(db, &direct, callback),
        None => direct,
    };

    if let Some(cache) = cache.as_mut()
        && let Some(call_arg_type) =
            infer_param_type_from_call_sites(db, cache, decl, signature_id, param_idx)
    {
        return Ok((with_callback(call_arg_type), ParamInferenceSource::Concrete));
    }

    if cache
        .as_ref()
        .is_none_or(|cache| cache.call_site_params_visible())
        && let Some(typ) = db
            .get_call_site_param_index()
            .ordinary_param(signature_id, param_idx)
    {
        // Observed table literals provide useful members, but an unannotated
        // public parameter does not promise only the fields we have seen.
        let observed_table = matches!(typ, LuaType::TableConst(_))
            || matches!(typ, LuaType::Union(types) if types.types().any(|ty| matches!(ty, LuaType::TableConst(_))));
        let source = if observed_table {
            ParamInferenceSource::Contextual
        } else {
            ParamInferenceSource::Concrete
        };
        return Ok((with_callback(typ.clone()), source));
    }

    if let Some(typ) = callback_type {
        return Ok((typ.clone(), ParamInferenceSource::Concrete));
    }

    // A name is a guess for a param no evidence types, and call-site evidence
    // is only complete once the engine run has closed.
    if let Some(param_hint_type) =
        infer_param_type_from_gmod_name_hint(db, decl.get_file_id(), decl.get_name())
        && db.stage_rule_holds(crate::db_index::derivation::StageRule::FloorUnsettled)
    {
        if let Some(cache) = cache.as_mut()
            && let Some(arg_type) =
                infer_unread_local_call_site_args(db, cache, signature_id, param_idx)?
        {
            return Ok((arg_type, ParamInferenceSource::Contextual));
        }
        return Ok((param_hint_type, ParamInferenceSource::NameFallback));
    }

    Err(InferFailReason::UnResolveDeclType(decl.get_id()))
}

/// What the callback slots a local function is passed into declare for its
/// parameter `param_idx`: `concommand.Add("x", handler)` types `handler`'s
/// params as a closure written there is typed, without binding the
/// function's other callers to that contract.
fn infer_param_type_from_callback_slots(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl: &LuaDecl,
    signature_id: LuaSignatureId,
    param_idx: usize,
) -> Option<LuaType> {
    let file_id = signature_id.get_file_id();
    if decl.get_file_id() != file_id {
        return None;
    }
    let target_decl_id = db
        .get_signature_index()
        .local_func_decl_for(&signature_id)?;
    let decl_refs = db
        .get_reference_index()
        .get_local_reference(&file_id)?
        .get_decl_references(&target_decl_id)?;
    if decl_refs.mutable {
        return None;
    }
    let mut cells = decl_refs.cells.clone();
    cells.sort_by_key(|cell| cell.range.start());
    let mut inferred: Option<LuaType> = None;
    for cell in cells.iter().filter(|cell| !cell.is_write) {
        let Some(name_expr) = db
            .get_vfs()
            .syntax_tree_around(&file_id, cell.range)
            .and_then(|tree| {
                tree.get_red_root()
                    .covering_element(cell.range)
                    .ancestors()
                    .find_map(LuaNameExpr::cast)
            })
            .filter(|name_expr| name_expr.get_range() == cell.range)
        else {
            continue;
        };
        let Some(arg_list) = name_expr.get_parent::<glua_parser::LuaCallArgList>() else {
            continue;
        };
        let (Some(call_expr), Some(arg_idx)) = (
            arg_list.get_parent::<LuaCallExpr>(),
            arg_list
                .get_args()
                .position(|arg| arg.get_position() == name_expr.get_position()),
        ) else {
            continue;
        };
        let Ok(Some(contract)) = crate::compilation::analyzer::unresolve::callback_contract_for_arg(
            db,
            cache,
            &call_expr,
            arg_idx,
            signature_id,
            file_id,
        ) else {
            continue;
        };
        let Some(param_type) = contract
            .get_params()
            .get(param_idx)
            .and_then(|(_, typ)| typ.clone())
        else {
            continue;
        };
        inferred = Some(match inferred {
            Some(current) => TypeOps::Union.apply(db, &current, &param_type),
            None => param_type,
        });
    }
    inferred
}

fn infer_param_type_from_call_sites(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl: &LuaDecl,
    signature_id: LuaSignatureId,
    param_idx: usize,
) -> Option<LuaType> {
    if decl.get_file_id() != signature_id.get_file_id() {
        return None;
    }

    let target_decl_id = db
        .get_signature_index()
        .local_func_decl_for(&signature_id)?;
    let call_sites =
        local_function_call_sites(db, cache, signature_id.get_file_id(), target_decl_id);
    infer_param_type_from_local_call_sites_inner(
        db,
        cache,
        call_sites,
        param_idx,
        true,
        decl.get_name() == "...",
    )
}

/// The flow-narrowed type of `arg` when it stays within the nominal `baseline`
/// the callee's contract gives it: `None` when the baseline is not nominal or
/// the argument narrows to something the contract does not accept.
pub(crate) fn call_argument_flow_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    arg: &LuaExpr,
    baseline: &LuaType,
) -> Option<LuaType> {
    fn nominal(db: &DbIndex, typ: &LuaType) -> bool {
        match crate::get_real_type(db, typ).unwrap_or(typ) {
            LuaType::Ref(_) | LuaType::Def(_) => true,
            LuaType::Instance(instance) => nominal(db, instance.get_base()),
            LuaType::Union(union) => {
                union.types().all(|arm| arm.is_nil() || nominal(db, arm))
                    && union.types().any(|arm| nominal(db, arm))
            }
            _ => false,
        }
    }
    if !nominal(db, baseline) {
        return None;
    }
    let typ = infer_expr(db, cache, arg.clone()).ok()?;
    if !nominal(db, &typ) && !typ.is_nil() {
        return None;
    }
    crate::semantic::type_check::check_type_compact(db, baseline, &typ).ok()?;
    Some(typ)
}

fn infer_param_type_from_local_call_sites_inner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_sites: Vec<(FileId, LuaCallExpr)>,
    param_idx: usize,
    allow_param_args: bool,
    is_dots: bool,
) -> Option<LuaType> {
    let mut inferred_type: Option<LuaType> = None;
    let mut omitted = false;
    for (file_id, call_expr) in call_sites {
        let Some(args) = call_expr.get_args_list() else {
            continue;
        };
        let Some(arg) = args.get_args().nth(param_idx) else {
            if !is_dots
                && !omitted
                && (args
                    .token_by_kind(glua_parser::LuaTokenKind::TkRightParen)
                    .is_some()
                    || (param_idx > 0 && args.is_single_arg_no_parens()))
            {
                omitted = match args.get_args().last() {
                    Some(LuaExpr::CallExpr(_)) => false,
                    Some(LuaExpr::LiteralExpr(literal)) => !matches!(
                        literal.get_literal(),
                        Some(glua_parser::LuaLiteralToken::Dots(_))
                    ),
                    _ => true,
                };
            }
            continue;
        };
        if !can_call_arg_drive_local_param_inference(db, file_id, &arg, param_idx) {
            continue;
        }
        if !is_local_call_site_arg_shape_supported(&arg) {
            continue;
        }
        let arg_type = if is_global_pairs_for_range_var_arg(db, file_id, &arg) {
            let Ok(arg_type) = infer_expr(db, cache, arg) else {
                continue;
            };
            arg_type
        } else if let Some(decl) = param_arg_decl(db, file_id, &arg) {
            if !allow_param_args {
                continue;
            }
            // A param narrows its contract at the call; one only its callers type
            // forwards what they pass, never what their own params were passed.
            let contract = infer_param_contract(db, cache, decl);
            let narrowed = contract
                .as_ref()
                .and_then(|contract| call_argument_flow_type(db, cache, &arg, contract));
            let asserted = narrowed.or_else(|| {
                if contract.is_none() {
                    super::narrow::infer_asserted_argument_type(db, cache, arg.clone())
                } else {
                    None
                }
            });
            match asserted {
                Some(narrowed) => narrowed,
                None => {
                    let Some(forwarded) = infer_forwarded_param_arg_type(db, cache, decl) else {
                        continue;
                    };
                    if contract.is_some() {
                        forwarded
                    } else {
                        call_argument_flow_type(db, cache, &arg, &forwarded).unwrap_or(forwarded)
                    }
                }
            }
        } else {
            let Some(arg_type) = infer_supported_non_param_call_arg_type(db, cache, file_id, arg)
            else {
                continue;
            };
            arg_type
        };
        let arg_type = match &arg_type {
            // `f(...)` forwards the whole pack into the callee's `...`;
            // the param collects the value types the pack can hold, not
            // the pack marker itself.
            LuaType::Variadic(variadic) if is_dots => {
                let elements = variadic.element_types();
                if elements.is_empty() {
                    continue;
                }
                TypeOps::union_all(db, elements.into_iter().cloned().collect())
            }
            // An argument position holds a single value: the pack's first.
            LuaType::Variadic(variadic) => match variadic.get_type(0) {
                Some(first) => first.clone(),
                None => continue,
            },
            _ => arg_type,
        };
        if arg_type.is_unknown() || arg_type.is_never() {
            continue;
        }
        inferred_type = Some(match inferred_type {
            Some(current) => TypeOps::Union.apply(db, &current, &arg_type),
            None => arg_type,
        });
    }

    if omitted {
        inferred_type.map(|typ| TypeOps::Union.apply(db, &typ, &LuaType::Nil))
    } else {
        inferred_type
    }
}

fn infer_supported_non_param_call_arg_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    arg: LuaExpr,
) -> Option<LuaType> {
    match &arg {
        LuaExpr::LiteralExpr(_) => infer_expr(db, cache, arg).ok(),
        LuaExpr::CallExpr(call_expr) if is_zero_arg_call(call_expr) => {
            infer_expr(db, cache, arg).ok()
        }
        LuaExpr::NameExpr(name_expr) => {
            if let Some(declared) = declared_local_type(db, file_id, name_expr) {
                return Some(declared.clone());
            }
            let value_expr = supported_local_value_expr(db, file_id, name_expr)?;
            infer_expr(db, cache, value_expr).ok()
        }
        _ => None,
    }
}

/// The type the local `name_expr` names is declared to be of: by an annotation,
/// or by the numeric loop it counts.
fn declared_local_type<'a>(
    db: &'a DbIndex,
    file_id: FileId,
    name_expr: &LuaNameExpr,
) -> Option<&'a LuaType> {
    let decl_id = db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))?;
    db.get_type_index()
        .get_type_cache(&decl_id.into())
        .filter(|cache| cache.is_doc())
        .map(|cache| cache.as_type())
}

/// The value of the local `name_expr` names when local param inference reads
/// it from there: a literal or a zero-argument call.
fn supported_local_value_expr(
    db: &DbIndex,
    file_id: FileId,
    name_expr: &LuaNameExpr,
) -> Option<LuaExpr> {
    let decl_id = db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))?;
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    if !matches!(decl.extra, LuaDeclExtra::Local { .. }) {
        return None;
    }
    let value_syntax_id = decl.get_value_syntax_id()?;
    let root = db
        .get_vfs()
        .syntax_tree_around(&file_id, value_syntax_id.get_range())?
        .get_red_root();
    let value_expr = LuaExpr::cast(value_syntax_id.to_node_from_root(&root)?)?;
    match &value_expr {
        LuaExpr::LiteralExpr(_) => Some(value_expr),
        LuaExpr::CallExpr(call_expr) if is_zero_arg_call(call_expr) => Some(value_expr),
        _ => None,
    }
}

/// Whether local param inference reads `arg` itself rather than leaving it
/// to the fallback a parameter name hint consults.
fn is_local_call_site_arg_read(db: &DbIndex, file_id: FileId, arg: &LuaExpr) -> bool {
    match arg {
        LuaExpr::NameExpr(name_expr) => {
            param_arg_decl(db, file_id, arg).is_some()
                || is_global_pairs_for_range_var_arg(db, file_id, arg)
                || declared_local_type(db, file_id, name_expr).is_some()
                || supported_local_value_expr(db, file_id, name_expr).is_some()
        }
        _ => is_local_call_site_arg_shape_supported(arg),
    }
}

/// A parameter name hint is a guess for a parameter nothing else describes. Call
/// sites can pass argument shapes local param inference does not read (index
/// expressions, computed calls), and a guess must not outrank one, so read them
/// here rather than name the parameter from a table it never holds.
fn infer_unread_local_call_site_args(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature_id: LuaSignatureId,
    param_idx: usize,
) -> Result<Option<LuaType>, InferFailReason> {
    let Some(target_decl_id) = db.get_signature_index().local_func_decl_for(&signature_id) else {
        return Ok(None);
    };
    let unread_args =
        local_function_call_sites(db, cache, signature_id.get_file_id(), target_decl_id)
            .into_iter()
            .filter_map(|(file_id, call_expr)| {
                call_expr
                    .get_args_list()
                    .and_then(|args| args.get_args().nth(param_idx))
                    .filter(|arg| !is_local_call_site_arg_read(db, file_id, arg))
            });

    let mut inferred_type: Option<LuaType> = None;
    for arg in unread_args {
        let arg_type = match infer_expr(db, cache, arg) {
            Ok(arg_type) => arg_type,
            Err(reason) if reason.is_need_resolve() => return Err(reason),
            Err(_) => continue,
        };
        // An argument keeps only the first value of a multi-return call.
        let arg_type = match &arg_type {
            LuaType::Variadic(multi) => match multi.get_type(0) {
                Some(first) => first.clone(),
                None => continue,
            },
            _ => arg_type,
        };
        if arg_type.is_unknown() || arg_type.is_never() || arg_type.is_any() {
            continue;
        }
        inferred_type = Some(match inferred_type {
            Some(current) => TypeOps::Union.apply(db, &current, &arg_type),
            None => arg_type,
        });
    }

    Ok(inferred_type)
}

fn is_local_call_site_arg_shape_supported(arg: &LuaExpr) -> bool {
    match arg {
        LuaExpr::NameExpr(_) | LuaExpr::LiteralExpr(_) => true,
        LuaExpr::CallExpr(call_expr) => is_zero_arg_call(call_expr),
        _ => false,
    }
}

fn is_zero_arg_call(call_expr: &LuaCallExpr) -> bool {
    call_expr
        .get_args_list()
        .is_none_or(|args| args.get_args().next().is_none())
}

fn infer_forwarded_param_arg_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl: &LuaDecl,
) -> Option<LuaType> {
    let LuaDeclExtra::Param {
        idx, signature_id, ..
    } = decl.extra
    else {
        return None;
    };
    if decl.get_file_id() != signature_id.get_file_id() {
        return None;
    }
    let closure = signature_closure(db, signature_id)?;
    let name = closure.get_parent::<LuaLocalFuncStat>()?.get_local_name()?;
    let target = LuaDeclId::new(signature_id.get_file_id(), name.get_position());
    let calls = local_function_call_sites(db, cache, signature_id.get_file_id(), target);
    infer_param_type_from_local_call_sites_inner(
        db,
        cache,
        calls,
        idx,
        false,
        decl.get_name() == "...",
    )
}

/// The closure whose signature `signature_id` is.
pub(super) fn signature_closure(
    db: &DbIndex,
    signature_id: LuaSignatureId,
) -> Option<LuaClosureExpr> {
    let root = db
        .get_vfs()
        .syntax_tree_around(
            &signature_id.get_file_id(),
            TextRange::empty(signature_id.get_position()),
        )?
        .get_red_root();
    root.token_at_offset(signature_id.get_position())
        .right_biased()?
        .parent_ancestors()
        .filter_map(LuaClosureExpr::cast)
        .find(|closure| closure.get_position() == signature_id.get_position())
}

/// Whether the closure of `signature_id` is written as an argument of a call.
fn is_call_argument_closure(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    signature_closure(db, signature_id).is_some_and(|closure| {
        closure
            .get_parent::<glua_parser::LuaCallArgList>()
            .is_some()
    })
}

/// The calls of a local function in `file_id`, read out of the file's
/// references, which a call added or removed moves, and the top-level
/// statement of each.
fn local_function_call_sites(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    file_id: FileId,
    target_decl_id: LuaDeclId,
) -> Vec<(FileId, LuaCallExpr)> {
    let Some(file_refs) = db.get_reference_index().get_local_reference(&file_id) else {
        return Vec::new();
    };
    // Parameter inference asks for the same function's call sites once per
    // parameter index, and each miss walks the tree from the root for every
    // reference. Derive the set once and re-resolve the ids on later calls.
    let syntax_ids = match cache.local_function_call_sites_cache.get(&target_decl_id) {
        Some(cached) => cached.clone(),
        None => {
            let ids = Arc::new(find_local_function_call_sites(
                db,
                file_id,
                file_refs,
                target_decl_id,
            ));
            cache
                .local_function_call_sites_cache
                .insert(target_decl_id, ids.clone());
            ids
        }
    };

    syntax_ids
        .iter()
        .filter_map(|syntax_id| {
            let root = db
                .get_vfs()
                .syntax_tree_around(&file_id, syntax_id.get_range())?
                .get_red_root();
            let node = syntax_id.to_node_from_root(&root)?;
            Some((file_id, LuaCallExpr::cast(node)?))
        })
        .collect()
}

fn find_local_function_call_sites(
    db: &DbIndex,
    file_id: FileId,
    file_refs: &crate::FileReference,
    target_decl_id: LuaDeclId,
) -> Vec<LuaSyntaxId> {
    let Some(decl_refs) = file_refs.get_decl_references(&target_decl_id) else {
        return Vec::new();
    };

    let mut cells = decl_refs.cells.clone();
    cells.sort_by_key(|cell| cell.range.start());

    let element_at = |range| {
        let tree = db.get_vfs().syntax_tree_around(&file_id, range)?;
        Some(tree.get_red_root().covering_element(range))
    };
    // A function that never runs either is still typed by its callers.
    let in_dead_function = std::cell::LazyCell::new(|| {
        element_at(TextRange::empty(target_decl_id.position))
            .and_then(|name| name.parent())
            .is_some_and(|name| in_dead_code(&name))
    });
    let calls = cells
        .into_iter()
        .filter_map(|cell| {
            element_at(cell.range)?
                .ancestors()
                .find_map(LuaNameExpr::cast)
                .filter(|name_expr| name_expr.get_range() == cell.range)
        })
        .filter_map(|name_expr| name_expr.get_parent::<LuaCallExpr>())
        .filter(|call_expr| matches!(call_expr.get_prefix_expr(), Some(LuaExpr::NameExpr(_))))
        .filter(|call_expr| !in_dead_code(call_expr.syntax()) || *in_dead_function)
        .collect::<Vec<_>>();
    let flow = db.get_flow_index().get_flow_tree(&file_id);
    let reached = calls
        .iter()
        .filter(|call_expr| {
            let callee = call_expr.get_prefix_expr().map(|it| it.get_syntax_id());
            !flow
                .and_then(|flow| flow.get_flow_node(flow.get_flow_id(callee?)?))
                .is_some_and(|node| node.kind.is_unreachable())
        })
        .map(|call_expr| call_expr.get_syntax_id())
        .collect::<Vec<_>>();
    if reached.is_empty() {
        return calls.iter().map(|call| call.get_syntax_id()).collect();
    }
    reached
}

fn can_call_arg_drive_local_param_inference(
    db: &DbIndex,
    file_id: FileId,
    arg: &LuaExpr,
    target_param_idx: usize,
) -> bool {
    if is_for_range_var_arg(db, file_id, arg) {
        return is_global_pairs_for_range_var_arg(db, file_id, arg);
    }

    if is_mutable_local_name_arg(db, file_id, arg) {
        return param_arg_decl(db, file_id, arg).is_none()
            && matches!(arg, LuaExpr::NameExpr(name) if declared_local_type(db, file_id, name).is_some());
    }

    param_arg_decl(db, file_id, arg).is_none_or(
        |decl| matches!(decl.extra, LuaDeclExtra::Param { idx, .. } if idx == target_param_idx),
    )
}

fn is_mutable_local_name_arg(db: &DbIndex, file_id: FileId, arg: &LuaExpr) -> bool {
    let LuaExpr::NameExpr(name_expr) = arg else {
        return false;
    };
    let Some(file_refs) = db.get_reference_index().get_local_reference(&file_id) else {
        return false;
    };
    let Some(decl_id) = file_refs.get_decl_id(&name_expr.get_range()) else {
        return false;
    };
    file_refs
        .get_decl_references(&decl_id)
        .is_some_and(|decl_refs| decl_refs.mutable)
}

fn param_arg_decl<'a>(db: &'a DbIndex, file_id: FileId, arg: &LuaExpr) -> Option<&'a LuaDecl> {
    let LuaExpr::NameExpr(name_expr) = arg else {
        return None;
    };
    let decl_id = db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))?;
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    matches!(decl.extra, LuaDeclExtra::Param { .. }).then_some(decl)
}

fn is_for_range_var_arg(db: &DbIndex, file_id: FileId, arg: &LuaExpr) -> bool {
    let LuaExpr::NameExpr(name_expr) = arg else {
        return false;
    };
    let Some(decl_id) = db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))
    else {
        return false;
    };

    name_expr
        .syntax()
        .ancestors()
        .find_map(LuaForRangeStat::cast)
        .is_some_and(|for_range| {
            for_range
                .get_var_name_list()
                .any(|var_name| var_name.get_position() == decl_id.position)
        })
}

fn is_global_pairs_for_range_var_arg(db: &DbIndex, file_id: FileId, arg: &LuaExpr) -> bool {
    let LuaExpr::NameExpr(name_expr) = arg else {
        return false;
    };
    let Some(decl_id) = db
        .get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|refs| refs.get_decl_id(&name_expr.get_range()))
    else {
        return false;
    };

    name_expr
        .syntax()
        .ancestors()
        .find_map(LuaForRangeStat::cast)
        .is_some_and(|for_range| {
            let is_loop_var = for_range
                .get_var_name_list()
                .any(|var_name| var_name.get_position() == decl_id.position);
            is_loop_var && is_global_pairs_for_range(db, file_id, &for_range)
        })
}

fn is_global_pairs_for_range(db: &DbIndex, file_id: FileId, for_range: &LuaForRangeStat) -> bool {
    let Some(LuaExpr::CallExpr(call_expr)) = for_range.get_expr_list().next() else {
        return false;
    };
    let Some(LuaExpr::NameExpr(name_expr)) = call_expr.get_prefix_expr() else {
        return false;
    };
    if name_expr.get_name_text().as_deref() != Some("pairs") {
        return false;
    }

    db.get_reference_index()
        .get_local_reference(&file_id)
        .and_then(|file_ref| file_ref.get_decl_id(&name_expr.get_range()))
        .is_none()
}

fn find_param_type_from_sibling_members(
    db: &DbIndex,
    current_member_id: LuaMemberId,
    param_idx: usize,
    colon_define: bool,
    is_dots: bool,
    current_type: Option<&LuaType>,
) -> Option<LuaType> {
    if let Some(current_type) = current_type
        && !current_type.is_number()
    {
        return None;
    }

    let member_index = db.get_member_index();
    let owner = member_index.get_current_owner(&current_member_id)?;
    let key = member_index.get_member(&current_member_id)?.get_key();

    let mut final_type = None;
    for member in member_index.get_current_owner_members_for_key(owner, key) {
        if member.get_id() == current_member_id {
            continue;
        }

        let member_type = db
            .get_type_index()
            .get_type_cache(&member.get_id().into())?
            .as_type()
            .clone();
        let Some(param_type) =
            find_overload_param_type_from_type(db, member_type, param_idx, colon_define, is_dots)
        else {
            continue;
        };

        if is_dots && param_type.is_any() {
            return Some(param_type);
        }

        final_type = match final_type {
            Some(existing) => Some(TypeOps::Union.apply(db, &existing, &param_type)),
            None => Some(param_type),
        };
    }

    final_type
}

/// The parameter's type as declared by an inherited member, if any.
fn metamethod_receiver_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    member_id: LuaMemberId,
) -> Option<LuaType> {
    let member = db.get_member_index().get_member(&member_id)?;
    let LuaMemberKey::Name(name) = member.get_key() else {
        return None;
    };
    crate::LuaOperatorMetaMethod::from_metatable_name(name)?;
    let root = db
        .get_vfs()
        .syntax_tree_around(&member_id.file_id, member_id.get_syntax_id().get_range())?
        .get_red_root();
    let node = member_id.get_syntax_id().to_node_from_root(&root)?;
    if let Some(index_expr) = LuaIndexExpr::cast(node.clone()) {
        let prefix = index_expr.get_prefix_expr()?;
        if name.as_str() != "__call" {
            return infer_expr(db, cache, prefix).ok();
        }
        if let Some(LuaMemberOwner::Type(id)) = db.get_member_index().get_current_owner(&member_id)
        {
            return Some(LuaType::Ref(id.clone()));
        }
        let LuaExpr::NameExpr(name) = prefix else {
            return None;
        };
        let target = unique_named_metatable_target(db, member_id.file_id, &name)?;
        return infer_expr(db, cache, target).ok();
    }
    let literal = LuaTableField::cast(node)?.get_parent::<LuaTableExpr>()?;
    if let Some(target) = setmetatable_target_of_literal(db, member_id.file_id, &literal) {
        return infer_expr(db, cache, target).ok();
    }
    let table = crate::InFiled::new(member_id.file_id, literal.get_range());
    db.get_type_index().table_class(&table).cloned()
}

/// For a raw named __call definition, its owner table is not the first
/// argument. Only a unique attachment of the immutable local supplies one.
fn unique_named_metatable_target(
    db: &DbIndex,
    file_id: FileId,
    name: &LuaNameExpr,
) -> Option<LuaExpr> {
    let decl = db
        .get_reference_index()
        .get_local_reference(&file_id)?
        .get_decl_id(&name.get_range())?;
    let references = db
        .get_reference_index()
        .get_decl_references(&file_id, &decl)?;
    if references.is_written_after_declaration(decl.position) || references.cells.len() > 32 {
        return None;
    }
    let root = db.get_vfs().get_syntax_tree(&file_id)?.get_red_root();
    let mut attachment = None;
    for cell in references.cells.iter() {
        if cell.range.start() == decl.position {
            continue;
        }
        let use_ = root
            .covering_element(cell.range)
            .parent()
            .and_then(LuaNameExpr::cast)?;
        let parent = use_.syntax().parent()?;
        if LuaIndexExpr::can_cast(parent.kind().into()) {
            continue;
        }
        let call = parent.parent().and_then(LuaCallExpr::cast)?;
        if !is_bound_setmetatable_call(db, file_id, &call) {
            return None;
        }
        let mut args = call.get_args_list()?.get_args();
        let (Some(target), Some(meta), None) = (args.next(), args.next(), args.next()) else {
            return None;
        };
        if meta.syntax() != use_.syntax() || attachment.is_some() {
            return None;
        }
        attachment = Some(target);
    }
    attachment
}

/// `t` in `setmetatable(t, literal)` or `debug.setmetatable(t, literal)`.
pub(crate) fn setmetatable_target_of_literal(
    db: &DbIndex,
    file_id: FileId,
    literal: &LuaTableExpr,
) -> Option<LuaExpr> {
    let call = literal
        .syntax()
        .parent()
        .and_then(|args| args.parent())
        .and_then(LuaCallExpr::cast)?;
    if !is_bound_setmetatable_call(db, file_id, &call) {
        return None;
    }
    let mut args = call.get_args_list()?.get_args();
    let target = args.next()?;
    (args.next()?.syntax() == literal.syntax()).then_some(target)
}

fn find_param_type_from_inherited_members(
    db: &DbIndex,
    current_member_id: LuaMemberId,
    param_idx: usize,
    colon_define: bool,
    is_dots: bool,
    caller_file_id: FileId,
    caller_position: TextSize,
) -> Option<LuaType> {
    let member_index = db.get_member_index();
    let owner = member_index.get_current_owner(&current_member_id)?;
    let owner_id = owner.get_type_id()?;
    let key = member_index
        .get_member(&current_member_id)?
        .get_key()
        .clone();
    let caller_workspace_id = db.get_module_index().get_workspace_id(caller_file_id);
    let super_types = match caller_workspace_id {
        Some(workspace_id) => visible_super_types_in_workspace_for_file_at_offset(
            db,
            owner_id,
            workspace_id,
            caller_file_id,
            caller_position,
        ),
        None => db.get_type_index().get_super_types(owner_id),
    }?;

    for super_type in super_types {
        let member_infos = match caller_workspace_id {
            Some(workspace_id) => find_members_with_key_in_workspace_for_file_at_offset(
                db,
                &super_type,
                key.clone(),
                false,
                workspace_id,
                caller_file_id,
                caller_position,
            ),
            None => find_members_with_key(db, &super_type, key.clone(), false),
        };
        let Some(member_infos) = member_infos else {
            continue;
        };

        for member_info in member_infos {
            if let Some(param_type) =
                find_param_type_from_type(db, member_info.typ, param_idx, colon_define, is_dots)
            {
                return Some(param_type);
            }
        }
    }

    None
}

fn find_param_type_from_outer_factory_member(
    db: &DbIndex,
    member_id: LuaMemberId,
    param_idx: usize,
    colon_define: bool,
    is_dots: bool,
) -> Option<LuaType> {
    let root = db
        .get_vfs()
        .syntax_tree_around(&member_id.file_id, member_id.get_syntax_id().get_range())?
        .get_red_root();
    let current_node = member_id.get_syntax_id().to_node_from_root(&root)?;
    let outer_func = current_node
        .ancestors()
        .filter_map(LuaFuncStat::cast)
        .nth(1)?;
    if !outer_factory_returns_current_member_receiver(&current_node, &outer_func) {
        return None;
    }

    let outer_func_name = outer_func.get_func_name()?;
    let outer_name = outer_func_name.get_access_path()?;
    let member = db.get_member_index().get_member(&member_id)?;
    let member_key = member.get_key().clone();

    let owner_types = [
        LuaType::Ref(LuaTypeDeclId::global(&outer_name)),
        LuaType::Def(LuaTypeDeclId::global(&outer_name)),
        LuaType::Namespace(smol_str::SmolStr::new(&outer_name).into()),
    ];
    for owner_type in owner_types {
        let Some(member_infos) = find_members_with_key(db, &owner_type, member_key.clone(), true)
        else {
            continue;
        };

        let informative_types: Vec<_> = member_infos
            .into_iter()
            .filter(|info| info.feature.is_some_and(|feature| feature.is_meta_decl()))
            .filter_map(|info| {
                find_param_type_from_type(db, info.typ, param_idx, colon_define, is_dots)
            })
            .filter(|typ| {
                !is_broad_factory_param_type(typ) && is_structured_factory_param_type(typ)
            })
            .collect();
        if informative_types.is_empty() {
            continue;
        }

        return merge_factory_param_candidates(db, informative_types, is_dots);
    }

    None
}

fn merge_factory_param_candidates(
    db: &DbIndex,
    informative_types: Vec<LuaType>,
    is_dots: bool,
) -> Option<LuaType> {
    let mut final_type = None;
    for param_type in informative_types {
        if is_dots && param_type.is_any() {
            return Some(param_type);
        }

        final_type = match final_type {
            Some(existing) => Some(TypeOps::Union.apply(db, &existing, &param_type)),
            None => Some(param_type),
        };
    }

    final_type
}

fn is_broad_factory_param_type(typ: &LuaType) -> bool {
    typ.is_any() || typ.is_unknown() || typ.is_nil() || typ.is_table()
}

fn is_structured_factory_param_type(typ: &LuaType) -> bool {
    match typ {
        LuaType::Ref(_) | LuaType::Def(_) | LuaType::Object(_) | LuaType::TableGeneric(_) => true,
        LuaType::Union(union) => union.types().any(is_structured_factory_param_type),
        LuaType::Intersection(intersection) => intersection
            .get_types()
            .iter()
            .any(is_structured_factory_param_type),
        LuaType::TableOf(inner) => is_structured_factory_param_type(inner),
        LuaType::TypeGuard(inner) => is_structured_factory_param_type(inner),
        _ => false,
    }
}

fn outer_factory_returns_current_member_receiver(
    current_node: &rowan::SyntaxNode<glua_parser::LuaLanguage>,
    outer_func: &LuaFuncStat,
) -> bool {
    let Some(current_func) = current_node.ancestors().find_map(LuaFuncStat::cast) else {
        return false;
    };
    let Some(receiver_name) = member_receiver_name(&current_func) else {
        return false;
    };
    if !outer_factory_declares_direct_local(outer_func, receiver_name.as_str()) {
        return false;
    }

    outer_func
        .descendants::<LuaReturnStat>()
        .any(|return_stat| {
            let is_direct_outer_return = return_stat
                .syntax()
                .ancestors()
                .find_map(LuaFuncStat::cast)
                .is_some_and(|func| func.get_syntax_id() == outer_func.get_syntax_id());
            is_direct_outer_return
                && return_stat.get_expr_list().any(|expr| match expr {
                    LuaExpr::NameExpr(name_expr) => name_expr
                        .get_name_text()
                        .is_some_and(|name| name == receiver_name),
                    _ => false,
                })
        })
}

fn outer_factory_declares_direct_local(outer_func: &LuaFuncStat, receiver_name: &str) -> bool {
    outer_func.descendants::<LuaLocalStat>().any(|local_stat| {
        let is_direct_outer_local = local_stat
            .syntax()
            .ancestors()
            .find_map(LuaFuncStat::cast)
            .is_some_and(|func| func.get_syntax_id() == outer_func.get_syntax_id());
        is_direct_outer_local
            && local_stat
                .get_local_name_list()
                .any(|local_name| local_name.get_text() == receiver_name)
    })
}

fn member_receiver_name(func: &LuaFuncStat) -> Option<smol_str::SmolStr> {
    let LuaVarExpr::IndexExpr(index_expr) = func.get_func_name()? else {
        return None;
    };
    let LuaExpr::NameExpr(name_expr) = index_expr.get_prefix_expr()? else {
        return None;
    };
    name_expr.get_name_text()
}

fn find_overload_param_type_from_type(
    db: &DbIndex,
    source_type: LuaType,
    param_idx: usize,
    current_colon_define: bool,
    is_dots: bool,
) -> Option<LuaType> {
    match source_type {
        LuaType::Signature(signature_id) => {
            let signature = db.get_signature_index().get(&signature_id)?;
            find_signature_overload_param_type(
                db,
                signature,
                param_idx,
                current_colon_define,
                is_dots,
            )
        }
        LuaType::Union(union_types) => {
            let mut final_type = None;
            for ty in union_types.into_vec() {
                let Some(param_type) = find_overload_param_type_from_type(
                    db,
                    ty,
                    param_idx,
                    current_colon_define,
                    is_dots,
                ) else {
                    continue;
                };

                if is_dots && param_type.is_any() {
                    return Some(param_type);
                }

                final_type = match final_type {
                    Some(existing) => Some(TypeOps::Union.apply(db, &existing, &param_type)),
                    None => Some(param_type),
                };
            }
            final_type
        }
        _ => None,
    }
}

pub fn infer_param_with_cache(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl: &LuaDecl,
) -> InferResult {
    infer_param_entry(db, cache, decl).map(|(typ, _)| typ)
}

/// The type of the param `decl` and where it came from.
fn infer_param_entry(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl: &LuaDecl,
) -> Result<(LuaType, ParamInferenceSource), InferFailReason> {
    let decl_id = decl.get_id();
    if let Some(mark) = cache.param_in_progress.get(&decl_id) {
        crate::db_index::derivation::consult_cycle(*mark);
        return Err(cache.cut_recursion());
    }
    match cache.tracked_get(|cache| &mut cache.param_type_cache, &decl_id) {
        Some(CacheEntry::Cache(entry)) => return Ok(entry),
        Some(CacheEntry::Error(reason)) => return Err(InferFailReason::clone(&reason)),
        Some(CacheEntry::Ready) | None => {}
    }

    let frame = crate::db_index::derivation::open_frame();
    cache
        .param_in_progress
        .insert(decl_id, crate::db_index::derivation::scope_mark());
    let result = infer_param_inner(db, Some(cache), decl, true);
    cache.param_in_progress.remove(&decl_id);
    let provenance = cache.close_frame(frame);
    match &result {
        Ok(entry) => {
            cache
                .param_type_cache
                .insert(decl_id, CacheEntry::Cache(entry.clone()), provenance);
        }
        Err(reason) if provenance.is_ok() || cache.get_config().analysis_phase.is_diagnostics() => {
            cache
                .param_type_cache
                .insert(decl_id, CacheEntry::error(reason.clone()), provenance);
        }
        Err(_) => cache.param_type_cache.remove(&decl_id),
    }
    result
}

pub(crate) fn infer_param_is_weak(db: &DbIndex, cache: &mut LuaInferCache, decl: &LuaDecl) -> bool {
    infer_param_source(db, cache, decl).is_some_and(ParamInferenceSource::is_weak)
}

/// Where the type of the param `decl` came from, when it has one.
pub(crate) fn infer_param_source(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    decl: &LuaDecl,
) -> Option<ParamInferenceSource> {
    infer_param_entry(db, cache, decl)
        .ok()
        .map(|(_, source)| source)
}

fn direct_table_field_from_member_id(
    root: &LuaChunk,
    member_id: LuaMemberId,
) -> Option<LuaTableField> {
    // Reconstruct the exact table field by syntax id instead of scanning every table field.
    member_id
        .get_syntax_id()
        .to_node_from_root(root.syntax())
        .and_then(LuaTableField::cast)
}

fn find_param_type_from_contextual_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    member_id: LuaMemberId,
    param_idx: usize,
    colon_define: bool,
    is_self_param: bool,
    is_dots: bool,
) -> Option<LuaType> {
    let syntax_id = member_id.get_syntax_id();
    if !LuaTableField::can_cast(syntax_id.get_kind()) {
        return None;
    }
    let root = db
        .get_vfs()
        .syntax_tree_at_statement(&member_id.file_id, syntax_id.get_range())?
        .get_chunk_node();
    let table_field = direct_table_field_from_member_id(&root, member_id)?;
    let field_type = infer_table_field_value_should_be(db, cache, table_field.clone()).ok()?;
    find_param_type_from_type(db, field_type, param_idx, colon_define, is_dots).or_else(|| {
        if param_idx != 0 || colon_define || is_dots || !is_self_param {
            return None;
        }

        let parent_table = table_field.get_parent::<LuaTableExpr>()?;
        let parent_type = infer_table_should_be(db, cache, parent_table).ok()?;
        if is_vgui_panel_context_type(db, &parent_type) {
            Some(parent_type)
        } else {
            None
        }
    })
}

fn is_vgui_panel_context_type(db: &DbIndex, typ: &LuaType) -> bool {
    match typ {
        LuaType::Def(type_id) | LuaType::Ref(type_id) => type_decl_is_vgui_panel(db, type_id, 0),
        _ => false,
    }
}

pub(crate) fn type_decl_is_vgui_panel(db: &DbIndex, type_id: &LuaTypeDeclId, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }

    if type_id.get_name() == "Panel" {
        return true;
    }

    if db
        .get_type_index()
        .get_type_decl(type_id)
        .is_some_and(|decl| decl.is_auto_generated())
    {
        return true;
    }

    db.get_type_index()
        .get_super_types_iter(type_id)
        .is_some_and(|mut super_types| {
            super_types.any(|super_type| match super_type {
                LuaType::Def(super_id) | LuaType::Ref(super_id) => {
                    type_decl_is_vgui_panel(db, super_id, depth + 1)
                }
                _ => false,
            })
        })
}

/// The type the config of `file_id`, the file declaring the parameter, names
/// for `param_name`.
fn infer_param_type_from_gmod_name_hint(
    db: &DbIndex,
    file_id: FileId,
    param_name: &str,
) -> Option<LuaType> {
    let hints = &db.get_file_emmyrc(file_id).gmod.file_param_defaults;
    if hints.is_empty() {
        return None;
    }

    let lowercase_name = param_name.to_ascii_lowercase();
    let hint = hints
        .get(param_name)
        .or_else(|| hints.get(&lowercase_name))?
        .trim();
    if hint.is_empty() {
        return None;
    }

    resolve_type_text(db, hint)
}

fn infer_param_type_from_file_hint(db: &DbIndex, decl: &LuaDecl) -> Option<LuaType> {
    let target_name = decl.get_name().to_ascii_lowercase();
    let type_text = db
        .get_gmod_infer_index()
        .get_file_param_type_text(&decl.get_file_id(), &target_name)?;
    resolve_type_text(db, type_text)
}

pub(crate) fn resolve_type_text(db: &DbIndex, hint: &str) -> Option<LuaType> {
    let normalized_hint = hint.trim();
    let (type_name, nullable) = if let Some(name) = normalized_hint.strip_suffix('?') {
        (name.trim(), true)
    } else {
        (normalized_hint, false)
    };

    if type_name.is_empty() {
        return None;
    }

    let mut resolved_type = match type_name {
        "any" => LuaType::Any,
        "unknown" => LuaType::Unknown,
        "string" => LuaType::String,
        "number" => LuaType::Number,
        "integer" => LuaType::Integer,
        "boolean" => LuaType::Boolean,
        "table" => LuaType::Table,
        "function" => LuaType::Function,
        "thread" => LuaType::Thread,
        "userdata" => LuaType::Userdata,
        "nil" => LuaType::Nil,
        _ => {
            let type_decl_id = LuaTypeDeclId::global(type_name);
            db.get_type_index().get_type_decl(&type_decl_id)?;
            LuaType::Ref(type_decl_id)
        }
    };

    if nullable && !resolved_type.is_nullable() {
        resolved_type = TypeOps::Union.apply(db, &resolved_type, &LuaType::Nil);
    }

    Some(resolved_type)
}

pub fn find_decl_member_type(db: &DbIndex, member_id: LuaMemberId) -> InferResult {
    let item = db
        .get_member_index()
        .get_member_item_by_member_id(member_id)
        .ok_or(InferFailReason::None)?;
    item.resolve_type(db)
}

fn adjust_param_idx(
    param_idx: usize,
    current_colon_define: bool,
    decl_colon_defined: bool,
) -> usize {
    let mut adjusted_idx = param_idx;
    match (current_colon_define, decl_colon_defined) {
        (true, false) => {
            adjusted_idx += 1;
        }
        (false, true) => adjusted_idx = adjusted_idx.saturating_sub(1),
        _ => {}
    }
    adjusted_idx
}

/// `any` for a `...` over a contract position that is not itself a `...`.
fn check_dots_param_types(
    params: &[(String, Option<LuaType>)],
    param_idx: usize,
) -> Option<LuaType> {
    params
        .get(param_idx)
        .is_some_and(|(name, _)| name != "...")
        .then_some(LuaType::Any)
}

/// Whether the declared signature takes a `...` where argument `param_idx` goes.
fn signature_slot_is_dots(signature: &LuaSignature, param_idx: usize) -> bool {
    signature
        .params
        .get(param_idx)
        .or_else(|| signature.params.last())
        .is_some_and(|name| name == "...")
}

fn union_signature_overload_param_types(
    db: &DbIndex,
    signature: &LuaSignature,
    mut final_type: LuaType,
    param_idx: usize,
    current_colon_define: bool,
    is_dots: bool,
) -> LuaType {
    if let Some(overload_type) =
        find_signature_overload_param_type(db, signature, param_idx, current_colon_define, is_dots)
    {
        final_type = TypeOps::Union.apply(db, &final_type, &overload_type);
    }

    final_type
}

fn find_signature_overload_param_type(
    db: &DbIndex,
    signature: &LuaSignature,
    param_idx: usize,
    current_colon_define: bool,
    is_dots: bool,
) -> Option<LuaType> {
    let mut final_type = None;
    for overload in signature.overloads() {
        let adjusted_idx =
            adjust_param_idx(param_idx, current_colon_define, overload.is_colon_define());

        let Some((_, cur_type)) = overload.get_params().get(adjusted_idx) else {
            continue;
        };

        if is_dots
            && let Some(any_type) = check_dots_param_types(overload.get_params(), adjusted_idx)
        {
            return Some(any_type);
        }

        if let Some(typ) = cur_type {
            final_type = match final_type {
                Some(existing) => Some(TypeOps::Union.apply(db, &existing, typ)),
                None => Some(typ.clone()),
            };
        }
    }

    final_type
}

fn find_param_type_from_type(
    db: &DbIndex,
    source_type: LuaType,
    param_idx: usize,
    current_colon_define: bool,
    is_dots: bool,
) -> Option<LuaType> {
    match source_type {
        LuaType::Signature(signature_id) => {
            let signature = db.get_signature_index().get_declared(&signature_id)?;
            let adjusted_idx =
                adjust_param_idx(param_idx, current_colon_define, signature.is_colon_define);

            match signature.get_param_info_by_id(adjusted_idx) {
                Some(_) if is_dots && !signature_slot_is_dots(signature, adjusted_idx) => {
                    Some(LuaType::Any)
                }
                Some(param_info) => {
                    let mut typ = param_info.type_ref.clone();
                    if param_info.nullable && !typ.is_nullable() {
                        typ = TypeOps::Union.apply(db, &typ, &LuaType::Nil);
                    }
                    Some(union_signature_overload_param_types(
                        db,
                        signature,
                        typ,
                        param_idx,
                        current_colon_define,
                        is_dots,
                    ))
                }
                None => {
                    if !signature.param_docs.is_empty() {
                        return None;
                    }

                    let mut final_type = None;
                    for overload in signature.overloads() {
                        let adjusted_idx = adjust_param_idx(
                            param_idx,
                            current_colon_define,
                            overload.is_colon_define(),
                        );

                        let cur_type =
                            if let Some((_, typ)) = overload.get_params().get(adjusted_idx) {
                                typ.clone()
                            } else {
                                return None;
                            };

                        if is_dots
                            && let Some(any_type) =
                                check_dots_param_types(overload.get_params(), adjusted_idx)
                        {
                            return Some(any_type);
                        }

                        if let Some(typ) = cur_type {
                            final_type = match final_type {
                                Some(existing) => Some(TypeOps::Union.apply(db, &existing, &typ)),
                                None => Some(typ.clone()),
                            };
                        }
                    }
                    final_type
                }
            }
        }
        LuaType::DocFunction(f) => {
            let adjusted_idx =
                adjust_param_idx(param_idx, current_colon_define, f.is_colon_define());
            if let Some((_, typ)) = f.get_params().get(adjusted_idx) {
                let cur_type = typ.clone();
                if is_dots
                    && let Some(any_type) = check_dots_param_types(f.get_params(), adjusted_idx)
                {
                    return Some(any_type);
                }
                cur_type
            } else {
                None
            }
        }
        LuaType::Union(_) => {
            find_param_type_from_union(db, source_type, param_idx, current_colon_define, is_dots)
        }
        _ => None,
    }
}

fn find_param_type_from_union(
    db: &DbIndex,
    source_type: LuaType,
    param_idx: usize,
    origin_colon_define: bool,
    is_dots: bool,
) -> Option<LuaType> {
    match source_type {
        LuaType::Signature(signature_id) => {
            let signature = db.get_signature_index().get(&signature_id)?;
            if !signature.param_docs.is_empty() {
                let adjusted_idx =
                    adjust_param_idx(param_idx, origin_colon_define, signature.is_colon_define);
                if is_dots
                    && signature.get_param_info_by_id(adjusted_idx).is_some()
                    && !signature_slot_is_dots(signature, adjusted_idx)
                {
                    return Some(LuaType::Any);
                }
                return if let Some(param_info) = signature.get_param_info_by_id(adjusted_idx) {
                    let mut typ = param_info.type_ref.clone();
                    if param_info.nullable && !typ.is_nullable() {
                        typ = TypeOps::Union.apply(db, &typ, &LuaType::Nil);
                    }
                    Some(union_signature_overload_param_types(
                        db,
                        signature,
                        typ,
                        param_idx,
                        origin_colon_define,
                        is_dots,
                    ))
                } else {
                    None
                };
            }
            let mut final_type = None;
            for overload in signature.overloads() {
                let adjusted_idx =
                    adjust_param_idx(param_idx, origin_colon_define, overload.is_colon_define());

                let cur_type = if let Some((_, typ)) = overload.get_params().get(adjusted_idx) {
                    typ.clone()
                } else {
                    return None;
                };

                if is_dots
                    && let Some(any_type) =
                        check_dots_param_types(overload.get_params(), adjusted_idx)
                {
                    return Some(any_type);
                }

                if let Some(typ) = cur_type {
                    final_type = match final_type {
                        Some(existing) => Some(TypeOps::Union.apply(db, &existing, &typ)),
                        None => Some(typ.clone()),
                    };
                }
            }
            final_type
        }
        LuaType::DocFunction(f) => {
            let adjusted_idx =
                adjust_param_idx(param_idx, origin_colon_define, f.is_colon_define());
            let cur_type = if let Some((_, typ)) = f.get_params().get(adjusted_idx) {
                typ.clone()
            } else {
                return None;
            };

            if is_dots && let Some(any_type) = check_dots_param_types(f.get_params(), adjusted_idx)
            {
                return Some(any_type);
            }

            cur_type
        }
        LuaType::Union(union_types) => {
            let mut final_type = None;
            for ty in union_types.into_vec() {
                if let Some(ty) = find_param_type_from_union(
                    db,
                    ty.clone(),
                    param_idx,
                    origin_colon_define,
                    is_dots,
                ) {
                    if is_dots && ty.is_any() {
                        return Some(ty);
                    }
                    final_type = match final_type {
                        Some(existing) => Some(TypeOps::Union.apply(db, &existing, &ty)),
                        None => Some(ty),
                    };
                }
            }
            final_type
        }
        _ => None,
    }
}

/// `local x = foo` runs before any `function foo` / `foo = ...` statement
/// that appears later in the same file, so those declarations cannot be the
/// value it captures. Without this, the classic wrapper idiom (`local orig
/// = foo` + `function foo(...) return orig(...) end`) binds `orig` to the
/// wrapper itself, making it self-recursive and collapsing its return type.
fn reads_global_declared_later_in_file(
    db: &DbIndex,
    file_id: FileId,
    name_expr: &LuaNameExpr,
    name: &str,
) -> bool {
    if name_expr.get_parent::<LuaLocalStat>().is_none() {
        return false;
    }
    if name_expr
        .syntax()
        .ancestors()
        .any(|ancestor| LuaClosureExpr::can_cast(ancestor.kind().into()))
    {
        return false;
    }

    let position = name_expr.get_position();
    db.get_global_index()
        .get_global_decl_ids(name)
        .is_some_and(|decl_ids| {
            decl_ids
                .iter()
                .any(|id| id.file_id == file_id && id.position > position)
        })
}

pub fn infer_global_type(
    db: &DbIndex,
    current_file_id: Option<FileId>,
    call_offset: Option<TextSize>,
    name: &str,
) -> InferResult {
    infer_global_type_impl(db, current_file_id, call_offset, name, false)
}

/// [`infer_global_type`] for a read in the cache's file. Outside a legacy
/// module it takes the offset only for the states that run there.
pub(crate) fn infer_global_type_cached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_offset: Option<TextSize>,
    name: &str,
) -> InferResult {
    let file_id = cache.get_file_id();
    if call_offset.is_some_and(|offset| {
        db.get_module_index()
            .get_legacy_module_env_at(file_id, offset)
            .is_some()
    }) {
        return infer_global_type(db, Some(file_id), call_offset, name);
    }
    let states = call_offset
        .filter(|_| db.get_emmyrc().gmod.enabled)
        .map(|offset| {
            db.get_gmod_infer_index()
                .get_state_mask_at_offset(&file_id, offset)
        });
    let cache_key = (smol_str::SmolStr::new(name), states);
    if let Some(cached) = cache.tracked_get(|cache| &mut cache.global_type_cache, &cache_key) {
        return cached;
    }
    let frame = crate::db_index::derivation::open_frame();
    let result = infer_global_type(db, Some(file_id), call_offset, name);
    cache.tracked_insert(
        |cache| &mut cache.global_type_cache,
        cache_key,
        result.clone(),
        frame,
    );
    result
}

fn record_missing_global_read(db: &DbIndex, name: &str) {
    let owner = LuaMemberOwner::GlobalPath(crate::GlobalId::new(name));
    let key = LuaMemberKey::name(name);
    crate::semantic::member::record_member_slot_read(db, &owner, &key);
}

fn infer_global_type_impl(
    db: &DbIndex,
    current_file_id: Option<FileId>,
    call_offset: Option<TextSize>,
    name: &str,
    skip_later_decls_in_current_file: bool,
) -> InferResult {
    if db.get_emmyrc().gmod.enabled && name == "NULL" {
        let null_decl_id = LuaTypeDeclId::global("NULL");
        if db.get_type_index().get_type_decl(&null_decl_id).is_some() {
            return Ok(LuaType::Ref(null_decl_id));
        }
    }

    if let Some(module_decl_type) =
        infer_legacy_module_local_type(db, current_file_id, call_offset, name)
    {
        return Ok(module_decl_type);
    }

    // A name matching a legacy module path resolves to that module's namespace,
    // even if a synthetic global decl exists for it (we add one so goto-def
    // jumps to the `module(...)` call site). Member access like `tc.foo` then
    // routes through the namespace as expected.
    if has_legacy_module_namespace_for_file(db, current_file_id, name) {
        return Ok(LuaType::Namespace(smol_str::SmolStr::new(name).into()));
    }

    let module_index = db.get_module_index();
    let global_index = db.get_global_index();
    let priority_tiers = if let Some(current_workspace_id) =
        current_file_id.and_then(|file_id| module_index.get_workspace_id(file_id))
    {
        match global_index.get_global_decl_id_priority_tiers(
            name,
            module_index,
            current_workspace_id,
        ) {
            Some(tiers) => tiers,
            None => {
                record_missing_global_read(db, name);
                return Err(InferFailReason::None);
            }
        }
    } else {
        vec![match global_index.get_global_decl_ids(name).cloned() {
            Some(decls) => (0, decls),
            None => {
                record_missing_global_read(db, name);
                return Err(InferFailReason::None);
            }
        }]
    };

    if priority_tiers.is_empty() {
        record_missing_global_read(db, name);
        return Err(InferFailReason::None);
    }

    // Drop declarations that the reference cannot have seen yet (see
    // `reads_global_declared_later_in_file`). If nothing is left, no earlier
    // declaration exists at all and the normal resolution stands.
    let mut priority_tiers = priority_tiers;
    if skip_later_decls_in_current_file
        && let Some((file_id, offset)) = current_file_id.zip(call_offset)
    {
        let filtered: Vec<_> = priority_tiers
            .iter()
            .filter_map(|(priority, decl_ids)| {
                let decl_ids: Vec<_> = decl_ids
                    .iter()
                    .copied()
                    .filter(|id| !(id.file_id == file_id && id.position > offset))
                    .collect();
                (!decl_ids.is_empty()).then_some((*priority, decl_ids))
            })
            .collect();
        if !filtered.is_empty() {
            priority_tiers = filtered;
        }
    }

    // A top-priority global can exist before its type cache is resolved while
    // analyzing assignments such as `x = x`. It must not hide lower-priority
    // declarations that describe the value being read.
    let call_state_mask = if db.get_emmyrc().gmod.enabled {
        current_file_id
            .zip(call_offset)
            .map(|(file_id, call_offset)| {
                db.get_gmod_infer_index()
                    .get_state_mask_at_offset(&file_id, call_offset)
            })
    } else {
        None
    };

    let mut last_resolve_reason = InferFailReason::None;
    let mut saw_compatible_tier = false;
    let mut fallback_best_tier = None;
    let mut nil_fallback_type = None;
    let len = priority_tiers.len();
    for i in 0..len {
        let (_, decl_ids) = &priority_tiers[i];
        let decl_ids = if let Some(call_state_mask) = call_state_mask {
            let selected_decl_ids = select_realm_compatible_decl_ids_for_global_infer_tier(
                db,
                call_state_mask,
                decl_ids,
            );
            if selected_decl_ids.is_empty() {
                if fallback_best_tier.is_none() {
                    fallback_best_tier = Some(decl_ids.clone());
                }
                continue;
            }

            selected_decl_ids
        } else {
            decl_ids.clone()
        };
        if decl_ids.is_empty() {
            continue;
        }
        saw_compatible_tier = true;
        match infer_global_type_from_decl_ids(db, decl_ids) {
            Ok(typ) if typ.is_nil() => {
                nil_fallback_type.get_or_insert(typ);
                continue;
            }
            Ok(typ) => {
                if matches!(typ, LuaType::TableConst(_)) {
                    for (_, next_decl_ids) in priority_tiers.iter().skip(i + 1) {
                        let next_decl_ids = if let Some(call_state_mask) = call_state_mask {
                            select_realm_compatible_decl_ids_for_global_infer_tier(
                                db,
                                call_state_mask,
                                next_decl_ids,
                            )
                        } else {
                            next_decl_ids.clone()
                        };
                        if next_decl_ids.is_empty() {
                            continue;
                        }
                        if let Ok(next_typ) = infer_global_type_from_decl_ids(db, next_decl_ids) {
                            if matches!(next_typ, LuaType::Ref(_) | LuaType::Def(_)) {
                                return Ok(next_typ);
                            }
                        }
                    }
                }
                return Ok(typ);
            }
            Err(reason) if can_fall_through_global_tier(&reason) => last_resolve_reason = reason,
            Err(reason) => return Err(reason),
        }
    }

    if !saw_compatible_tier && let Some(decl_ids) = fallback_best_tier {
        match infer_global_type_from_decl_ids(db, decl_ids) {
            Ok(typ) if typ.is_nil() => {
                nil_fallback_type.get_or_insert(typ);
            }
            Ok(typ) => return Ok(typ),
            Err(reason) => last_resolve_reason = reason,
        }
    }

    if let Some(typ) = nil_fallback_type {
        return Ok(typ);
    }

    Err(last_resolve_reason)
}

fn can_fall_through_global_tier(reason: &InferFailReason) -> bool {
    matches!(
        reason,
        InferFailReason::UnResolveDeclType(_)
            | InferFailReason::UnResolveTypeDecl(_)
            | InferFailReason::UnResolveMemberType(_)
    )
}

fn infer_global_type_from_decl_ids(db: &DbIndex, decl_ids: Vec<LuaDeclId>) -> InferResult {
    if decl_ids.is_empty() {
        return Err(InferFailReason::None);
    }

    if decl_ids.len() == 1 {
        let id = decl_ids[0];
        let typ = match db.get_type_index().get_type_cache(&id.into()) {
            Some(type_cache) => type_cache.as_type().clone(),
            None => return Err(InferFailReason::UnResolveDeclType(id)),
        };
        return if typ.contain_tpl() {
            // This decl is located in a generic function,
            // and is type contains references to generic variables
            // of this function.
            Ok(LuaType::Unknown)
        } else {
            Ok(typ)
        };
    }

    // Within a tier the order *is* the answer: `def_or_ref_type` keeps the
    // first declaration that names one and the table merge folds in the rest
    // in order. The tiers keep the global index's canonical order; the
    // standard library's declarations go first.
    let mut sorted_decl_ids = decl_ids;
    sorted_decl_ids.sort_by_key(|decl_id| !db.get_module_index().is_std(&decl_id.file_id));

    // A global's type is the merge of every declaration of it, so a declaration
    // whose type cache is missing is a writer this merge cannot see. Answering
    // anyway makes the result depend on how far the batch has run rather than on
    // the source: `remove_index` clears the batch's caches up front, so which
    // declarations are visible is decided by batch composition. Every branch
    // below is affected — the callable union loses an arm, `def_or_ref_type` and
    // the table merge pick a different winner, and `saw_nil` cannot know whether
    // the absent declaration was nil.
    //
    // Defer instead, until the run skips untyped writers: from then on the
    // merge is of the declarations that carry a type, and with none it reads as
    // a global nothing declares yet. Each declaration landing only adds to it.
    // The last missing one names the failure, and those before it do not affect
    // it, so they are not consulted.
    let mut decl_type_caches = Vec::with_capacity(sorted_decl_ids.len());
    let mut misses_decl_type = false;
    for decl_id in sorted_decl_ids.into_iter().rev() {
        let type_cache = db.get_type_index().get_type_cache(&decl_id.into());
        if type_cache.is_none() && !misses_decl_type {
            misses_decl_type = true;
            if !db.stage_rule_holds(crate::db_index::derivation::StageRule::SkipUntypedWriters) {
                return Err(InferFailReason::UnResolveDeclType(decl_id));
            }
        }
        decl_type_caches.extend(type_cache);
    }
    if decl_type_caches.is_empty() {
        return Err(InferFailReason::None);
    }

    let mut callable_type: Option<LuaType> = None;
    let mut def_or_ref_type: Option<LuaType> = None;
    let mut table_types = Vec::new();
    let mut saw_nil = false;
    let mut saw_unhandled_non_nil = false;
    for type_cache in decl_type_caches.into_iter().rev() {
        let typ = type_cache.as_type();

        if typ.contain_tpl() {
            // This decl is located in a generic function,
            // and is type contains references to generic variables
            // of this function.
            continue;
        }

        if typ.is_nil() {
            saw_nil = true;
            continue;
        }

        if matches!(typ, LuaType::Signature(_) | LuaType::DocFunction(_)) || typ.is_function() {
            callable_type = Some(match callable_type {
                Some(existing) => TypeOps::Union.apply(db, &existing, typ),
                None => typ.clone(),
            });
            continue;
        }

        if (typ.is_def() || typ.is_ref() || matches!(typ, LuaType::Instance(_)))
            && def_or_ref_type.is_none()
        {
            def_or_ref_type = Some(typ.clone());
            continue;
        }

        if collect_global_table_merge_candidates(typ, &mut table_types) {
            continue;
        }

        // The type was resolved but did not match any collection
        // branch (e.g. Integer, String, Boolean). Mark it so the
        // all-nil fallback below does not fire incorrectly.
        saw_unhandled_non_nil = true;
    }

    if let Some(callable_type) = callable_type {
        return Ok(callable_type);
    }

    if let Some(def_or_ref_type) = def_or_ref_type {
        return Ok(def_or_ref_type);
    }

    if !table_types.is_empty() {
        return Ok(merge_open_table_types(db, table_types));
    }

    if saw_nil && !saw_unhandled_non_nil {
        // Every resolved, non-template decl in this tier was nil. Return
        // Ok(Nil) so the caller can use it as a nil_fallback_type and still
        // consult lower-priority tiers (e.g. a library DocType annotation).
        return Ok(LuaType::Nil);
    }

    Err(InferFailReason::None)
}

fn collect_global_table_merge_candidates(typ: &LuaType, table_types: &mut Vec<LuaType>) -> bool {
    match typ {
        LuaType::Object(_) => {
            table_types.push(typ.clone());
            true
        }
        LuaType::Union(union) => {
            let mut nested = Vec::new();
            if union
                .types()
                .all(|typ| collect_global_table_merge_candidates(typ, &mut nested))
            {
                table_types.extend(nested);
                true
            } else {
                false
            }
        }
        _ if typ.is_table() => {
            table_types.push(typ.clone());
            true
        }
        _ => false,
    }
}

fn infer_legacy_module_local_type(
    db: &DbIndex,
    current_file_id: Option<FileId>,
    call_offset: Option<TextSize>,
    name: &str,
) -> Option<LuaType> {
    let file_id = current_file_id?;
    let position = call_offset?;
    let module_env = db
        .get_module_index()
        .get_legacy_module_env_at(file_id, position)?;

    let decl_tree = db.get_decl_index().get_decl_tree(&file_id)?;
    if let Some(decl) = decl_tree
        .find_local_decl(name, position)
        .filter(|decl| {
            decl.is_module_scoped()
                && decl.get_module_path() == Some(module_env.module_path.as_str())
        })
        .or_else(|| {
            decl_tree.find_module_scoped_decl_anywhere(
                name,
                &module_env.module_path,
                module_env.activation_position,
            )
        })
    {
        return db
            .get_type_index()
            .get_type_cache(&decl.get_id().into())
            .map(|cache| cache.as_type().clone());
    }

    // Cross-file member search: module-scoped decls in other files are stored under
    // the GlobalPath member index, not the global index
    let owner = LuaMemberOwner::GlobalPath(crate::GlobalId::new(&module_env.module_path));
    let member_key = LuaMemberKey::name(name);
    if let Some(member_item) = db.get_member_index().get_member_item(&owner, &member_key) {
        if let Ok(ty) = member_item.resolve_type_with_realm(db, &file_id) {
            return Some(ty);
        }
        // For module-scoped function/value decls, the type cache is stored under
        // LuaTypeOwner::Decl (keyed by position), not LuaTypeOwner::Member.
        // The member's syntax_id start position matches the decl's position, so
        // we can reconstruct the LuaDeclId and look up the type from there.
        for member_id in member_item.get_member_ids() {
            let decl_id = LuaDeclId::new(member_id.file_id, member_id.get_position());
            if let Some(type_cache) = db.get_type_index().get_type_cache(&decl_id.into()) {
                return Some(type_cache.as_type().clone());
            }
        }
    }

    None
}

fn infer_legacy_module_implicit_type(
    db: &DbIndex,
    file_id: FileId,
    position: TextSize,
    name: &str,
) -> Option<LuaType> {
    let module_env = db
        .get_module_index()
        .get_legacy_module_env_at(file_id, position)?;
    match name {
        "_M" => Some(LuaType::Namespace(
            smol_str::SmolStr::new(&module_env.module_path).into(),
        )),
        "_NAME" => Some(LuaType::StringConst(
            smol_str::SmolStr::new(&module_env.module_path).into(),
        )),
        "_PACKAGE" => Some(LuaType::StringConst(
            smol_str::SmolStr::new(module_env.package_name()).into(),
        )),
        _ => None,
    }
}

fn has_legacy_module_namespace(db: &DbIndex, name: &str) -> bool {
    db.get_module_index().has_legacy_module_namespace(name)
}

fn has_legacy_module_namespace_for_file(db: &DbIndex, file_id: Option<FileId>, name: &str) -> bool {
    file_id.is_some_and(|file_id| {
        db.get_module_index()
            .has_legacy_module_namespace_for_file(file_id, name)
    }) || file_id.is_none() && has_legacy_module_namespace(db, name)
}

fn select_realm_compatible_decl_ids_for_global_infer_tier(
    db: &DbIndex,
    call_state_mask: GmodStateMask,
    decl_ids: &[LuaDeclId],
) -> Vec<LuaDeclId> {
    let infer_index = db.get_gmod_infer_index();
    decl_ids
        .iter()
        .copied()
        .filter(|decl_id| {
            let decl_state_mask =
                infer_index.get_state_mask_at_offset(&decl_id.file_id, decl_id.position);
            call_state_mask.is_compatible_with(decl_state_mask)
        })
        .collect()
}

/// Resolves the full `self` reference identity for a `self` name expression.
///
/// Returns a [`SelfRefId`] carrying:
/// - `self_decl_id`: the (implicit or explicit) `self` declaration — unique per
///   method body, used as the flow-cache / `VarRefId` identity.
/// - `receiver`: the colon-method prefix owner used for base/member lookup.
///
/// For an explicit (shadowing) `self` local/param, the receiver is the `self`
/// decl itself, so it behaves like an ordinary local.
pub fn find_self_ref_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<SelfRefId> {
    let file_id = cache.get_file_id();
    let tree = db.get_decl_index().get_decl_tree(&file_id)?;

    let self_decl = tree.find_local_decl("self", name_expr.get_position())?;
    let self_decl_id = self_decl.get_id();
    if !self_decl.is_implicit_self() {
        return Some(SelfRefId {
            self_decl_id,
            receiver: LuaDeclOrMemberId::Decl(self_decl_id),
        });
    }

    let receiver = find_self_receiver_id(db, cache, &self_decl, name_expr)?;
    Some(SelfRefId {
        self_decl_id,
        receiver,
    })
}

/// Resolves the receiver owner (colon-method prefix) for an implicit `self`.
///
/// A prefix no declaration backs, such as an undefined global, leaves the `self`
/// decl as its own receiver.
fn find_self_receiver_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    self_decl: &LuaDecl,
    name_expr: &LuaNameExpr,
) -> Option<LuaDeclOrMemberId> {
    let file_id = cache.get_file_id();
    let tree = db.get_decl_index().get_decl_tree(&file_id)?;

    let root = name_expr.get_root();
    let syntax_id = self_decl.get_syntax_id();
    let index_token = syntax_id.to_token_from_root(&root)?;
    let index_expr = LuaIndexExpr::cast(index_token.parent()?)?;
    let prefix_expr = index_expr.get_prefix_expr()?;

    match prefix_expr {
        LuaExpr::NameExpr(prefix_name) => {
            let name = prefix_name.get_name_text()?;
            let decl = tree.find_local_decl(&name, prefix_name.get_position());
            if let Some(decl) = decl {
                return Some(LuaDeclOrMemberId::Decl(decl.get_id()));
            }

            if name_expr_resolves_to_scoped_authoring_table(db, file_id, &prefix_name).is_some() {
                return Some(LuaDeclOrMemberId::Decl(self_decl.get_id()));
            }

            let global_decl_id = resolve_global_decl_id(db, cache, &name, Some(&prefix_name));
            Some(LuaDeclOrMemberId::Decl(
                global_decl_id.unwrap_or_else(|| self_decl.get_id()),
            ))
        }
        LuaExpr::IndexExpr(prefix_index) => {
            let semantic_id = infer_node_semantic_decl(
                db,
                cache,
                prefix_index.syntax().clone(),
                SemanticDeclLevel::NoTrace,
            )?;

            match semantic_id {
                LuaSemanticDeclId::Member(member_id) => Some(LuaDeclOrMemberId::Member(member_id)),
                LuaSemanticDeclId::LuaDecl(decl_id) => Some(LuaDeclOrMemberId::Decl(decl_id)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Returns true if the type contains an unresolved `SelfInfer`.
pub(crate) fn contains_self_infer(typ: &LuaType) -> bool {
    match typ {
        LuaType::SelfInfer => true,
        LuaType::TableOf(inner) => contains_self_infer(inner),
        LuaType::Union(u) => u.types().any(contains_self_infer),
        _ => false,
    }
}

/// Replaces `SelfInfer` with the given self type.
fn resolve_self_infer(typ: &LuaType, self_type: &LuaType) -> LuaType {
    match typ {
        LuaType::SelfInfer => self_type.clone(),
        LuaType::TableOf(inner) => LuaType::TableOf(Box::new(resolve_self_infer(inner, self_type))),
        LuaType::Union(u) => {
            let types: Vec<_> = u
                .types()
                .map(|t| resolve_self_infer(t, self_type))
                .collect();
            LuaType::Union(crate::LuaUnionType::from_vec(types).into())
        }
        _ => typ.clone(),
    }
}

/// Infers the self type from the enclosing method (colon function).
/// For `function ENT:Update() ... end`, this returns the type of `ENT`.
pub(crate) fn infer_enclosing_self_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<LuaType> {
    let func_stat = enclosing_colon_func_stat(name_expr)?;
    if let Some(authoritative_type) = infer_authoritative_method_self_type(db, cache, &func_stat) {
        return Some(authoritative_type);
    }

    infer_method_prefix_type(db, cache, &func_stat)
}

/// The function statements whose `self` the name `name_expr` may be, innermost
/// first. The `self` in the name of `function self.button:DoClick()` is the
/// outer method's; the one of `function self:DoClick()` is the same in both.
pub(crate) fn enclosing_func_stats(
    name_expr: &LuaNameExpr,
) -> impl Iterator<Item = LuaFuncStat> + '_ {
    let range = name_expr.get_range();
    name_expr
        .ancestors::<LuaFuncStat>()
        .filter(move |func_stat| {
            !func_stat
                .get_func_name()
                .and_then(|name| match name {
                    LuaVarExpr::IndexExpr(name) => name.get_prefix_expr(),
                    LuaVarExpr::NameExpr(_) => None,
                })
                .is_some_and(|receiver| {
                    receiver.get_range() != range && receiver.get_range().contains_range(range)
                })
        })
}

fn enclosing_colon_func_stat(name_expr: &LuaNameExpr) -> Option<LuaFuncStat> {
    enclosing_func_stats(name_expr).find(|func_stat| {
        matches!(
            func_stat.get_func_name(),
            Some(LuaVarExpr::IndexExpr(index_expr))
                if index_expr
                    .get_index_token()
                    .is_some_and(|token| token.is_colon())
        )
    })
}

fn infer_method_prefix_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    func_stat: &LuaFuncStat,
) -> Option<LuaType> {
    let LuaVarExpr::IndexExpr(index_expr) = func_stat.get_func_name()? else {
        return None;
    };
    if !index_expr
        .get_index_token()
        .is_some_and(|token| token.is_colon())
    {
        return None;
    }
    infer_expr(db, cache, index_expr.get_prefix_expr()?).ok()
}

#[cfg(test)]
mod test {
    use super::{
        direct_table_field_from_member_id, find_param_type_from_contextual_member,
        find_self_ref_id, infer_global_type, infer_name_expr,
    };
    use crate::{
        Emmyrc, FileId, LuaInferCache, LuaMemberId, LuaSignatureId, LuaType, VirtualWorkspace,
    };
    use glua_parser::{
        LuaAstNode, LuaAstToken, LuaClosureExpr, LuaExpr, LuaIndexKey, LuaLocalName, LuaNameExpr,
        LuaParamName, LuaTableExpr, LuaTableField,
    };
    use googletest::prelude::*;

    fn find_table_field(root: &glua_parser::LuaChunk, field_name: &str) -> LuaTableField {
        root.descendants::<LuaTableField>()
            .find(|field| {
                matches!(
                    field.get_field_key(),
                    Some(LuaIndexKey::Name(name)) if name.get_name_text() == field_name
                )
            })
            .expect("expected table field")
    }

    fn find_param_type_by_name(
        ws: &VirtualWorkspace,
        file_id: crate::FileId,
        name: &str,
    ) -> LuaType {
        find_param_types_by_name(ws, file_id, name)
            .into_iter()
            .next()
            .expect("expected semantic info for param")
    }

    fn find_param_types_by_name(
        ws: &VirtualWorkspace,
        file_id: crate::FileId,
        name: &str,
    ) -> Vec<LuaType> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model must exist");
        semantic_model
            .get_root()
            .descendants::<LuaParamName>()
            .filter(|param_name| {
                param_name
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == name)
            })
            .filter_map(|param_name| {
                let token = param_name.get_name_token()?;
                semantic_model
                    .get_semantic_info(token.syntax().clone().into())
                    .map(|info| info.display_typ().clone())
            })
            .collect()
    }

    fn find_first_closure_signature_id(
        ws: &VirtualWorkspace,
        file_id: crate::FileId,
    ) -> LuaSignatureId {
        find_closure_signature_ids(ws, file_id)
            .into_iter()
            .next()
            .expect("expected closure")
    }

    #[test]
    fn merged_global_table_falls_back_to_the_reader_realm() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let file_ids = ws.def_files(vec![
            (
                "lua/autorun/client/dispatch_writer.lua",
                "areas = { client = true }",
            ),
            (
                "lua/autorun/server/dispatch_writer.lua",
                "areas = { server = true }",
            ),
            (
                "lua/autorun/client/dispatch_reader.lua",
                "local AllAreas = areas",
            ),
        ]);
        let file_id = |suffix: &str| {
            file_ids
                .iter()
                .copied()
                .find(|file_id| {
                    ws.analysis
                        .compilation
                        .get_db()
                        .get_vfs()
                        .get_file_path(file_id)
                        .is_some_and(|path| path.ends_with(suffix))
                })
                .expect("fixture file")
        };
        let client_file_id = file_id("lua/autorun/client/dispatch_writer.lua");
        let reader_file_id = file_id("lua/autorun/client/dispatch_reader.lua");
        let model = ws
            .analysis
            .compilation
            .get_semantic_model(reader_file_id)
            .expect("reader semantic model");
        let areas = model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|expr| expr.get_name_text().as_deref() == Some("areas"))
            .expect("areas read");
        let mut cache = LuaInferCache::new(reader_file_id, Default::default());

        let direct = infer_global_type(
            model.get_db(),
            Some(reader_file_id),
            Some(areas.get_position()),
            "areas",
        )
        .expect("positional global type");
        assert!(
            matches!(&direct, LuaType::TableConst(table) if table.file_id == client_file_id),
            "expected positional lookup to return the client table, got {direct:?}"
        );

        match infer_name_expr(model.get_db(), &mut cache, areas).expect("areas type") {
            LuaType::TableConst(table) => assert_eq!(table.file_id, client_file_id),
            other => panic!("expected the client table, got {other:?}"),
        }
    }

    fn find_closure_signature_ids(
        ws: &VirtualWorkspace,
        file_id: crate::FileId,
    ) -> Vec<LuaSignatureId> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model must exist");
        semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .map(|closure| LuaSignatureId::from_closure(file_id, &closure))
            .collect()
    }

    #[gtest]
    fn test_infer_self_populates_name_var_ref_cache() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local PANEL = {}

            function PANEL:Init()
                local value = self
            end
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model must exist");
        let self_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|expr| expr.get_name_text().as_deref() == Some("self"))
            .expect("expected self name expr");
        let syntax_id = self_expr.get_syntax_id();

        let db = ws.analysis.compilation.get_db();
        let mut cache = LuaInferCache::new(file_id, Default::default());

        expect_that!(
            cache.expr_var_ref_id_cache.peek(&syntax_id).is_some(),
            eq(false)
        );
        expect_that!(infer_name_expr(db, &mut cache, self_expr).is_ok(), eq(true));
        expect_that!(
            cache.expr_var_ref_id_cache.peek(&syntax_id).is_some(),
            eq(true)
        );

        Ok(())
    }

    /// The bootstrap fixture both `self` tests use: `cityrp.configuration`
    /// comes from a shapeless bootstrap link, and `self` is used inside a
    /// function on its `ranks` member.
    fn def_bootstrap_fixture(ws: &mut VirtualWorkspace) -> FileId {
        ws.def_file(
            "gamemode/shared.lua",
            r#"
cityrp = cityrp or {}

---@return table
function cityrp.bootstrap() end

cityrp.configuration = cityrp.bootstrap()
"#,
        );
        ws.def_file(
            "gamemode/core/sh_configuration.lua",
            r#"
cityrp.configuration.ranks = {
    owner = { level = 5 },
    remap = { admin = "mod" },
}

function cityrp.configuration.ranks:Get(rank)
    return self.remap
end
"#,
        )
    }

    #[gtest]
    fn test_infer_self_falls_back_to_seed_when_receiver_id_resolution_is_shapeless() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let config_id = def_bootstrap_fixture(&mut ws);

        // The intermediate link `cityrp.configuration` is shapeless (bare
        // `table`), so semantic-decl receiver resolution cannot see through it
        // and no receiver id is derived. Prefix inference through the member
        // index still resolves the chain, so `self` must fall back to the seed
        // instead of degrading to `Unknown` (which empties `self.` completion).
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(config_id)
            .expect("semantic model must exist");
        let self_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|expr| expr.get_name_text().as_deref() == Some("self"))
            .expect("expected self name expr");
        let db = ws.analysis.compilation.get_db();
        let mut cache = LuaInferCache::new(config_id, Default::default());
        let self_type =
            infer_name_expr(db, &mut cache, self_expr).expect("self inference should succeed");

        let LuaType::TableConst(in_file) = self_type else {
            panic!("expected self to resolve to the ranks table literal, got {self_type:?}");
        };
        expect_that!(in_file.file_id, eq(config_id));

        Ok(())
    }

    #[gtest]
    fn test_self_receiver_id_resolves_through_shapeless_bootstrap_link() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let config_id = def_bootstrap_fixture(&mut ws);

        // The bootstrap link `cityrp.configuration` resolves to an empty
        // literal, so the prefix-type member lookup misses. The global-path
        // fallback must still resolve the chain's declaration, so `self`'s
        // receiver id resolves to the `ranks` member instead of failing.
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(config_id)
            .expect("semantic model must exist");
        let self_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|expr| expr.get_name_text().as_deref() == Some("self"))
            .expect("expected self name expr");
        let db = ws.analysis.compilation.get_db();
        let mut cache = LuaInferCache::new(config_id, Default::default());
        let self_ref_id =
            find_self_ref_id(db, &mut cache, &self_expr).expect("receiver id should resolve");
        expect_that!(
            matches!(
                self_ref_id.receiver,
                crate::db_index::LuaDeclOrMemberId::Member(_)
            ),
            eq(true)
        );

        Ok(())
    }

    #[gtest]
    fn test_contextual_member_param_type_inference_still_resolves_table_field_context() -> Result<()>
    {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class HandlerSpec
            ---@field handle fun(value: string)

            ---@type HandlerSpec
            local handlers = {
                handle = function(value) end,
            }
            "#,
        );

        let inferred_type = find_param_type_by_name(&ws, file_id, "value");

        assert!(ws.check_type(&inferred_type, &LuaType::String));

        Ok(())
    }

    #[gtest]
    fn test_direct_table_field_lookup_returns_none_for_non_table_field_member_id() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local value = 1
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model must exist");
        let root = semantic_model.get_root();
        let local_name = root
            .descendants::<LuaLocalName>()
            .find(|name| {
                name.get_name_token()
                    .is_some_and(|token| token.get_name_text() == "value")
            })
            .expect("expected local name");
        let member_id = LuaMemberId::new(local_name.get_syntax_id(), file_id);

        let direct = direct_table_field_from_member_id(&root, member_id);
        let scan = root
            .descendants::<LuaTableField>()
            .find(|field| field.get_syntax_id() == member_id.get_syntax_id());

        assert!(direct.is_none());
        assert!(scan.is_none());

        Ok(())
    }

    #[gtest]
    fn test_contextual_member_self_param_uses_same_vgui_parent_table() -> Result<()> {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();

        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        let file_id = ws.def(
            r#"
            local PANEL = {
                Init = function(self) end,
            }

            vgui.Register("MyPanel", PANEL, "Panel")
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model must exist");
        let root = semantic_model.get_root();
        let table_field = find_table_field(&root, "Init");
        let member_id = LuaMemberId::new(table_field.get_syntax_id(), file_id);
        let parent_table = table_field
            .get_parent::<LuaTableExpr>()
            .expect("expected parent table");

        let mut parent_cache = LuaInferCache::new(file_id, Default::default());
        let parent_type = super::infer_table_should_be(db, &mut parent_cache, parent_table)
            .expect("expected inferred parent table type");

        let mut contextual_cache = LuaInferCache::new(file_id, Default::default());
        let contextual_self_type = find_param_type_from_contextual_member(
            db,
            &mut contextual_cache,
            member_id,
            0,
            false,
            true,
            false,
        )
        .expect("expected inferred contextual self type");

        assert_eq!(contextual_self_type, parent_type);

        Ok(())
    }

    #[gtest]
    fn test_local_function_call_site_param_inference_still_resolves() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local function takes_value(value)
                return value
            end

            takes_value("hello")
            "#,
        );

        let inferred_type = find_param_type_by_name(&ws, file_id, "value");

        assert!(ws.check_type(&inferred_type, &LuaType::String));

        Ok(())
    }

    #[gtest]
    fn test_call_site_param_inference_uses_same_file_signature_when_names_collide() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .file_param_defaults
            .insert("veh".to_string(), "DefaultVehicle".to_string());
        ws.update_emmyrc(emmyrc);

        let file_ids = ws.def_files(vec![
            (
                "file_a.lua",
                r#"
                function Handle(veh)
                    local snapshot_a = veh
                    return snapshot_a
                end

                Handle("sedan")
                "#,
            ),
            (
                "file_b.lua",
                r#"
                function Handle(veh)
                    local snapshot_b = veh
                    return snapshot_b
                end

                Handle(123)
                "#,
            ),
        ]);

        let file_a_signature = find_first_closure_signature_id(&ws, file_ids[0]);
        let file_b_signature = find_first_closure_signature_id(&ws, file_ids[1]);
        let (file_a_param, file_b_param) = {
            let db = ws.analysis.compilation.get_db();
            (
                db.get_call_site_param_index()
                    .get_inferred_param(&file_a_signature, 0)
                    .cloned()
                    .expect("expected call-site evidence for file_a"),
                db.get_call_site_param_index()
                    .get_inferred_param(&file_b_signature, 0)
                    .cloned()
                    .expect("expected call-site evidence for file_b"),
            )
        };

        assert!(ws.check_type(&file_a_param, &LuaType::String));
        assert!(
            matches!(file_b_param, LuaType::Integer | LuaType::IntegerConst(_)),
            "expected integer evidence for file_b, got {file_b_param:?}"
        );

        Ok(())
    }

    #[gtest]
    fn test_call_site_param_inference_uses_visible_signature_before_redefinition() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .file_param_defaults
            .insert("veh".to_string(), "DefaultVehicle".to_string());
        ws.update_emmyrc(emmyrc);

        let file_id = ws.def(
            r#"
            function Handle(veh)
                local snapshot_a = veh
                return snapshot_a
            end

            Handle("sedan")

            function Handle(veh)
                local snapshot_b = veh
                return snapshot_b
            end

            Handle(123)
            "#,
        );

        let signatures = find_closure_signature_ids(&ws, file_id);
        assert_that!(signatures.len(), eq(2));

        let (first_param, second_param) = {
            let db = ws.analysis.compilation.get_db();
            (
                db.get_call_site_param_index()
                    .get_inferred_param(&signatures[0], 0)
                    .cloned()
                    .expect("expected call-site evidence for first Handle"),
                db.get_call_site_param_index()
                    .get_inferred_param(&signatures[1], 0)
                    .cloned()
                    .expect("expected call-site evidence for second Handle"),
            )
        };

        assert!(ws.check_type(&first_param, &LuaType::String));
        assert!(ws.check_type(&second_param, &LuaType::Integer));

        Ok(())
    }

    #[gtest]
    fn test_non_local_closure_signature_does_not_bind_local_function_decl() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local callback = function(value)
                return value
            end
            "#,
        );

        let signature_id = find_first_closure_signature_id(&ws, file_id);
        let db = ws.analysis.compilation.get_db();

        assert_eq!(
            db.get_signature_index().local_func_decl_for(&signature_id),
            None
        );

        Ok(())
    }

    #[gtest]
    fn test_local_function_signature_mapping_updates_after_reparse() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let uri = ws.virtual_url_generator.new_uri("reparse.lua");
        let file_id = ws
            .analysis
            .update_file_by_uri(
                &uri,
                Some(
                    r#"
                    local function first(value)
                        return value
                    end
                    "#
                    .to_string(),
                ),
            )
            .map(|(id, _)| id)
            .expect("file id must be present");

        let initial_signature_id = find_first_closure_signature_id(&ws, file_id);
        let initial_decl_id = ws
            .analysis
            .compilation
            .get_db()
            .get_signature_index()
            .local_func_decl_for(&initial_signature_id)
            .expect("expected initial local function decl mapping");

        ws.analysis
            .update_file_by_uri(
                &uri,
                Some(
                    r#"
                -- shift signature position to verify stale map cleanup
                local function replacement(value)
                    return value
                end
                "#
                    .to_string(),
                ),
            )
            .map(|(id, _)| id);

        let updated_signature_id = find_first_closure_signature_id(&ws, file_id);
        let db = ws.analysis.compilation.get_db();
        let updated_decl_id = db
            .get_signature_index()
            .local_func_decl_for(&updated_signature_id)
            .expect("expected updated local function decl mapping");

        assert_eq!(
            db.get_signature_index()
                .local_func_decl_for(&initial_signature_id),
            None
        );
        assert_ne!(initial_decl_id, updated_decl_id);

        Ok(())
    }

    #[gtest]
    fn test_adjacent_local_functions_keep_distinct_decl_bindings() -> Result<()> {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local function first(value)
                return value
            end

            local function second(value)
                return value
            end

            first("text")
            second(123)
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let root = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("expected syntax tree")
            .get_red_root();
        let signature_ids = root
            .descendants()
            .filter_map(LuaClosureExpr::cast)
            .map(|closure| LuaSignatureId::from_closure(file_id, &closure))
            .collect::<Vec<_>>();

        assert_eq!(signature_ids.len(), 2);
        let first_decl_id = db
            .get_signature_index()
            .local_func_decl_for(&signature_ids[0])
            .expect("expected first local func decl");
        let second_decl_id = db
            .get_signature_index()
            .local_func_decl_for(&signature_ids[1])
            .expect("expected second local func decl");

        assert_ne!(first_decl_id, second_decl_id);
        let param_types = find_param_types_by_name(&ws, file_id, "value");
        assert_eq!(param_types.len(), 2);
        assert!(ws.check_type(&param_types[0], &LuaType::String));
        assert!(ws.check_type(&param_types[1], &LuaType::Number));

        Ok(())
    }
    /// The `self` naming the receiver of a nested method is the outer
    /// method's, the one in its body the receiver, whichever is asked first.
    #[test]
    fn self_in_the_name_of_a_nested_method_is_the_outer_methods() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let file_id = ws.def(
            r#"
            ---@class Inner
            local Inner = {}
            ---@class Outer
            ---@field button Inner
            local Outer = {}
            function Outer:Init()
                function self.button:DoClick()
                    return self
                end
            end
            "#,
        );
        let outer = ws.ty("Outer");
        let inner = ws.ty("Inner");
        let self_types = |body_first: bool| {
            let semantic_model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("semantic model must exist");
            let mut names = semantic_model
                .get_root()
                .descendants::<LuaNameExpr>()
                .filter(|name| name.get_name_text().as_deref() == Some("self"))
                .collect::<Vec<_>>();
            if body_first {
                names.reverse();
            }
            let mut types = names
                .into_iter()
                .map(|name| {
                    semantic_model
                        .infer_expr(LuaExpr::NameExpr(name))
                        .expect("a type")
                })
                .collect::<Vec<_>>();
            if body_first {
                types.reverse();
            }
            types
        };

        for body_first in [false, true] {
            let types = self_types(body_first);
            assert_eq!(types.len(), 2);
            assert!(ws.check_type(&types[0], &outer), "{:?}", types[0]);
            assert!(ws.check_type(&types[1], &inner), "{:?}", types[1]);
            assert!(!ws.check_type(&types[0], &inner), "{:?}", types[0]);
        }
    }
}
