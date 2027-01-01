use std::collections::BTreeMap;
use std::sync::Arc;

use glua_parser::{
    BinaryOperator, LuaAssignStat, LuaAstNode, LuaCallArgList, LuaCallExpr, LuaClosureExpr,
    LuaExpr, LuaFuncStat, LuaIndexExpr, LuaIndexKey, LuaNameExpr, LuaStat, LuaTableExpr,
    LuaTableField, LuaVarExpr,
};
use rustc_hash::FxHashMap;

use crate::compilation::analyzer::{is_bound_setmetatable_call, is_unshadowed_metatable_name};
use crate::semantic::semantic_decl_value;
use crate::{
    DbIndex, FileId, FlowAntecedent, FlowNodeKind, InFiled, InferFailReason, LuaDeclExtra,
    LuaDeclId, LuaInferCache, LuaInstanceKind, LuaInstanceType, LuaMemberKey, LuaMemberOwner,
    LuaObjectType, LuaType, SemanticDeclLevel, TypeOps, infer_expr,
    semantic::{
        SemanticDeclGuard, get_member_value_expr, infer::InferResult, infer_expr_semantic_decl,
        member::find_members_with_key,
    },
};

pub fn infer_setmetatable_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: LuaCallExpr,
) -> InferResult {
    let arg_list = call_expr.get_args_list().ok_or(InferFailReason::None)?;
    let args = arg_list.get_args().collect::<Vec<LuaExpr>>();

    // Not a call shape this can read: that is a statement about the analyzer,
    // not a promise that the result accepts anything.
    if args.len() != 2 {
        return Ok(LuaType::Unknown);
    }

    let basic_table = args[0].clone();
    let metatable = args[1].clone();

    // A metatable whose own type is not inferred yet must not be answered
    // with the bare table: that fallback is indistinguishable from "this
    // metatable really has no `__index`", and committing it freezes the
    // wrong result for good. Deferring lets the resolution machinery retry
    // once the metatable has a type — which is how a self-referential
    // `setmetatable(T, T)` constructor resolves at all.
    let (meta_type, is_index) = match infer_metatable_index_type(db, cache, metatable.clone())? {
        MetatableIndex::Unresolved => {
            return Err(InferFailReason::UnResolveExpr(InFiled::new(
                cache.get_file_id(),
                metatable.get_syntax_id(),
            )));
        }
        MetatableIndex::Index(index_type) => (index_type, true),
        MetatableIndex::NoIndex(meta_type) => (meta_type, false),
    };
    match &basic_table {
        LuaExpr::TableExpr(table_expr) => {
            if is_index {
                let range = InFiled::new(cache.get_file_id(), table_expr.get_range());
                if result_used_as_class(db, cache, &call_expr) {
                    return Ok(indexed_table(meta_type, range, LuaInstanceKind::Copy));
                }
                if table_expr.is_empty() {
                    return Ok(meta_type);
                }
                return Ok(indexed_table(meta_type, range, LuaInstanceKind::Shared));
            }

            Ok(LuaType::TableConst(InFiled::new(
                cache.get_file_id(),
                table_expr.get_range(),
            )))
        }
        _ => {
            if meta_type.is_unknown() {
                return infer_expr(db, cache, basic_table);
            }

            if let Some(range) = resolve_table_backing_range(db, cache, &basic_table) {
                return Ok(if is_index {
                    indexed_table(meta_type, range, LuaInstanceKind::Shared)
                } else {
                    LuaType::TableConst(range)
                });
            }

            Ok(meta_type)
        }
    }
}

/// What a statement-form `setmetatable(target, mt)` does to `target`'s type.
pub(crate) enum StatementMetatableType {
    /// `mt` provides a supported `__index`; `target` reads through it from here on.
    Narrowed(LuaType),
    /// `mt` resolved and provides no usable `__index` (including `nil`, which
    /// removes the metatable): inheritance from an earlier binding stops here.
    NoIndex,
}

/// For statement-form `setmetatable(target, mt)`, the type `target` narrows to
/// when `mt` provides a supported `__index`.
pub(crate) fn infer_setmetatable_statement_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
) -> Option<StatementMetatableType> {
    let arg_list = call_expr.get_args_list()?;
    let mut args = arg_list.get_args();
    let basic_table = args.next()?;
    let metatable = args.next()?;
    if args.next().is_some() {
        return None;
    }

    match infer_metatable_index_type(db, cache, metatable.clone()).ok()? {
        MetatableIndex::Index(meta_type) => {
            if meta_type.is_unknown() {
                return None;
            }
            // The backing literal may come from an assignment rather than the
            // declaration's initializer (`local T; T = {...}`), which the
            // semantic-decl lookup cannot see. The target's flow type at the
            // call still names it; without a range the narrowed type would
            // drop the target's own members.
            let range = resolve_table_backing_range(db, cache, &basic_table).or_else(|| {
                infer_expr(db, cache, basic_table.clone())
                    .ok()
                    .and_then(|typ| match typ {
                        LuaType::TableConst(range) => Some(range),
                        LuaType::Instance(instance) => Some(instance.get_range().clone()),
                        _ => None,
                    })
            });
            if let Some(range) = range {
                // Wrapping the target in an instance whose base embeds the
                // resolved `__index` type re-embeds the whole previous
                // structure at every level of a layered chain (exponential
                // type growth) when that type is itself built from instances.
                // Shallow index types (a class table, a generic table, an
                // alias) keep the wrapper: structural checks read the target
                // through its registered metatable binding, and literals
                // carrying own members keep them. Deep index types read
                // through the resolved type directly when the literal has no
                // members of its own, or through the named metatable (reads
                // resolve the index lazily per level via the binding) when
                // it does.
                let has_own_members = db
                    .get_member_index()
                    .get_members(&LuaMemberOwner::Element(range.clone()))
                    .is_some_and(|members| !members.is_empty());
                let deep = type_contains_instance(&meta_type);
                if deep && !has_own_members {
                    return Some(StatementMetatableType::Narrowed(meta_type));
                }
                let base = if deep {
                    match &metatable {
                        LuaExpr::TableExpr(literal) => LuaType::TableConst(InFiled::new(
                            cache.get_file_id(),
                            literal.get_range(),
                        )),
                        _ => infer_expr(db, cache, metatable)
                            .ok()
                            .filter(|typ| !typ.is_unknown())
                            .unwrap_or_else(|| meta_type.clone()),
                    }
                } else {
                    meta_type
                };
                return Some(StatementMetatableType::Narrowed(indexed_table(
                    base,
                    range,
                    LuaInstanceKind::Shared,
                )));
            }
            Some(StatementMetatableType::Narrowed(meta_type))
        }
        MetatableIndex::NoIndex(meta_type) => {
            (!meta_type.is_unknown()).then_some(StatementMetatableType::NoIndex)
        }
        MetatableIndex::Unresolved => None,
    }
}

/// Whether `typ` contains an instance anywhere inside it (shared subtrees
/// counted once). Used to keep statement narrowing from embedding a whole
/// layered instance tree into the next level's base.
fn type_contains_instance(typ: &LuaType) -> bool {
    fn visit(typ: &LuaType, seen: &mut Vec<usize>) -> bool {
        match typ {
            LuaType::Instance(_) => true,
            LuaType::Union(union) => {
                let ptr = std::sync::Arc::as_ptr(union) as *const _ as usize;
                if seen.contains(&ptr) {
                    return false;
                }
                seen.push(ptr);
                union.types().any(|arm| visit(arm, seen))
            }
            LuaType::MultiLineUnion(multi) => {
                multi.get_unions().iter().any(|(arm, _)| visit(arm, seen))
            }
            LuaType::Intersection(intersection) => {
                intersection.get_types().iter().any(|arm| visit(arm, seen))
            }
            LuaType::TypeGuard(inner) => visit(inner, seen),
            LuaType::TableOf(inner) => visit(inner, seen),
            _ => false,
        }
    }
    visit(typ, &mut Vec::new())
}

fn is_getmetatable_call(db: &DbIndex, file_id: FileId, call_expr: &LuaCallExpr) -> Option<bool> {
    match call_expr.get_prefix_expr()? {
        LuaExpr::NameExpr(name)
            if name.get_name_text().as_deref() == Some("getmetatable")
                && is_unshadowed_metatable_name(db, file_id, &name) =>
        {
            Some(false)
        }
        LuaExpr::IndexExpr(index_expr) => {
            let LuaExpr::NameExpr(prefix) = index_expr.get_prefix_expr()? else {
                return None;
            };
            if prefix.get_name_text().as_deref() != Some("debug")
                || !is_unshadowed_metatable_name(db, file_id, &prefix)
            {
                return None;
            }
            matches!(
                index_expr.get_index_key(),
                Some(LuaIndexKey::Name(name)) if name.get_name_text() == "getmetatable"
            )
            .then_some(true)
        }
        _ => None,
    }
}

/// The current raw value for an exact key on the owner, not a lookup
/// through its own metatable. Member visibility already accounts for
/// overwrites, previous writers, source position, workspace and realm.
pub(crate) fn raw_metatable_member(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    site: Option<InFiled<rowan::TextSize>>,
) -> InferResult {
    let item = db
        .get_member_index()
        .get_member_item(owner, key)
        .ok_or(InferFailReason::FieldNotFound)?;
    match site {
        Some(site) => raw_overwriting_assignment(db, owner, key, &site).unwrap_or_else(|| {
            item.resolve_type_with_realm_at_offset(db, &site.file_id, site.value)
        }),
        None => item.resolve_type(db),
    }
}

/// A method declaration is an ordinary runtime write for Lua's raw
/// metamethod dispatch. Declaration-first member typing normally preserves
/// its contract, but must not hide a subsequent definite raw assignment.
fn raw_overwriting_assignment(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    site: &InFiled<rowan::TextSize>,
) -> Option<InferResult> {
    let index = db.get_member_index();
    let ids = index.get_current_owner_member_ids_for_key_unsorted(owner, key);
    if ids.len() < 2 || ids.iter().any(|id| id.file_id != site.file_id) {
        return None;
    }
    let visible = crate::LuaMemberIndexItem::Many(ids.into_boxed_slice())
        .visible_member_ids_with_realm_at_offset_from_history(db, &site.file_id, site.value);
    let writer = visible
        .iter()
        .copied()
        .filter(|id| id.get_position() < site.value)
        .max_by_key(|id| id.get_position())?;
    if !index.get_member(&writer)?.get_feature().is_file_define()
        || writer.get_syntax_id().get_kind() != glua_parser::LuaSyntaxKind::IndexExpr
        || index.member_function_scope_range(writer).is_some()
        || index
            .enclosing_function_scope_range(site.file_id, site.value)
            .is_some()
        || index.is_non_overwriting_assignment_member(writer)
    {
        return None;
    }
    Some(
        db.get_type_index()
            .get_type_cache(&writer.into())
            .map(|cache| cache.as_type().clone())
            .ok_or(InferFailReason::UnResolveMemberType(writer)),
    )
}

pub(crate) enum LocalMetatable {
    Table(InFiled<rowan::TextRange>),
    Absent,
    Unknown,
}

fn local_name_decl(db: &DbIndex, file_id: FileId, name: &LuaNameExpr) -> Option<LuaDeclId> {
    db.get_reference_index()
        .get_local_reference(&file_id)?
        .get_decl_id(&name.get_range())
}

fn immutable_local(db: &DbIndex, file_id: FileId, name: &LuaNameExpr) -> Option<LuaDeclId> {
    let decl = local_name_decl(db, file_id, name)?;
    db.get_reference_index()
        .get_decl_references(&file_id, &decl)
        .filter(|references| !references.is_written_after_declaration(decl.position))?;
    Some(decl)
}

fn exact_table_literal(expr: LuaExpr) -> Option<LuaTableExpr> {
    match expr {
        LuaExpr::TableExpr(table) => Some(table),
        LuaExpr::ParenExpr(paren) => exact_table_literal(paren.get_expr()?),
        _ => None,
    }
}

fn literal_metatable(db: &DbIndex, file_id: FileId, metatable: LuaExpr) -> LocalMetatable {
    if matches!(&metatable, LuaExpr::LiteralExpr(lit) if matches!(lit.get_literal(), Some(glua_parser::LuaLiteralToken::Nil(_))))
    {
        return LocalMetatable::Absent;
    }
    let table = match metatable {
        LuaExpr::NameExpr(name) => immutable_local(db, file_id, &name)
            .and_then(|decl| crate::semantic::decl_value_expr(db, decl))
            .and_then(exact_table_literal),
        expr => exact_table_literal(expr),
    };
    match table {
        Some(table) => LocalMetatable::Table(InFiled::new(file_id, table.get_range())),
        None => LocalMetatable::Unknown,
    }
}

/// A fresh same-file local table has a statement-scoped metatable. A
/// file-level binding cannot answer a read before that statement or between
/// two statements. Limit the refinement to the direct reaching chain; a
/// branch or unsupported writer cannot prove one metatable.
pub(crate) fn local_metatable_at_use(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
    table: &InFiled<rowan::TextRange>,
) -> Option<LocalMetatable> {
    let LuaExpr::NameExpr(name) = expr else {
        return None;
    };
    if table.file_id != file_id || !db.get_metatable_index().has_binding(table) {
        return None;
    }
    let decl = immutable_local(db, file_id, name)?;
    let literal = exact_table_literal(crate::semantic::decl_value_expr(db, decl)?)?;
    if table.value != literal.get_range() {
        return None;
    }
    // A captured table's enclosing scope and its deferred use do not share
    // a source-time order. In particular, a branch in the inner function
    // does not make the outer constructor's metatable ambiguous.
    let creator = literal.ancestors::<LuaClosureExpr>().next();
    let reader = name.ancestors::<LuaClosureExpr>().next();
    if creator != reader {
        return None;
    }
    let declared_at = literal
        .syntax()
        .ancestors()
        .find_map(glua_parser::LuaLocalStat::cast)?
        .get_position();
    let tree = db.get_flow_index().get_flow_tree(&file_id)?;
    // Flow ids track which statements reach the use, but edits can leave
    // their ids/positions identical while replacing a metatable argument.
    let root = db.get_vfs().get_syntax_tree(&file_id)?.get_chunk_node();
    let mut flow = tree.get_flow_id(name.get_syntax_id())?;
    // Check only this local's positions. A mere earlier source offset does not
    // prove that a rebinding in another branch ran.
    for _ in 0..128 {
        let node = tree.get_flow_node(flow)?;
        match node.kind {
            FlowNodeKind::DeclPosition(position) if position == declared_at => {
                return Some(LocalMetatable::Absent);
            }
            FlowNodeKind::ClosureEntry(_) => return None,
            FlowNodeKind::Call(call) => {
                let call = call.to_node(&root)?;
                let mut args = call.get_args_list()?.get_args();
                if let Some(LuaExpr::NameExpr(target)) = args.next()
                    && local_name_decl(db, file_id, &target) == Some(decl)
                    && is_bound_setmetatable_call(db, file_id, &call)
                {
                    let mt = args.next()?;
                    if args.next().is_none() {
                        return Some(literal_metatable(db, file_id, mt));
                    }
                }
            }
            _ => {}
        }
        match node.antecedent {
            Some(FlowAntecedent::Single(parent)) => flow = parent,
            Some(FlowAntecedent::Multiple(_)) => return Some(LocalMetatable::Unknown),
            None => return None,
        }
    }
    None
}

pub fn infer_getmetatable_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
) -> Option<LuaType> {
    let file_id = cache.get_file_id();
    let raw = is_getmetatable_call(db, file_id, call_expr)?;
    let mut args = call_expr.get_args_list()?.get_args();
    let (Some(target), None) = (args.next(), args.next()) else {
        return None;
    };
    let known_table = resolve_table_backing_range(db, cache, &target)
        .or_else(|| setmetatable_target_range(db, cache, &target));
    let mt_range = match known_table
        .as_ref()
        .and_then(|table| local_metatable_at_use(db, file_id, &target, table))
    {
        Some(LocalMetatable::Absent) => return Some(LuaType::Nil),
        Some(LocalMetatable::Unknown) => return Some(LuaType::Unknown),
        Some(LocalMetatable::Table(mt)) => Some(mt),
        None => proxy_metatable_range(db, cache, &target, &mut Vec::new())
            .or_else(|| db.get_metatable_index().get(known_table.as_ref()?).cloned()),
    };
    let mt_type = match &mt_range {
        Some(range) => metatable_type(db, range.clone()),
        None => metatable_of_type(db, &infer_expr(db, cache, target).ok()?)?,
    };

    if raw {
        return Some(mt_type);
    }
    let key = LuaMemberKey::name("__metatable");
    let owner = mt_range
        .as_ref()
        .map(|mt| crate::semantic::metatable_member_owner(db, mt))
        .or_else(|| match &mt_type {
            LuaType::Ref(id) | LuaType::Def(id) => Some(LuaMemberOwner::Type(id.clone())),
            LuaType::TableConst(range) => Some(LuaMemberOwner::Element(range.clone())),
            _ => None,
        });
    let exposed = if let Some(owner) = owner {
        match raw_metatable_member(
            db,
            &owner,
            &key,
            Some(InFiled::new(file_id, call_expr.get_position())),
        ) {
            Ok(typ) => Some(typ),
            Err(InferFailReason::FieldNotFound) => None,
            Err(_) => return None,
        }
    } else if let LuaType::Object(object) = &mt_type {
        object.get_field(&key).cloned()
    } else {
        None
    };
    match exposed {
        None | Some(LuaType::Nil) => Some(mt_type),
        Some(non_nil) if !non_nil.is_nullable() => Some(non_nil),
        Some(nullable) => Some(TypeOps::Union.apply(
            db,
            &TypeOps::Remove.apply(db, &nullable, &LuaType::Nil),
            &mt_type,
        )),
    }
}

fn metatable_type(db: &DbIndex, metatable: InFiled<rowan::TextRange>) -> LuaType {
    db.get_type_index()
        .table_class(&metatable)
        .cloned()
        .unwrap_or(LuaType::TableConst(metatable))
}

fn metatable_of_type(db: &DbIndex, target_type: &LuaType) -> Option<LuaType> {
    match target_type {
        LuaType::TableConst(range) => db
            .get_metatable_index()
            .get(range)
            .cloned()
            .map(|mt| metatable_type(db, mt)),
        LuaType::Instance(instance) => {
            if let Some(mt) = db.get_metatable_index().get(instance.get_range()) {
                return Some(metatable_type(db, mt.clone()));
            }
            let base = instance.get_base();
            if base.is_unknown() || base.is_any() || base.is_nil() {
                return None;
            }
            if find_members_with_key(db, base, LuaMemberKey::name("__index"), false).is_some() {
                Some(base.clone())
            } else {
                Some(LuaType::Object(Arc::new(LuaObjectType::new_with_fields(
                    BTreeMap::from([(LuaMemberKey::name("__index"), base.clone())]),
                    Vec::new(),
                ))))
            }
        }
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            let has_meta_fields =
                find_members_with_key(db, target_type, LuaMemberKey::name("__index"), false)
                    .is_some()
                    || find_members_with_key(
                        db,
                        target_type,
                        LuaMemberKey::name("__metatable"),
                        false,
                    )
                    .is_some();
            has_meta_fields.then(|| LuaType::Ref(type_id.clone()))
        }
        LuaType::Union(union) => {
            let resolved: Vec<LuaType> = union
                .types()
                .filter(|t| !t.is_nil())
                .filter_map(|t| metatable_of_type(db, t))
                .collect();
            (!resolved.is_empty()).then(|| LuaType::from_vec(resolved))
        }
        _ => None,
    }
}

pub fn infer_newproxy_call(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
) -> Option<LuaType> {
    let call = LuaExpr::CallExpr(call_expr.clone());
    let metatable = proxy_metatable_range(db, cache, &call, &mut Vec::new())?;
    match index_type_from_writers(db, &metatable_type(db, metatable))? {
        MetatableIndex::Index(index_type) => {
            let range = InFiled::new(cache.get_file_id(), call_expr.get_range());
            Some(indexed_table(index_type, range, LuaInstanceKind::Copy))
        }
        MetatableIndex::NoIndex(_) | MetatableIndex::Unresolved => None,
    }
}

fn proxy_metatable_range(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
    visited: &mut Vec<InFiled<rowan::TextRange>>,
) -> Option<InFiled<rowan::TextRange>> {
    let file_id = cache.get_file_id();
    if let LuaExpr::NameExpr(name) = expr
        && let Some(decl_id) = local_name_decl(db, file_id, name)
        && !db
            .get_reference_index()
            .get_decl_references(&file_id, &decl_id)
            .is_some_and(|references| !references.is_written_after_declaration(decl_id.position))
    {
        // This flow may contain a different proxy or a plain value.
        // A declaration's initial value is not a reaching definition.
        return None;
    }
    let (file_id, value) = match expr {
        LuaExpr::CallExpr(_) => (file_id, expr.clone()),
        LuaExpr::ParenExpr(paren_expr) => {
            return proxy_metatable_range(db, cache, &paren_expr.get_expr()?, visited);
        }
        _ => semantic_decl_value(
            db,
            infer_expr_semantic_decl(
                db,
                cache,
                expr.clone(),
                SemanticDeclGuard::default(),
                SemanticDeclLevel::default(),
            )?,
        )?,
    };
    let value_range = InFiled::new(file_id, value.get_range());
    if visited.contains(&value_range) {
        return None;
    }
    visited.push(value_range);
    if file_id != cache.get_file_id() {
        let LuaExpr::CallExpr(call) = value else {
            return None;
        };
        let LuaExpr::NameExpr(name) = call.get_prefix_expr()? else {
            return None;
        };
        if name.get_name_text().as_deref() != Some("newproxy")
            || !is_unshadowed_metatable_name(db, file_id, &name)
        {
            return None;
        }
        let arg = call.get_args_list()?.get_args().next()?;
        return matches!(arg, LuaExpr::LiteralExpr(lit) if matches!(lit.get_literal(), Some(glua_parser::LuaLiteralToken::Bool(b)) if b.is_true()))
            .then(|| InFiled::new(file_id, call.get_range()));
    }
    proxy_metatable_of_value(db, cache, &value, visited)
}

fn proxy_metatable_of_value(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    value: &LuaExpr,
    visited: &mut Vec<InFiled<rowan::TextRange>>,
) -> Option<InFiled<rowan::TextRange>> {
    let LuaExpr::CallExpr(call) = value else {
        return proxy_metatable_range(db, cache, value, visited);
    };
    let LuaExpr::NameExpr(name) = call.get_prefix_expr()? else {
        return None;
    };
    if name.get_name_text().as_deref() != Some("newproxy")
        || !is_unshadowed_metatable_name(db, cache.get_file_id(), &name)
    {
        return None;
    }
    let arg = call.get_args_list()?.get_args().next()?;
    match infer_expr(db, cache, arg.clone()).ok()? {
        LuaType::BooleanConst(true) | LuaType::DocBooleanConst(true) => {
            Some(InFiled::new(cache.get_file_id(), call.get_range()))
        }
        LuaType::BooleanConst(false) | LuaType::DocBooleanConst(false) => None,
        _ => proxy_metatable_range(db, cache, &arg, visited),
    }
}

fn setmetatable_target_range(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    let (file_id, value) = match expr {
        LuaExpr::CallExpr(_) => (cache.get_file_id(), expr.clone()),
        _ => semantic_decl_value(
            db,
            infer_expr_semantic_decl(
                db,
                cache,
                expr.clone(),
                SemanticDeclGuard::default(),
                SemanticDeclLevel::default(),
            )?,
        )?,
    };
    let LuaExpr::CallExpr(call) = value else {
        return None;
    };
    if !call.is_setmetatable() {
        return None;
    }
    let target = call.get_args_list()?.get_args().next()?;
    table_backing_range_from_expr(file_id, &target)
}

fn result_used_as_class(db: &DbIndex, cache: &LuaInferCache, call_expr: &LuaCallExpr) -> bool {
    let Some(holder) = call_expr.get_parent::<LuaStat>() else {
        return false;
    };
    let Some(root) = call_expr.syntax().ancestors().last() else {
        return false;
    };
    let file_id = cache.get_file_id();
    let decl_used_as_class = |decl_id: LuaDeclId| {
        db.get_reference_index()
            .get_decl_references(&file_id, &decl_id)
            .is_some_and(|references| {
                references.cells.iter().any(|cell| {
                    root.covering_element(cell.range)
                        .parent()
                        .and_then(LuaNameExpr::cast)
                        .is_some_and(|use_| is_class_use(db, file_id, &use_))
                })
            })
    };
    match holder {
        LuaStat::LocalStat(local_stat) => {
            let Some(pos) = local_stat
                .get_value_exprs()
                .position(|expr| expr.syntax() == call_expr.syntax())
            else {
                return false;
            };
            let Some(name) = local_stat.get_local_name_list().nth(pos) else {
                return false;
            };
            decl_used_as_class(LuaDeclId::new(file_id, name.get_position()))
        }
        LuaStat::AssignStat(assign_stat) => {
            let (vars, exprs) = assign_stat.get_var_and_expr_list();
            let Some(pos) = exprs
                .iter()
                .position(|expr| expr.syntax() == call_expr.syntax())
            else {
                return false;
            };
            let Some(LuaVarExpr::NameExpr(target)) = vars.get(pos) else {
                return false;
            };
            if let Some(decl_id) = db
                .get_reference_index()
                .get_var_reference_decl(&file_id, target.get_range())
                && db
                    .get_decl_index()
                    .get_decl(&decl_id)
                    .is_some_and(|decl| decl.is_local())
            {
                return decl_used_as_class(decl_id);
            }
            let Some(name) = target.get_name_text() else {
                return false;
            };
            root.descendants()
                .filter_map(LuaNameExpr::cast)
                .any(|use_| {
                    use_.get_name_text() == Some(name.clone())
                        && !db
                            .get_reference_index()
                            .get_var_reference_decl(&file_id, use_.get_range())
                            .and_then(|decl_id| db.get_decl_index().get_decl(&decl_id))
                            .is_some_and(|decl| decl.is_local())
                        && is_class_use(db, file_id, &use_)
                })
        }
        _ => false,
    }
}

fn is_class_use(db: &DbIndex, file_id: FileId, name: &LuaNameExpr) -> bool {
    let Some(parent) = name.syntax().parent() else {
        return false;
    };
    if let Some(index_expr) = LuaIndexExpr::cast(parent.clone()) {
        if index_expr.get_parent::<LuaFuncStat>().is_some() {
            return true;
        }
        return index_expr
            .get_name_token()
            .is_some_and(|key| key.get_name_text() == "__index")
            && index_expr
                .get_parent::<LuaAssignStat>()
                .is_some_and(|assign| {
                    assign
                        .get_var_and_expr_list()
                        .0
                        .iter()
                        .any(|var| var.syntax() == index_expr.syntax())
                });
    }
    if let Some(arg_list) = LuaCallArgList::cast(parent)
        && let Some(call) = arg_list.get_parent::<LuaCallExpr>()
        && is_bound_setmetatable_call(db, file_id, &call)
    {
        return arg_list
            .get_args()
            .nth(1)
            .is_some_and(|arg| arg.syntax() == name.syntax());
    }
    false
}

pub(crate) fn infer_metatable_index_of(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    metatable: LuaExpr,
) -> Option<LuaType> {
    match infer_metatable_index_type(db, cache, metatable).ok()? {
        MetatableIndex::Index(index) => Some(index),
        _ => None,
    }
}

pub(crate) fn infer_instance_on_index(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
    index: LuaType,
    table: Option<InFiled<rowan::TextRange>>,
    has_field_params: bool,
) -> Option<LuaType> {
    let call = InFiled::new(cache.get_file_id(), call_expr.get_range());
    let index = match table {
        Some(table)
            if !index_chain_reaches(&index, &table)
                && (has_field_params
                    || db
                        .get_member_index()
                        .get_members(&LuaMemberOwner::Element(table.clone()))
                        .is_some_and(|members| !members.is_empty())) =>
        {
            if has_field_params {
                let kind = if result_used_as_class(db, cache, call_expr) {
                    LuaInstanceKind::Copy
                } else {
                    LuaInstanceKind::Made
                };
                let inner = indexed_table(index, table, LuaInstanceKind::Shared);
                return Some(indexed_table(inner, call, kind));
            }
            indexed_table(index, table, LuaInstanceKind::Shared)
        }
        _ => index,
    };
    Some(
        if result_used_as_class(db, cache, call_expr) && !index_chain_reaches(&index, &call) {
            indexed_table(index, call, LuaInstanceKind::Copy)
        } else {
            index
        },
    )
}

/// The table built at `table`, or handed out by the call there, reading what it
/// does not hold through `index`.
///
/// Tables that index each other in a loop lead back to `table`. What they lead
/// back to is the table itself, so `index` holds what that one reads through in
/// its place: a chain names each table once, however often the loop is
/// followed. Of an index with no value yet nothing is known.
pub(crate) fn indexed_table(
    index: LuaType,
    table: InFiled<rowan::TextRange>,
    kind: LuaInstanceKind,
) -> LuaType {
    let index = match beyond_table(&index, &table, &mut FxHashMap::default()) {
        Beyond::Unchanged => index,
        Beyond::Rest(rest) => rest,
        Beyond::Nothing => LuaType::Unknown,
    };
    let index = without_arms(&index, LuaType::is_never).unwrap_or(LuaType::Unknown);
    LuaType::Instance(LuaInstanceType::with_kind(index, table, kind).into())
}

/// What an index holds besides the table reading through it.
#[derive(Clone)]
enum Beyond {
    /// It never leads back to the table.
    Unchanged,
    Rest(LuaType),
    /// It is the table, which reads through nothing known.
    Nothing,
}

/// `seen` holds the answer for each shared part of the type, by address.
fn beyond_table(
    index: &LuaType,
    table: &InFiled<rowan::TextRange>,
    seen: &mut FxHashMap<usize, Beyond>,
) -> Beyond {
    match index {
        LuaType::Instance(instance) if instance.get_range() == table => {
            match without_arms(instance.get_base(), |arm| {
                arm.is_unknown() || arm.is_never()
            }) {
                Some(base) => Beyond::Rest(base),
                None => Beyond::Nothing,
            }
        }
        LuaType::Instance(instance) => {
            let address = Arc::as_ptr(instance) as usize;
            if let Some(beyond) = seen.get(&address) {
                return beyond.clone();
            }
            let rebased = |base| Beyond::Rest(LuaType::Instance(instance.rebased(base).into()));
            let beyond = match beyond_table(instance.get_base(), table, seen) {
                Beyond::Unchanged => Beyond::Unchanged,
                Beyond::Rest(base) => rebased(base),
                Beyond::Nothing => rebased(LuaType::Unknown),
            };
            seen.insert(address, beyond.clone());
            beyond
        }
        LuaType::Union(union) => {
            let address = Arc::as_ptr(union) as usize;
            if let Some(beyond) = seen.get(&address) {
                return beyond.clone();
            }
            let arms = union
                .types()
                .map(|arm| (arm, beyond_table(arm, table, seen)))
                .collect::<Vec<_>>();
            let beyond = if arms
                .iter()
                .all(|(_, beyond)| matches!(beyond, Beyond::Unchanged))
            {
                Beyond::Unchanged
            } else {
                let rest = arms
                    .into_iter()
                    .filter_map(|(arm, beyond)| match beyond {
                        Beyond::Unchanged => Some(arm.clone()),
                        Beyond::Rest(rest) => Some(rest),
                        Beyond::Nothing => None,
                    })
                    .collect::<Vec<_>>();
                if rest.is_empty() {
                    Beyond::Nothing
                } else {
                    Beyond::Rest(LuaType::from_vec(rest))
                }
            };
            seen.insert(address, beyond.clone());
            beyond
        }
        _ => Beyond::Unchanged,
    }
}

/// `typ` without the arms `drops` selects, `None` if it selects them all.
fn without_arms(typ: &LuaType, drops: impl Fn(&LuaType) -> bool) -> Option<LuaType> {
    match typ {
        LuaType::Union(union) if union.types().any(&drops) => {
            let kept = union
                .types()
                .filter(|arm| !drops(arm))
                .cloned()
                .collect::<Vec<_>>();
            (!kept.is_empty()).then(|| LuaType::from_vec(kept))
        }
        _ => (!drops(typ)).then(|| typ.clone()),
    }
}

fn index_chain_reaches(typ: &LuaType, range: &InFiled<rowan::TextRange>) -> bool {
    // No length cap: instance bases are finite trees, and a repeated arc
    // (a cycle) stops the walk instead of spinning.
    let mut seen: Vec<usize> = Vec::new();
    let mut current = typ;
    loop {
        match current {
            LuaType::Instance(inst) => {
                if inst.get_range() == range {
                    return true;
                }
                let ptr = std::sync::Arc::as_ptr(inst) as *const _ as usize;
                if seen.contains(&ptr) {
                    return false;
                }
                seen.push(ptr);
                current = inst.get_base();
            }
            LuaType::TableConst(table) => return table == range,
            _ => return false,
        }
    }
}

fn resolve_table_backing_range(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    if let Some(range) = table_backing_range_from_expr(cache.get_file_id(), expr) {
        return Some(range);
    }

    let semantic_decl = infer_expr_semantic_decl(
        db,
        cache,
        expr.clone(),
        SemanticDeclGuard::default(),
        SemanticDeclLevel::default(),
    )?;
    let (value_file_id, value_expr) = semantic_decl_value(db, semantic_decl)?;

    table_backing_range_from_expr(value_file_id, &value_expr)
}

/// The table literal `expr` evaluates to, read through parentheses and the right of `or`.
pub(crate) fn table_backing_range_from_expr(
    file_id: crate::FileId,
    expr: &LuaExpr,
) -> Option<InFiled<rowan::TextRange>> {
    match expr {
        LuaExpr::TableExpr(table_expr) => Some(InFiled::new(file_id, table_expr.get_range())),
        LuaExpr::ParenExpr(paren_expr) => {
            table_backing_range_from_expr(file_id, &paren_expr.get_expr()?)
        }
        LuaExpr::BinaryExpr(binary_expr)
            if binary_expr.get_op_token().map(|op| op.get_op()) == Some(BinaryOperator::OpOr) =>
        {
            let (_, right) = binary_expr.get_exprs()?;
            table_backing_range_from_expr(file_id, &right)
        }
        _ => None,
    }
}

/// Outcome of looking for a metatable's `__index`.
enum MetatableIndex {
    /// `__index` resolved to this type.
    Index(LuaType),
    /// The metatable resolved, and it has no usable `__index`.
    NoIndex(LuaType),
    /// The metatable's own type has not been inferred yet.
    Unresolved,
}

fn infer_metatable_index_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    metatable: LuaExpr,
) -> Result<MetatableIndex, InferFailReason> {
    let metatable_expr = metatable.clone();
    if let LuaExpr::TableExpr(table) = &metatable {
        if let Some(index_value) = last_table_literal_index_value(table) {
            if matches!(
                index_value,
                LuaExpr::TableExpr(_)
                    | LuaExpr::CallExpr(_)
                    | LuaExpr::IndexExpr(_)
                    | LuaExpr::NameExpr(_)
            ) {
                let index_type = infer_expr(db, cache, index_value)?;
                if index_type.is_function() {
                    return Ok(MetatableIndex::NoIndex(LuaType::Unknown));
                }
                return Ok(MetatableIndex::Index(index_type));
            }

            let inferred_type = infer_expr(db, cache, index_value.clone()).ok();
            let index_type = inferred_type
                .as_ref()
                .filter(|typ| !typ.is_unknown())
                .cloned()
                .or_else(|| {
                    resolve_table_backing_range(db, cache, &index_value).map(LuaType::TableConst)
                })
                .or(inferred_type);
            if let Some(index_type) = index_type {
                return Ok(
                    match classify_inline_metatable_index_candidate(&index_type) {
                        MetatableIndexCandidate::Supported(index_type) => {
                            MetatableIndex::Index(index_type)
                        }
                        MetatableIndexCandidate::Unsupported => {
                            MetatableIndex::NoIndex(LuaType::Unknown)
                        }
                    },
                );
            }
        }
    }

    let meta_type = match infer_receiver_owner_type(db, cache, &metatable) {
        ReceiverOwnerType::Exact(owner_type) => owner_type,
        ReceiverOwnerType::Rejected => return Ok(MetatableIndex::NoIndex(LuaType::Unknown)),
        ReceiverOwnerType::NotReceiver => infer_expr(db, cache, metatable)?,
    };
    match exact_table_index_type(db, cache, &meta_type, metatable_expr.get_position()) {
        ExactMetatableIndexType::Exact(index_type) => {
            return Ok(MetatableIndex::Index(index_type));
        }
        ExactMetatableIndexType::Rejected => return Ok(MetatableIndex::NoIndex(LuaType::Unknown)),
        ExactMetatableIndexType::None => {}
    }

    // Every `__index` writer, so writers that disagree are seen to disagree.
    if let Some(index) = index_type_from_writers(db, &meta_type) {
        return Ok(index);
    }

    // No `__index` was found. Whether that is an answer depends on whether
    // the metatable itself is known.
    if meta_type.is_unknown()
        && metatable_is_receiver_field(db, cache, &metatable_expr)
        && !metatable_already_finalised(db, cache, &metatable_expr)
    {
        return Ok(MetatableIndex::Unresolved);
    }
    Ok(MetatableIndex::NoIndex(meta_type))
}

fn index_type_from_writers(db: &DbIndex, meta_type: &LuaType) -> Option<MetatableIndex> {
    let meta_members = find_members_with_key(db, meta_type, LuaMemberKey::metatable_index(), true)?;
    let mut index_types = Vec::with_capacity(meta_members.len());
    for meta_member in meta_members {
        match classify_metatable_index_candidate(&meta_member.typ) {
            MetatableIndexCandidate::Supported(index_type) => index_types.push(index_type),
            MetatableIndexCandidate::Unsupported => {
                return Some(MetatableIndex::NoIndex(LuaType::Unknown));
            }
        }
    }
    let index_type = index_types.first()?;
    Some(
        if index_types.iter().all(|candidate| candidate == index_type) {
            MetatableIndex::Index(index_type.clone())
        } else {
            MetatableIndex::NoIndex(LuaType::Unknown)
        },
    )
}

/// Whether the resolution machinery has already given up on this
/// expression.
fn metatable_already_finalised(db: &DbIndex, cache: &LuaInferCache, metatable: &LuaExpr) -> bool {
    let owner =
        crate::LuaTypeOwner::SyntaxId(InFiled::new(cache.get_file_id(), metatable.get_syntax_id()));
    db.get_type_index().get_type_cache(&owner).is_some()
}

/// Whether the metatable expression is a field reached from the enclosing
/// function's receiver.
fn metatable_is_receiver_field(db: &DbIndex, cache: &LuaInferCache, metatable: &LuaExpr) -> bool {
    let LuaExpr::IndexExpr(index_expr) = metatable else {
        return false;
    };
    match index_expr.get_prefix_expr() {
        // `self.a.b` is still rooted at the receiver.
        Some(prefix @ LuaExpr::IndexExpr(_)) => metatable_is_receiver_field(db, cache, &prefix),
        Some(LuaExpr::NameExpr(name_expr)) => {
            if name_expr.get_name_text().as_deref() != Some("self") {
                return false;
            }
            let Some(decl_id) = db
                .get_reference_index()
                .get_var_reference_decl(&cache.get_file_id(), name_expr.get_range())
            else {
                return false;
            };
            db.get_decl_index().get_decl(&decl_id).is_some_and(|decl| {
                matches!(
                    &decl.extra,
                    LuaDeclExtra::Param { idx: 0, .. } | LuaDeclExtra::ImplicitSelf { .. }
                )
            })
        }
        _ => false,
    }
}

enum ReceiverOwnerType {
    NotReceiver,
    Rejected,
    Exact(LuaType),
}

fn infer_receiver_owner_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    metatable: &LuaExpr,
) -> ReceiverOwnerType {
    let LuaExpr::NameExpr(name_expr) = metatable else {
        return ReceiverOwnerType::NotReceiver;
    };
    let Some(decl_id) = db
        .get_reference_index()
        .get_var_reference_decl(&cache.get_file_id(), name_expr.get_range())
    else {
        return ReceiverOwnerType::NotReceiver;
    };
    let Some(decl) = db.get_decl_index().get_decl(&decl_id) else {
        return ReceiverOwnerType::NotReceiver;
    };
    let (signature_id, implicit_self) = match &decl.extra {
        LuaDeclExtra::Param {
            idx: 0,
            signature_id,
            ..
        } => (*signature_id, false),
        LuaDeclExtra::ImplicitSelf { .. } => {
            let Some(closure) = name_expr
                .syntax()
                .ancestors()
                .find_map(LuaClosureExpr::cast)
            else {
                return ReceiverOwnerType::Rejected;
            };
            (
                crate::LuaSignatureId::from_closure(cache.get_file_id(), &closure),
                true,
            )
        }
        _ => return ReceiverOwnerType::NotReceiver,
    };
    let Some(signature) = db.get_signature_index().get(&signature_id) else {
        return ReceiverOwnerType::Rejected;
    };

    if implicit_self && signature.is_colon_define {
        if decl_is_mutated(db, &decl_id) {
            return ReceiverOwnerType::Rejected;
        }
        let Some(func_stat) = name_expr.syntax().ancestors().find_map(LuaFuncStat::cast) else {
            return ReceiverOwnerType::Rejected;
        };
        let Some(LuaVarExpr::IndexExpr(func_name)) = func_stat.get_func_name() else {
            return ReceiverOwnerType::Rejected;
        };
        let Some(prefix) = func_name.get_prefix_expr() else {
            return ReceiverOwnerType::Rejected;
        };
        return infer_expr(db, cache, prefix)
            .map(ReceiverOwnerType::Exact)
            .unwrap_or(ReceiverOwnerType::Rejected);
    }
    if implicit_self || signature.is_colon_define {
        return ReceiverOwnerType::NotReceiver;
    }

    let Some(closure) = name_expr
        .syntax()
        .ancestors()
        .find_map(LuaClosureExpr::cast)
    else {
        return ReceiverOwnerType::NotReceiver;
    };
    if crate::LuaSignatureId::from_closure(cache.get_file_id(), &closure) != signature_id {
        return ReceiverOwnerType::NotReceiver;
    }
    let Some(field) = closure.syntax().parent().and_then(LuaTableField::cast) else {
        return ReceiverOwnerType::NotReceiver;
    };
    let Some(LuaIndexKey::Name(key)) = field.get_field_key() else {
        return ReceiverOwnerType::NotReceiver;
    };
    if key.get_name_text() != "__call" {
        return ReceiverOwnerType::NotReceiver;
    }
    let Some(owner) = field.syntax().parent().and_then(LuaTableExpr::cast) else {
        return ReceiverOwnerType::NotReceiver;
    };
    if decl_is_mutated(db, &decl_id) {
        return ReceiverOwnerType::Rejected;
    }
    ReceiverOwnerType::Exact(LuaType::TableConst(InFiled::new(
        cache.get_file_id(),
        owner.get_range(),
    )))
}

fn decl_is_mutated(db: &DbIndex, decl_id: &crate::LuaDeclId) -> bool {
    db.get_reference_index()
        .get_decl_references(&decl_id.file_id, decl_id)
        .is_some_and(|references| references.mutable)
}

enum ExactMetatableIndexType {
    None,
    Rejected,
    Exact(LuaType),
}

pub(crate) enum MetatableIndexCandidate {
    Unsupported,
    Supported(LuaType),
}

fn exact_table_index_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    meta_type: &LuaType,
    caller_position: rowan::TextSize,
) -> ExactMetatableIndexType {
    let table_range = match meta_type {
        LuaType::TableConst(range) => range,
        LuaType::Instance(instance) => instance.get_range(),
        _ => return ExactMetatableIndexType::None,
    };
    let owner = LuaMemberOwner::Element(table_range.clone());
    let key = LuaMemberKey::metatable_index();
    // The writers a reader at the call sees: a later plain write in the same
    // file has replaced the earlier ones by then.
    let mut member_ids = crate::LuaMemberIndexItem::Many(
        db.get_member_index()
            .get_members_for_owner_key(&owner, &key)
            .into_iter()
            .map(|member| member.get_id())
            .collect(),
    )
    .visible_member_ids_with_realm_at_offset(db, &cache.get_file_id(), caller_position);
    member_ids.sort_by_key(|id| (id.file_id.id, u32::from(id.get_position())));
    if member_ids.is_empty() {
        let Some(index_type) = last_table_literal_index_type(db, cache, table_range) else {
            return ExactMetatableIndexType::None;
        };
        return match classify_metatable_index_candidate(&index_type) {
            MetatableIndexCandidate::Supported(index_type) => {
                ExactMetatableIndexType::Exact(index_type)
            }
            MetatableIndexCandidate::Unsupported => ExactMetatableIndexType::Rejected,
        };
    }

    let mut index_types = Vec::new();
    for member_id in member_ids {
        let Some(index_type) = member_metatable_index_type(db, cache, member_id) else {
            return ExactMetatableIndexType::Rejected;
        };
        match classify_metatable_index_candidate(&index_type) {
            MetatableIndexCandidate::Supported(index_type) => index_types.push(index_type),
            MetatableIndexCandidate::Unsupported => return ExactMetatableIndexType::Rejected,
        }
    }

    let Some(index_type) = index_types.first() else {
        return ExactMetatableIndexType::None;
    };
    if index_types.iter().all(|candidate| candidate == index_type) {
        ExactMetatableIndexType::Exact(index_type.clone())
    } else {
        ExactMetatableIndexType::Rejected
    }
}

fn member_metatable_index_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    member_id: crate::LuaMemberId,
) -> Option<LuaType> {
    let value_expr = get_member_value_expr(db, member_id)?;
    if member_id.file_id == cache.get_file_id() {
        return infer_expr(db, cache, value_expr.clone())
            .ok()
            .filter(|typ| !typ.is_unknown())
            .or_else(|| {
                resolve_table_backing_range(db, cache, &value_expr).map(LuaType::TableConst)
            });
    }

    if let Some(cached) = db.get_type_index().get_type_cache(&member_id.into()) {
        let cached_type = cached.as_type().clone();
        if !cached_type.is_unknown() {
            return Some(cached_type);
        }
    }

    let mut definition_cache = LuaInferCache::new(member_id.file_id, cache.get_config().clone());
    infer_expr(db, &mut definition_cache, value_expr.clone())
        .ok()
        .filter(|typ| !typ.is_unknown())
        .or_else(|| {
            resolve_table_backing_range(db, &mut definition_cache, &value_expr)
                .map(LuaType::TableConst)
        })
}

fn last_table_literal_index_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    table_range: &InFiled<rowan::TextRange>,
) -> Option<LuaType> {
    let root = db
        .get_vfs()
        .syntax_tree_around(&table_range.file_id, table_range.value)?
        .get_red_root();
    let table = root
        .token_at_offset(table_range.value.start())
        .right_biased()?
        .parent_ancestors()
        .find_map(LuaTableExpr::cast)
        .filter(|table| table.get_range() == table_range.value)?;
    let index_value = last_table_literal_index_value(&table)?;

    if table_range.file_id == cache.get_file_id() {
        return infer_expr(db, cache, index_value.clone())
            .ok()
            .filter(|typ| !typ.is_unknown())
            .or_else(|| {
                resolve_table_backing_range(db, cache, &index_value).map(LuaType::TableConst)
            });
    }

    let mut definition_cache = LuaInferCache::new(table_range.file_id, cache.get_config().clone());
    infer_expr(db, &mut definition_cache, index_value.clone())
        .ok()
        .filter(|typ| !typ.is_unknown())
        .or_else(|| {
            resolve_table_backing_range(db, &mut definition_cache, &index_value)
                .map(LuaType::TableConst)
        })
}

fn last_table_literal_index_value(table: &LuaTableExpr) -> Option<LuaExpr> {
    let fields = table.get_fields().collect::<Vec<_>>();
    fields.into_iter().rev().find_map(|field| {
        let key = field.get_field_key()?;
        let is_index = match key {
            LuaIndexKey::Name(key) => key.get_name_text() == "__index",
            LuaIndexKey::String(key) => key.get_value() == "__index",
            _ => false,
        };
        is_index.then(|| field.get_value_expr()).flatten()
    })
}

/// Inline literal `__index` values may be a union of tables (`flag and A or B`):
/// every non-nil arm is a supported index, and the arms union together. The
/// writers path keeps `classify_metatable_index_candidate`, which requires the
/// arms to agree because writers that disagree are seen to disagree.
fn classify_inline_metatable_index_candidate(typ: &LuaType) -> MetatableIndexCandidate {
    match typ {
        LuaType::Union(union) => {
            let mut supported_types = Vec::new();
            for arm in union.types().filter(|typ| !typ.is_nil()) {
                match classify_inline_metatable_index_candidate(arm) {
                    MetatableIndexCandidate::Supported(typ) => supported_types.push(typ),
                    MetatableIndexCandidate::Unsupported => {
                        return MetatableIndexCandidate::Unsupported;
                    }
                }
            }
            if supported_types.is_empty() {
                return MetatableIndexCandidate::Unsupported;
            }
            MetatableIndexCandidate::Supported(LuaType::from_vec(supported_types))
        }
        _ => classify_metatable_index_candidate(typ),
    }
}

pub(crate) fn classify_metatable_index_candidate(typ: &LuaType) -> MetatableIndexCandidate {
    match typ {
        LuaType::Union(union) => match union.nullable_inner() {
            Some(inner) => classify_metatable_index_candidate(inner),
            None => {
                let mut supported_types = Vec::new();
                for typ in union.types().filter(|typ| !typ.is_nil()) {
                    match classify_metatable_index_candidate(typ) {
                        MetatableIndexCandidate::Supported(typ) => supported_types.push(typ),
                        MetatableIndexCandidate::Unsupported => {
                            return MetatableIndexCandidate::Unsupported;
                        }
                    }
                }
                let Some(index_type) = supported_types.first() else {
                    return MetatableIndexCandidate::Unsupported;
                };
                if supported_types
                    .iter()
                    .all(|candidate| candidate == index_type)
                {
                    MetatableIndexCandidate::Supported(index_type.clone())
                } else {
                    MetatableIndexCandidate::Unsupported
                }
            }
        },
        LuaType::TypeGuard(inner) => classify_metatable_index_candidate(inner),
        LuaType::Instance(instance) => {
            match classify_metatable_index_candidate(instance.get_base()) {
                MetatableIndexCandidate::Supported(_) => {
                    MetatableIndexCandidate::Supported(typ.clone())
                }
                MetatableIndexCandidate::Unsupported => MetatableIndexCandidate::Unsupported,
            }
        }
        _ if typ.is_table() || typ.is_custom_type() || typ.is_object() => {
            MetatableIndexCandidate::Supported(typ.clone())
        }
        _ => MetatableIndexCandidate::Unsupported,
    }
}
