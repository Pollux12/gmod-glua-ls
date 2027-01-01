mod complex_type;
mod func_type;
mod generic_type;
mod intersection_utils;
mod ref_type;
mod simple_type;
mod sub_type;
#[cfg(test)]
mod table_intersection_test;
mod test;
mod type_check_context;
mod type_check_fail_reason;
mod type_check_guard;

use rustc_hash::FxHashMap as HashMap;

use complex_type::check_complex_type_compact;
use func_type::{check_doc_func_type_compact, check_sig_type_compact};
use generic_type::check_generic_type_compact;
use ref_type::check_ref_type_compact;
use simple_type::check_simple_type_compact;
pub use type_check_fail_reason::TypeCheckFailReason;
use type_check_guard::TypeCheckGuard;

use crate::{
    FileId, LuaAliasCallKind, LuaMemberFeature, LuaMemberId, LuaSemanticDeclId, LuaTypeFact,
    LuaUnionType,
    db_index::{DbIndex, LuaType},
    semantic::type_check::type_check_context::TypeCheckContext,
};
pub use sub_type::is_sub_type_of;
pub(crate) use sub_type::{SuperTypeWalk, get_base_type_id};
pub type TypeCheckResult = Result<(), TypeCheckFailReason>;
pub use type_check_context::TypeCheckCheckLevel;

// Method declarations are exempt from structural comparison because their inferred
// types can include body-specific literal returns and, for colon methods, `self`.
fn is_structural_method_member(feature: Option<LuaMemberFeature>) -> bool {
    feature.is_some_and(|feature| feature.is_method_decl())
}

/// A member that exists only because something assigned to it is an addition to
/// a value, not part of what the type requires a literal to supply.
fn is_assignment_added_member(db: &DbIndex, property_owner_id: Option<&LuaSemanticDeclId>) -> bool {
    let Some(LuaSemanticDeclId::Member(member_id)) = property_owner_id else {
        return false;
    };
    db.get_member_index()
        .get_member(member_id)
        .is_some_and(crate::LuaMember::is_assignment_define)
}

/// A computed key some write adds to a class, as in `Meta[name] = fn`, names no
/// member the class can require or type.
fn is_added_computed_member(db: &DbIndex, member: &crate::LuaMemberInfo) -> bool {
    matches!(member.key, crate::LuaMemberKey::ExprType(_))
        && is_assignment_added_member(db, member.property_owner_id.as_ref())
}

/// Whether a literal that omits this member fails to satisfy the type.
///
/// Three things excuse an omission, and they are all exemptions from the same
/// rule, so they are asked together: the member is declared optional, it was
/// added by a runtime write rather than declared, or it documents a default.
pub(super) fn member_is_required(
    db: &DbIndex,
    property_owner_id: Option<&LuaSemanticDeclId>,
    member_type: &LuaType,
) -> bool {
    !member_type.is_optional()
        && !is_assignment_added_member(db, property_owner_id)
        && !member_has_documented_default(db, property_owner_id, Some(member_type))
}

// A documented default makes a member optional for presence only.
fn member_has_documented_default(
    db: &DbIndex,
    property_owner_id: Option<&LuaSemanticDeclId>,
    member_type: Option<&LuaType>,
) -> bool {
    if property_owner_id.is_some_and(|owner_id| {
        db.get_property_index()
            .get_default_value(owner_id)
            .is_some()
    }) {
        return true;
    }

    match member_type {
        Some(LuaType::Signature(signature_id)) => db
            .get_property_index()
            .get_default_value(&LuaSemanticDeclId::Signature(signature_id.clone()))
            .is_some(),
        _ => false,
    }
}

pub fn check_type_compact(
    db: &DbIndex,
    source: &LuaType,
    compact_type: &LuaType,
) -> TypeCheckResult {
    let mut context = TypeCheckContext::new(db, false, TypeCheckCheckLevel::Normal);
    check_general_type_compact(&mut context, source, compact_type, TypeCheckGuard::new())
}

pub fn check_type_compact_for_file(
    db: &DbIndex,
    file_id: FileId,
    source: &LuaType,
    compact_type: &LuaType,
) -> TypeCheckResult {
    let mut context =
        TypeCheckContext::new(db, false, TypeCheckCheckLevel::Normal).in_file(file_id);
    check_general_type_compact(&mut context, source, compact_type, TypeCheckGuard::new())
}

pub fn check_type_compact_detail(
    db: &DbIndex,
    file_id: FileId,
    source: &LuaType,
    compact_type: &LuaType,
) -> TypeCheckResult {
    let guard = TypeCheckGuard::new();
    let mut context = TypeCheckContext::new(db, true, TypeCheckCheckLevel::Normal).in_file(file_id);
    check_general_type_compact(&mut context, source, compact_type, guard)
}

pub fn check_type_compact_detail_with_member_facts(
    db: &DbIndex,
    file_id: FileId,
    source: &LuaType,
    compact_type: &LuaType,
    member_facts: HashMap<LuaMemberId, LuaTypeFact>,
) -> TypeCheckResult {
    let guard = TypeCheckGuard::new();
    let mut context = TypeCheckContext::new(db, true, TypeCheckCheckLevel::Normal)
        .in_file(file_id)
        .with_member_facts(member_facts);
    check_general_type_compact(&mut context, source, compact_type, guard)
}

pub fn check_type_compact_with_level(
    db: &DbIndex,
    source: &LuaType,
    compact_type: &LuaType,
    level: TypeCheckCheckLevel,
) -> TypeCheckResult {
    let mut context = TypeCheckContext::new(db, false, level);
    check_general_type_compact(&mut context, source, compact_type, TypeCheckGuard::new())
}

fn check_general_type_compact(
    context: &mut TypeCheckContext,
    source: &LuaType,
    compact_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    if let Some(value) = global_value_type(context, compact_type) {
        return check_general_type_compact(context, source, &value, check_guard.next_level()?);
    }
    if let Some(value) = global_value_type(context, source) {
        return check_general_type_compact(
            context,
            &value,
            compact_type,
            check_guard.next_level()?,
        );
    }

    if is_like_any(compact_type) {
        return Ok(());
    }

    // `never` is the bottom of the lattice: it holds no values, so there is no
    // value it could fail to be. It is what narrowing produces where the
    // analyzer's own picture is contradictory — `if a.x ~= nil` on a field it
    // could only see as `nil` — and reporting a type error against code we
    // believe unreachable says nothing about the source. Nor can a runtime
    // guard recover it, since `never & T` is `never`.
    //
    // Only the value the caller asked about. A `never` *member* is a declared
    // shape that contradicts itself (`integer & string`), which is worth
    // reporting on its own merits.
    //
    // And only where the answer becomes a message. Inference asks the same
    // question to *decide* things — which way a guard narrows, which member a
    // `t[k]` read resolves to, how a generic binds — and there "no value can
    // fail this" would read as "`never` matches anything".
    if context.detail && compact_type.is_never() && check_guard.is_top_level() {
        return Ok(());
    }

    if fast_eq_check(source, compact_type) {
        return Ok(());
    }

    if let Some(origin_type) = escape_type(context.db, compact_type) {
        return check_general_type_compact(
            context,
            source,
            &origin_type,
            check_guard.next_level()?,
        );
    }

    // When the actual value is tableof<T>, unwrap to T for compatibility checking.
    // tableof<T> has the same fields as T, so it should be assignable where T is expected.
    if let LuaType::TableOf(inner) = compact_type {
        return check_general_type_compact(context, source, inner, check_guard.next_level()?);
    }

    if context.emmyrc.strict.allow_nullable_as_non_nullable
        && let LuaType::Union(union_type) = compact_type
    {
        match union_type.nullable_inner() {
            Some(non_nullable_type) => {
                return check_general_type_compact(
                    context,
                    source,
                    non_nullable_type,
                    check_guard.next_level()?,
                );
            }
            None if union_type.types().any(|t| matches!(t, LuaType::Nil)) => {
                let non_nil: Vec<LuaType> = union_type
                    .types()
                    .filter(|t| !matches!(t, LuaType::Nil))
                    .cloned()
                    .collect();
                let non_nullable_type = if non_nil.len() == 1 {
                    non_nil
                        .into_iter()
                        .next()
                        .expect("non_nil has exactly 1 element")
                } else {
                    LuaType::Union(LuaUnionType::from_multi_unchecked(non_nil).into())
                };
                return check_general_type_compact(
                    context,
                    source,
                    &non_nullable_type,
                    check_guard.next_level()?,
                );
            }
            _ => {}
        }
    }

    if let LuaType::Union(union_type) = compact_type {
        // A value that may be `any` is no more provably wrong than `any` itself.
        if context.detail && union_type.types().any(LuaType::is_any) {
            return Ok(());
        }
        for compact_sub_type in union_type.types() {
            check_general_type_compact(
                context,
                source,
                compact_sub_type,
                check_guard.next_level()?,
            )?;
        }

        return Ok(());
    }

    context.check_parts_once(source, compact_type, check_guard, check_type_parts)
}

fn check_type_parts(
    context: &mut TypeCheckContext,
    source: &LuaType,
    compact_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    match source {
        LuaType::Unknown | LuaType::Any => Ok(()),
        // simple type
        LuaType::Nil
        | LuaType::Table
        | LuaType::Userdata
        | LuaType::Function
        | LuaType::Thread
        | LuaType::Boolean
        | LuaType::String
        | LuaType::Integer
        | LuaType::Number
        | LuaType::Io
        | LuaType::Global
        | LuaType::BooleanConst(_)
        | LuaType::StringConst(_)
        | LuaType::IntegerConst(_)
        | LuaType::FloatConst(_)
        | LuaType::TableConst(_)
        | LuaType::DocStringConst(_)
        | LuaType::DocIntegerConst(_)
        | LuaType::DocBooleanConst(_)
        | LuaType::TplRef(_)
        | LuaType::StrTplRef(_)
        | LuaType::ConstTplRef(_)
        | LuaType::Namespace(_)
        | LuaType::Variadic(_)
        | LuaType::Language(_) => {
            check_simple_type_compact(context, &source, &compact_type, check_guard)
        }

        // type ref
        LuaType::Ref(type_decl_id) => {
            check_ref_type_compact(context, type_decl_id, &compact_type, check_guard)
        }
        LuaType::Def(type_decl_id) => {
            check_ref_type_compact(context, type_decl_id, &compact_type, check_guard)
        }

        // function type
        LuaType::DocFunction(doc_func) => {
            check_doc_func_type_compact(context, doc_func, &compact_type, check_guard)
        }
        // signature type
        LuaType::Signature(sig_id) => {
            check_sig_type_compact(context, sig_id, &compact_type, check_guard)
        }

        // complex type
        LuaType::Array(_)
        | LuaType::Tuple(_)
        | LuaType::Object(_)
        | LuaType::MergedTable(_)
        | LuaType::Union(_)
        | LuaType::Intersection(_)
        | LuaType::TableGeneric(_)
        | LuaType::Call(_)
        | LuaType::MultiLineUnion(_) => {
            check_complex_type_compact(context, &source, &compact_type, check_guard)
        }

        // generic type
        LuaType::Generic(generic) => {
            check_generic_type_compact(context, generic, &compact_type, check_guard)
        }
        LuaType::Instance(instantiate) => check_general_type_compact(
            context,
            instantiate.get_base(),
            &compact_type,
            check_guard.next_level()?,
        ),
        LuaType::TypeGuard(_) => {
            if compact_type.is_boolean() {
                return Ok(());
            }
            Err(TypeCheckFailReason::TypeNotMatch)
        }
        LuaType::Never => {
            // never can only be assigned to never
            if compact_type.is_never() {
                return Ok(());
            }
            Err(TypeCheckFailReason::TypeNotMatch)
        }
        LuaType::ModuleRef(_) => Ok(()),
        // SelfInfer represents `self` — it should accept any class/ref type
        // since `self` is always the owning class instance.
        LuaType::SelfInfer => Ok(()),
        // TableOf(T) acts like T for assignment/parameter checking,
        // since it has all the same fields (just no method calls).
        LuaType::TableOf(inner) => {
            check_general_type_compact(context, inner, &compact_type, check_guard.next_level()?)
        }
        _ => Err(TypeCheckFailReason::TypeNotMatch),
    }
}

fn is_like_any(ty: &LuaType) -> bool {
    matches!(
        ty,
        LuaType::Any
            | LuaType::Unknown
            | LuaType::SelfInfer
            | LuaType::TplRef(_)
            | LuaType::StrTplRef(_)
            | LuaType::ConstTplRef(_)
    )
}

fn fast_eq_check(a: &LuaType, b: &LuaType) -> bool {
    match (a, b) {
        (LuaType::Nil, LuaType::Nil)
        | (LuaType::Table, LuaType::Table)
        | (LuaType::Userdata, LuaType::Userdata)
        | (LuaType::Function, LuaType::Function)
        | (LuaType::Thread, LuaType::Thread)
        | (LuaType::Boolean, LuaType::Boolean)
        | (LuaType::String, LuaType::String)
        | (LuaType::Integer, LuaType::Integer)
        | (LuaType::Number, LuaType::Number)
        | (LuaType::Io, LuaType::Io)
        | (LuaType::Global, LuaType::Global)
        | (LuaType::Unknown, LuaType::Unknown)
        | (LuaType::Any, LuaType::Any) => true,
        (LuaType::Ref(type_id_left), LuaType::Ref(type_id_right)) => type_id_left == type_id_right,
        (LuaType::Union(u), LuaType::Ref(type_id_right)) => {
            if let Some(LuaType::Ref(type_id_left)) = u.nullable_inner() {
                return type_id_left == type_id_right;
            }
            false
        }
        _ => false,
    }
}

/// The literal type of a [`LuaAliasCallKind::GlobalValue`] member, or `any` when
/// the global is not a known literal.
fn global_value_type(context: &TypeCheckContext, typ: &LuaType) -> Option<LuaType> {
    let LuaType::Call(call) = typ else {
        return None;
    };
    if call.get_call_kind() != LuaAliasCallKind::GlobalValue {
        return None;
    }
    let Some(LuaType::DocStringConst(name)) = call.get_operands().first() else {
        return None;
    };

    let mut values = Vec::new();
    let db = context.db;
    let modules = db.get_module_index();
    let workspace = context
        .file_id
        .and_then(|id| modules.get_workspace_id(id))
        .unwrap_or(crate::WorkspaceId::MAIN);
    let Some(decl_ids) = db
        .get_global_index()
        .get_global_decl_ids_in_workspace(name, modules, workspace)
    else {
        return Some(LuaType::Any);
    };
    for decl_id in decl_ids {
        let Some(type_cache) = db.get_type_index().get_type_cache(&decl_id.into()) else {
            return Some(LuaType::Any);
        };
        values.push(match type_cache.as_type() {
            LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => {
                LuaType::DocIntegerConst(*value)
            }
            LuaType::StringConst(value) | LuaType::DocStringConst(value) => {
                LuaType::DocStringConst(value.clone())
            }
            LuaType::BooleanConst(value) | LuaType::DocBooleanConst(value) => {
                LuaType::DocBooleanConst(*value)
            }
            _ => return Some(LuaType::Any),
        });
    }

    Some(LuaType::from_vec(values))
}

fn escape_type(db: &DbIndex, typ: &LuaType) -> Option<LuaType> {
    match typ {
        LuaType::Ref(type_id) => {
            let type_decl = db.get_type_index().get_type_decl(type_id)?;
            if type_decl.is_alias()
                && let Some(origin_type) = type_decl.get_alias_origin(db, None)
            {
                return Some(origin_type.clone());
            }
        }
        // A table given a metatable answers with the fields it holds, then
        // through the metatable it carries: the structural check reads the
        // table and finds the rest of the keys through `__index`. Only a table
        // with no metatable reads through its base alone.
        LuaType::Instance(inst) if db.get_metatable_index().get(inst.get_range()).is_some() => {
            return Some(LuaType::TableConst(inst.get_range().clone()));
        }
        LuaType::Instance(inst) => {
            let base = inst.get_base();
            return Some(base.clone());
        }
        LuaType::MultiLineUnion(multi_union) => {
            let union = multi_union.to_union();
            return Some(union);
        }
        LuaType::TypeGuard(_) => return Some(LuaType::Boolean),
        LuaType::ModuleRef(file_id) => {
            let module_info = db.get_module_index().get_module(*file_id)?;
            if let Some(export_type) = &module_info.export_type {
                return Some(export_type.clone());
            }
        }
        _ => {}
    }

    None
}

#[cfg(test)]
mod nullable_leniency_test {
    use crate::{DiagnosticCode, VirtualWorkspace};

    #[test]
    fn allow_nullable_as_non_nullable_enabled_allows_nullable_argument() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Vector

            ---@return Vector?
            local function get_vec()
            end

            ---@param v Vector
            local function takes_vec(v)
            end

            takes_vec(get_vec())
            "#,
        ));
    }

    #[test]
    fn allow_nullable_as_non_nullable_disabled_reports_nullable_argument() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.strict.allow_nullable_as_non_nullable = false;
        ws.update_emmyrc(emmyrc);

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Vector

            ---@return Vector?
            local function get_vec()
            end

            ---@param v Vector
            local function takes_vec(v)
            end

            takes_vec(get_vec())
            "#,
        ));
    }

    #[test]
    fn allow_nullable_as_non_nullable_does_not_allow_bare_nil() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Vector

            ---@param v Vector
            local function takes_vec(v)
            end

            takes_vec(nil)
            "#,
        ));
    }
}
