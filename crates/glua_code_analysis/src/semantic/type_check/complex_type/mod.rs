mod array_type_check;
mod call_type_check;
mod intersection_type_check;
mod object_type_check;
mod table_generic_check;
mod tuple_type_check;

use std::collections::BTreeMap;

use array_type_check::check_array_type_compact;
use call_type_check::check_call_type_compact;
use intersection_type_check::check_intersection_type_compact;
use object_type_check::check_object_type_compact;
use table_generic_check::check_table_generic_type_compact;
use tuple_type_check::check_tuple_type_compact;

use crate::{
    LuaObjectType, LuaType, LuaUnionType, TypeOps, TypeSubstitutor, TypeVisitTrait,
    semantic::{member::find_members, type_check::type_check_context::TypeCheckContext},
};

use super::{
    TypeCheckResult, check_general_type_compact, type_check_fail_reason::TypeCheckFailReason,
    type_check_guard::TypeCheckGuard,
};

// all is duck typing
pub fn check_complex_type_compact(
    context: &mut TypeCheckContext,
    source: &LuaType,
    compact_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    // TODO: cache to improve performance
    // If it is generic + no template parameters + alias, try instantiating before checking
    if let LuaType::Generic(generic) = compact_type {
        if !generic.contain_tpl() {
            let base_id = generic.get_base_type_id();
            if let Some(decl) = context.db.get_type_index().get_type_decl(&base_id)
                && decl.is_alias()
            {
                let substitutor =
                    TypeSubstitutor::from_alias(generic.get_params().clone(), base_id.clone());
                if let Some(alias_origin) = decl.get_alias_origin(context.db, Some(&substitutor)) {
                    return check_general_type_compact(
                        context,
                        source,
                        &alias_origin,
                        check_guard.next_level()?,
                    );
                }
            }
        }
    }

    match source {
        LuaType::Array(source_array_type) => {
            match check_array_type_compact(
                context,
                source_array_type.get_base(),
                compact_type,
                check_guard,
            ) {
                Err(TypeCheckFailReason::DonotCheck) => {}
                result => return result,
            }
        }
        LuaType::Tuple(tuple) => {
            match check_tuple_type_compact(context, tuple, compact_type, check_guard) {
                Err(TypeCheckFailReason::DonotCheck) => {}
                result => return result,
            }
        }
        LuaType::Object(source_object) => {
            match check_object_type_compact(context, source_object, compact_type, check_guard) {
                Err(TypeCheckFailReason::DonotCheck) => {}
                result => return result,
            }
        }
        LuaType::MergedTable(_) => {
            match check_merged_table_type_compact(context, source, compact_type, check_guard) {
                Err(TypeCheckFailReason::DonotCheck) => {}
                result => return result,
            }
        }
        LuaType::TableGeneric(source_generic_param) => {
            match check_table_generic_type_compact(
                context,
                source_generic_param,
                compact_type,
                check_guard,
            ) {
                Err(TypeCheckFailReason::DonotCheck) => {}
                result => return result,
            }
        }
        LuaType::Intersection(source_intersection) => {
            match check_intersection_type_compact(
                context,
                source_intersection,
                compact_type,
                check_guard,
            ) {
                Err(TypeCheckFailReason::DonotCheck) => {}
                result => return result,
            }
        }
        LuaType::Union(union_type) => {
            if let LuaType::Union(compact_union) = compact_type {
                return check_union_type_compact_union(
                    context,
                    source,
                    compact_union,
                    check_guard.next_level()?,
                );
            }
            for sub_type in union_type.types() {
                match check_general_type_compact(
                    context,
                    sub_type,
                    compact_type,
                    check_guard.next_level()?,
                ) {
                    Ok(_) => return Ok(()),
                    Err(e) if e.is_type_not_match() => {}
                    Err(e) => return Err(e),
                }
            }

            return Err(TypeCheckFailReason::TypeNotMatch);
        }
        LuaType::Generic(_) => {
            return Ok(());
        }
        LuaType::Call(alias_call) => {
            return check_call_type_compact(context, alias_call, compact_type, check_guard);
        }
        LuaType::MultiLineUnion(multi_union) => {
            let union = multi_union.to_union();
            return check_complex_type_compact(
                context,
                &union,
                compact_type,
                check_guard.next_level()?,
            );
        }
        _ => {}
    }
    // Do I need to check union types?
    if let LuaType::Union(union) = compact_type {
        for sub_compact in union.types() {
            match check_complex_type_compact(
                context,
                source,
                sub_compact,
                check_guard.next_level()?,
            ) {
                Ok(_) => {}
                Err(e) => return Err(e),
            }
        }

        return Ok(());
    }

    Err(TypeCheckFailReason::TypeNotMatch)
}

fn check_merged_table_type_compact(
    context: &mut TypeCheckContext,
    source: &LuaType,
    compact_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    if matches!(compact_type, LuaType::Any | LuaType::Table) {
        return Ok(());
    }

    if let LuaType::MergedTable(merged) = source {
        if merged.get_types().iter().any(|comp| comp == compact_type) {
            return Ok(());
        }
    }

    let object = open_table_object(context, source);

    if matches!(compact_type, LuaType::MergedTable(_))
        && let Some(compact_object) = structural_object_from_members(context, compact_type)
    {
        return check_general_type_compact(
            context,
            &object,
            &compact_object,
            check_guard.next_level()?,
        );
    }

    check_general_type_compact(context, &object, compact_type, check_guard.next_level()?)
}

pub(super) fn structural_object_from_members(
    context: &TypeCheckContext,
    typ: &LuaType,
) -> Option<LuaType> {
    let members = find_members(context.db, typ).unwrap_or_default();
    // A key several members write to is worth all of them. Collecting straight
    // into the map would keep whichever one `find_members` happened to yield
    // last, so a field written `nil` in one place and a panel in another could
    // read as either - and the same table compared against itself would then
    // disagree with the union `resolve_member_item_type` gives the other side.
    let mut fields: BTreeMap<_, LuaType> = BTreeMap::new();
    for member in members {
        match fields.entry(member.key) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(member.typ);
            }
            std::collections::btree_map::Entry::Occupied(mut entry) => {
                let merged = TypeOps::Union.apply(context.db, entry.get(), &member.typ);
                entry.insert(merged);
            }
        }
    }
    let mut index_access = Vec::new();
    collect_index_access_from_type(typ, &mut index_access);
    if fields.is_empty() && index_access.is_empty() {
        return None;
    }

    Some(LuaType::Object(
        LuaObjectType::new_with_fields(fields, index_access).into(),
    ))
}

/// The structural object of a table its writers' literals merge into: every
/// field one writer spells is a field the table can have, so none is required,
/// and a table no writer gave a field is an empty object any literal fits.
fn open_table_object(context: &TypeCheckContext, typ: &LuaType) -> LuaType {
    let (fields, index_access): (BTreeMap<_, _>, Vec<_>) =
        match structural_object_from_members(context, typ) {
            Some(LuaType::Object(object)) => (
                object
                    .get_fields()
                    .iter()
                    .map(|(key, typ)| {
                        (
                            key.clone(),
                            TypeOps::Union.apply(context.db, typ, &LuaType::Nil),
                        )
                    })
                    .collect(),
                object.get_index_access().to_vec(),
            ),
            _ => (BTreeMap::new(), Vec::new()),
        };
    LuaType::Object(LuaObjectType::new_with_fields(fields, index_access).into())
}

fn collect_index_access_from_type(typ: &LuaType, index_access: &mut Vec<(LuaType, LuaType)>) {
    match typ {
        LuaType::Object(object) => {
            index_access.extend(object.get_index_access().iter().cloned());
        }
        LuaType::MergedTable(merged_table) => {
            for component in merged_table.get_types() {
                collect_index_access_from_type(component, index_access);
            }
        }
        LuaType::TableOf(inner) => collect_index_access_from_type(inner, index_access),
        _ => {}
    }
}

// too complex
fn check_union_type_compact_union(
    context: &mut TypeCheckContext,
    source: &LuaType,
    compact_union: &LuaUnionType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    for compact_sub_type in compact_union.types() {
        check_general_type_compact(context, source, compact_sub_type, check_guard.next_level()?)?;
    }

    Ok(())
}
