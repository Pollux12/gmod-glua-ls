use rustc_hash::FxHashMap as HashMap;
use std::collections::hash_map::Entry;

use crate::{
    LuaMemberKey, LuaMemberOwner, LuaObjectType, LuaTupleType, LuaType, RenderLevel,
    TypeCheckFailReason, TypeCheckResult, check_type_compact, humanize_type,
    semantic::{
        member::{
            MetatableIndexField, find_filled_field, find_members, member_key_as_type,
            member_key_matches_type,
        },
        type_check::{
            check_general_type_compact, type_check_context::TypeCheckContext,
            type_check_guard::TypeCheckGuard,
        },
    },
};

pub fn check_object_type_compact(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    compact_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    match compact_type {
        LuaType::Object(compact_object) => {
            return check_object_type_compact_object_type(
                context,
                source_object,
                compact_object,
                check_guard.next_level()?,
            );
        }
        LuaType::TableConst(inst) => {
            return check_object_type_compact_table_const(
                context,
                source_object,
                inst,
                check_guard.next_level()?,
            );
        }
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            return check_object_type_compact_type_ref(
                context,
                source_object,
                type_id,
                check_guard.next_level()?,
            );
        }
        LuaType::Tuple(compact_tuple) => {
            return check_object_type_compact_tuple(
                context,
                source_object,
                compact_tuple,
                check_guard.next_level()?,
            );
        }
        LuaType::Array(array_type) => {
            return check_object_type_compact_array(
                context,
                source_object,
                array_type.get_base(),
                check_guard.next_level()?,
            );
        }
        LuaType::TableGeneric(params) => {
            return check_object_type_compact_table_generic(
                context,
                source_object,
                params,
                check_guard.next_level()?,
            );
        }
        LuaType::Table => return Ok(()),
        _ => {}
    }

    Err(TypeCheckFailReason::DonotCheck)
}

/// A `table<K, V>` holds `V` under every key it has, so each field whose key
/// `K` admits and each indexed value of the object must accept `V`, and each
/// index key must accept `K`. A field whose key `K` excludes is never there:
/// fine when optional, unmet when required.
fn check_object_type_compact_table_generic(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    params: &[LuaType],
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let key_type = params.first().unwrap_or(&LuaType::Any);
    let value_type = params.get(1).unwrap_or(&LuaType::Any);
    for (field_key, field_type) in source_object.get_fields() {
        let admitted = member_key_as_type(field_key)
            .is_some_and(|field_key| check_type_compact(context.db, key_type, &field_key).is_ok());
        if admitted {
            check_general_type_compact(context, field_type, value_type, check_guard.next_level()?)?;
        } else if !(field_type.is_nullable() || field_type.is_any()) {
            return Err(TypeCheckFailReason::TypeNotMatch);
        }
    }
    for (index_key, index_value) in source_object.get_index_access() {
        check_general_type_compact(context, index_key, key_type, check_guard.next_level()?)?;
        check_general_type_compact(context, index_value, value_type, check_guard.next_level()?)?;
    }
    Ok(())
}

fn check_object_type_compact_object_type(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    compact_object: &LuaObjectType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let source_members = source_object.get_fields();
    let compact_members = compact_object.get_fields();

    for (key, source_type) in source_members {
        let compact_type = match compact_members.get(key) {
            Some(t) => t,
            None => {
                if source_type.is_nullable() || source_type.is_any() {
                    continue;
                } else {
                    return Err(TypeCheckFailReason::TypeNotMatch);
                }
            }
        };
        check_general_type_compact(
            context,
            source_type,
            compact_type,
            check_guard.next_level()?,
        )?;
    }

    check_object_index_access_compact_object(context, source_object, compact_object, check_guard)?;

    Ok(())
}

fn check_object_index_access_compact_object(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    compact_object: &LuaObjectType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    for (key_type, source_type) in source_object.get_index_access() {
        for (compact_key, compact_type) in compact_object.get_fields() {
            if source_object.get_fields().contains_key(compact_key) {
                continue;
            }

            if member_key_matches_type(context.db, key_type, compact_key) {
                let Some(compact_key_type) = member_key_type_for_index(compact_key) else {
                    continue;
                };
                check_member_value(
                    context,
                    compact_key,
                    Some(&compact_key_type),
                    source_type,
                    compact_type,
                    check_guard,
                )?;
            }
        }

        for (compact_key_type, compact_type) in compact_object.get_index_access() {
            if !index_key_types_may_overlap(
                context,
                key_type,
                compact_key_type,
                check_guard.next_level()?,
            )? {
                continue;
            }

            check_general_type_compact(
                context,
                source_type,
                compact_type,
                check_guard.next_level()?,
            )?;
        }
    }

    Ok(())
}

fn index_key_types_may_overlap(
    context: &mut TypeCheckContext,
    source_key_type: &LuaType,
    compact_key_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> Result<bool, TypeCheckFailReason> {
    if let Some(is_match) = exact_literal_key_type_match(source_key_type, compact_key_type) {
        return Ok(is_match);
    }

    match check_general_type_compact(
        context,
        source_key_type,
        compact_key_type,
        check_guard.next_level()?,
    ) {
        Ok(_) => Ok(true),
        Err(err) if err.is_type_not_match() => {
            match check_general_type_compact(
                context,
                compact_key_type,
                source_key_type,
                check_guard.next_level()?,
            ) {
                Ok(_) => Ok(true),
                Err(err) if err.is_type_not_match() => Ok(false),
                Err(err) => Err(err),
            }
        }
        Err(err) => Err(err),
    }
}

fn exact_literal_key_type_match(left: &LuaType, right: &LuaType) -> Option<bool> {
    match (left, right) {
        (LuaType::StringConst(left), LuaType::StringConst(right))
        | (LuaType::StringConst(left), LuaType::DocStringConst(right))
        | (LuaType::DocStringConst(left), LuaType::StringConst(right))
        | (LuaType::DocStringConst(left), LuaType::DocStringConst(right)) => Some(left == right),
        (LuaType::IntegerConst(left), LuaType::IntegerConst(right))
        | (LuaType::IntegerConst(left), LuaType::DocIntegerConst(right))
        | (LuaType::DocIntegerConst(left), LuaType::IntegerConst(right))
        | (LuaType::DocIntegerConst(left), LuaType::DocIntegerConst(right)) => Some(left == right),
        (LuaType::BooleanConst(left), LuaType::BooleanConst(right))
        | (LuaType::BooleanConst(left), LuaType::DocBooleanConst(right))
        | (LuaType::DocBooleanConst(left), LuaType::BooleanConst(right))
        | (LuaType::DocBooleanConst(left), LuaType::DocBooleanConst(right)) => Some(left == right),
        _ => None,
    }
}

struct TypeMembers {
    map: HashMap<LuaMemberKey, LuaType>,
    index_keys: Vec<LuaMemberKey>,
}

fn collect_type_members(
    context: &TypeCheckContext,
    type_id: &crate::LuaTypeDeclId,
    collect_index_keys: bool,
) -> Option<TypeMembers> {
    let type_members = find_members(context.db, &LuaType::Ref(type_id.clone()))?;

    // Build a merged view of class members (including supertypes). When the same key appears
    // multiple times (override), keep the first one (subclass wins).
    let mut map: HashMap<LuaMemberKey, LuaType> = HashMap::default();
    let mut index_keys: Vec<LuaMemberKey> = Vec::new();
    if collect_index_keys {
        index_keys.reserve(type_members.len());
    }

    for member in type_members {
        let key = member.key;
        let typ = member.typ;

        if let Entry::Vacant(entry) = map.entry(key) {
            if collect_index_keys {
                index_keys.push(entry.key().clone());
            }
            entry.insert(typ);
        }
    }

    Some(TypeMembers { map, index_keys })
}

fn check_member_value(
    context: &mut TypeCheckContext,
    key: &LuaMemberKey,
    key_type_for_display: Option<&LuaType>,
    source_type: &LuaType,
    member_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    match check_general_type_compact(context, source_type, member_type, check_guard.next_level()?) {
        Ok(_) => Ok(()),
        Err(TypeCheckFailReason::TypeNotMatch) => {
            let mut key_display = key.to_path();
            if key_display.is_empty() {
                if let Some(key_type_for_display) = key_type_for_display {
                    key_display =
                        humanize_type(context.db, key_type_for_display, RenderLevel::Simple);
                }
            }

            Err(TypeCheckFailReason::TypeNotMatchWithReason(
                format!(
                    "member {key} not match, expect {typ}, but got {got}",
                    key = key_display,
                    typ = humanize_type(context.db, source_type, RenderLevel::Simple),
                    got = humanize_type(context.db, member_type, RenderLevel::Simple)
                )
                .to_string(),
            ))
        }
        Err(e) => Err(e),
    }
}

fn member_key_type_for_index(member_key: &LuaMemberKey) -> Option<LuaType> {
    match member_key {
        LuaMemberKey::Integer(i) => Some(LuaType::IntegerConst(*i)),
        LuaMemberKey::Name(name) => Some(LuaType::StringConst(name.clone())),
        LuaMemberKey::ExprType(typ) => Some(typ.as_ref().clone()),
        LuaMemberKey::None => None,
    }
}

/// The value an integer slot receives from the literal's trailing call or
/// `...`, which fills every slot from its own position onward. The analyzer
/// binds the spread to the trailing field's member.
fn trailing_spread_slot_type(
    context: &TypeCheckContext,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
) -> Option<LuaType> {
    let LuaMemberKey::Integer(slot) = key else {
        return None;
    };
    let db = context.db;
    db.get_member_index()
        .get_members(owner)?
        .into_iter()
        .find_map(|member| {
            let LuaMemberKey::Integer(start) = member.get_key() else {
                return None;
            };
            let offset = usize::try_from(slot.checked_sub(*start)?).ok()?;
            let Some(LuaType::Variadic(spread)) = context.member_type(member.get_id()) else {
                return None;
            };
            spread.get_type(offset).cloned()
        })
}

fn check_object_type_compact_table_const(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    table_range: &crate::InFiled<rowan::TextRange>,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let db = context.db;
    let member_owner = LuaMemberOwner::Element(table_range.clone());
    let member_index = db.get_member_index();
    let source_fields = source_object.get_fields();

    for (key, source_type) in source_fields {
        let member_item = match member_index.get_member_item(&member_owner, key) {
            Some(member_item) => member_item,
            None => {
                if let Some(slot_type) = trailing_spread_slot_type(context, &member_owner, key) {
                    check_member_value(context, key, None, source_type, &slot_type, check_guard)?;
                    continue;
                }
                match find_filled_field(db, table_range, key) {
                    MetatableIndexField::Present(typ) => {
                        check_member_value(context, key, None, source_type, &typ, check_guard)?;
                        continue;
                    }
                    MetatableIndexField::Unknown => continue,
                    MetatableIndexField::Absent => {}
                }
                if db.get_metatable_index().get(table_range).is_some()
                    && let Some(member) = crate::semantic::member::find_members_with_key(
                        db,
                        &LuaType::TableConst(table_range.clone()),
                        key.clone(),
                        false,
                    )
                    .and_then(|members| members.into_iter().next())
                {
                    check_member_value(context, key, None, source_type, &member.typ, check_guard)?;
                    continue;
                }
                if source_type.is_nullable() || source_type.is_any() {
                    continue;
                } else {
                    return Err(TypeCheckFailReason::TypeNotMatchWithReason(
                        format!("missing member {key}", key = key.to_path()).to_string(),
                    ));
                }
            }
        };
        let member_type = match context.resolve_member_item_type(member_item) {
            Ok(LuaType::Variadic(spread)) => match spread.get_type(0) {
                Some(first) => first.clone(),
                None => continue,
            },
            Ok(t) => t,
            _ => {
                continue;
            }
        };

        check_member_value(context, key, None, source_type, &member_type, check_guard)?;
    }

    if source_object.get_index_access().is_empty() {
        return Ok(());
    }

    let members = member_index.get_members(&member_owner).unwrap_or_default();
    for (key_type, source_type) in source_object.get_index_access() {
        for member in &members {
            let member = *member;
            if source_fields.contains_key(member.get_key()) {
                continue;
            }
            let Some(member_key_type) = member_key_type_for_index(member.get_key()) else {
                continue;
            };

            let key_match = match check_general_type_compact(
                context,
                key_type,
                &member_key_type,
                check_guard.next_level()?,
            ) {
                Ok(_) => true,
                Err(err) => {
                    if err.is_type_not_match() {
                        false
                    } else {
                        return Err(err);
                    }
                }
            };

            if !key_match {
                continue;
            }

            let member_type = match context.member_type(member.get_id()) {
                Some(typ) => typ,
                None => continue,
            };

            check_member_value(
                context,
                member.get_key(),
                Some(&member_key_type),
                source_type,
                &member_type,
                check_guard,
            )?;
            break;
        }
    }

    Ok(())
}

fn check_object_type_compact_type_ref(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    type_id: &crate::LuaTypeDeclId,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let source_fields = source_object.get_fields();
    let has_index_access = !source_object.get_index_access().is_empty();

    let Some(type_members) = collect_type_members(context, type_id, has_index_access) else {
        return Ok(());
    };

    for (key, source_type) in source_fields {
        let Some(member_type) = type_members.map.get(key) else {
            if source_type.is_nullable() || source_type.is_any() {
                continue;
            }

            return Err(TypeCheckFailReason::TypeNotMatchWithReason(
                format!("missing member {key}", key = key.to_path()).to_string(),
            ));
        };

        check_member_value(context, key, None, source_type, member_type, check_guard)?;
    }

    if !has_index_access {
        return Ok(());
    }

    for (key_type, source_type) in source_object.get_index_access() {
        for member_key in &type_members.index_keys {
            if source_fields.contains_key(member_key) {
                continue;
            }

            let Some(member_key_type) = member_key_type_for_index(member_key) else {
                continue;
            };

            let key_match = match check_general_type_compact(
                context,
                key_type,
                &member_key_type,
                check_guard.next_level()?,
            ) {
                Ok(_) => true,
                Err(err) if err.is_type_not_match() => false,
                Err(err) => return Err(err),
            };

            if !key_match {
                continue;
            }

            let Some(member_type) = type_members.map.get(member_key) else {
                continue;
            };

            check_member_value(
                context,
                member_key,
                Some(&member_key_type),
                source_type,
                member_type,
                check_guard,
            )?;
            break;
        }
    }

    Ok(())
}

fn check_object_type_compact_tuple(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    tuple_type: &LuaTupleType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let source_members = source_object.get_fields();
    for (source_key, source_type) in source_members {
        let idx = match source_key {
            LuaMemberKey::Integer(i) => i - 1,
            _ => {
                if source_type.is_nullable() || source_type.is_any() {
                    continue;
                } else {
                    return Err(TypeCheckFailReason::TypeNotMatch);
                }
            }
        };

        if idx < 0 {
            continue;
        }

        let idx = idx as usize;
        let tuple_member_type = match tuple_type.get_type(idx) {
            Some(t) => t,
            None => {
                if source_type.is_nullable() || source_type.is_any() {
                    continue;
                } else {
                    return Err(TypeCheckFailReason::TypeNotMatch);
                }
            }
        };

        check_general_type_compact(
            context,
            source_type,
            tuple_member_type,
            check_guard.next_level()?,
        )?;
    }

    Ok(())
}

fn check_object_type_compact_array(
    context: &mut TypeCheckContext,
    source_object: &LuaObjectType,
    array: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let index_access = source_object.get_index_access();
    if index_access.is_empty() {
        return Err(TypeCheckFailReason::TypeNotMatch);
    }
    for (key, source_type) in index_access {
        if !key.is_integer() {
            continue;
        }
        match check_general_type_compact(context, source_type, array, check_guard.next_level()?) {
            Ok(_) => {
                return Ok(());
            }
            Err(e) if e.is_type_not_match() => {}
            Err(e) => {
                return Err(e);
            }
        }
    }
    Err(TypeCheckFailReason::TypeNotMatch)
}
