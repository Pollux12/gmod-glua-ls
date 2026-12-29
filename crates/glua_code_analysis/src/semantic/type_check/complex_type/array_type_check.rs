use crate::{
    LuaMemberKey, LuaMemberOwner, LuaType, TypeCheckFailReason, TypeCheckResult, TypeOps,
    VariadicType, find_index_operations,
    semantic::type_check::{
        check_general_type_compact, type_check_context::TypeCheckContext,
        type_check_guard::TypeCheckGuard,
    },
};

pub fn check_array_type_compact(
    context: &mut TypeCheckContext,
    source_base: &LuaType,
    compact_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let source_base = if context.emmyrc.strict.array_index {
        TypeOps::Union.apply(context.db, source_base, &LuaType::Nil)
    } else {
        source_base.clone()
    };

    match compact_type {
        LuaType::Array(compact_array_type) => {
            return check_general_type_compact(
                context,
                &source_base,
                compact_array_type.get_base(),
                check_guard.next_level()?,
            );
        }
        LuaType::Tuple(tuple_type) => {
            for element_type in tuple_type.get_types() {
                let element_type = match element_type {
                    LuaType::Variadic(variadic) => match variadic.as_ref() {
                        VariadicType::Base(base) => base,
                        VariadicType::Multi(_) => element_type,
                    },
                    _ => element_type,
                };
                check_general_type_compact(
                    context,
                    &source_base,
                    element_type,
                    check_guard.next_level()?,
                )?;
            }

            return Ok(());
        }
        LuaType::TableConst(inst) => {
            let table_member_owner = LuaMemberOwner::Element(inst.clone());
            return check_array_type_compact_table(
                context,
                &source_base,
                table_member_owner,
                check_guard.next_level()?,
            );
        }
        LuaType::Object(compact_object) => {
            let compact_base = compact_object
                .cast_down_array_base(context.db)
                .ok_or(TypeCheckFailReason::TypeNotMatch)?;
            return check_general_type_compact(
                context,
                &source_base,
                &compact_base,
                check_guard.next_level()?,
            );
        }
        LuaType::Table => return Ok(()),
        LuaType::TableGeneric(compact_types) => {
            let (compact_key, compact_value) = match compact_types.as_slice() {
                [key, value] => (key, value),
                _ => return Err(TypeCheckFailReason::DonotCheck),
            };
            check_general_type_compact(
                context,
                &LuaType::Integer,
                compact_key,
                check_guard.next_level()?,
            )?;
            return check_general_type_compact(
                context,
                &source_base,
                compact_value,
                check_guard.next_level()?,
            );
        }
        LuaType::Any => return Ok(()),
        LuaType::Ref(_) | LuaType::Def(_) => {
            return check_array_type_compact_ref_def(
                context,
                &source_base,
                compact_type,
                check_guard.next_level()?,
            );
        }
        _ => {}
    }

    Err(TypeCheckFailReason::DonotCheck)
}

fn check_array_type_compact_ref_def(
    context: &mut TypeCheckContext,
    source_base: &LuaType,
    compact_type: &LuaType,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let Some(members) = find_index_operations(context.db, context.file_id, compact_type) else {
        return Err(TypeCheckFailReason::TypeNotMatch);
    };

    for member in &members {
        if let LuaMemberKey::ExprType(key_type) = &member.key
            && key_type.is_integer()
            && let Ok(()) =
                check_general_type_compact(context, source_base, &member.typ, check_guard)
        {
            return Ok(());
        }
    }

    Err(TypeCheckFailReason::TypeNotMatch)
}

/// Checks a table against a list. Its literal positions must run from 1 without
/// gaps, unless it also has entries at computed positions, which may fill them.
fn check_array_type_compact_table(
    context: &mut TypeCheckContext,
    source_base: &LuaType,
    table_owner: LuaMemberOwner,
    check_guard: TypeCheckGuard,
) -> TypeCheckResult {
    let member_index = context.db.get_member_index();

    let mut keys = member_index
        .get_member_keys(&table_owner)
        .collect::<Vec<_>>();
    keys.sort_unstable();
    let last_position = if keys.iter().any(|key| key.is_expr()) {
        i64::MAX
    } else {
        keys.len() as i64
    };

    for key in keys {
        match key {
            LuaMemberKey::Integer(position) if (1..=last_position).contains(position) => {}
            LuaMemberKey::ExprType(key_type) if matches!(key_type.as_ref(), LuaType::FloatConst(key) if key.fract() != 0.0) =>
            {
                return Err(TypeCheckFailReason::TypeNotMatch);
            }
            LuaMemberKey::ExprType(key_type) => check_general_type_compact(
                context,
                &LuaType::Integer,
                key_type,
                check_guard.next_level()?,
            )?,
            _ => return Err(TypeCheckFailReason::TypeNotMatch),
        }
        let member_type = member_index
            .get_member_item(&table_owner, key)
            .ok_or(TypeCheckFailReason::TypeNotMatch)?
            .resolve_type(context.db)
            .map_err(|_| TypeCheckFailReason::TypeNotMatch)?;
        check_general_type_compact(
            context,
            source_base,
            &member_type,
            check_guard.next_level()?,
        )?;
    }

    Ok(())
}
