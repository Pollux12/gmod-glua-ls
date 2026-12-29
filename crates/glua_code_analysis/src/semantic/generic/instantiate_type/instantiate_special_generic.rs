use std::{collections::BTreeMap, ops::Deref, vec};

use smol_str::SmolStr;

use crate::{
    DbIndex, LuaAliasCallKind, LuaAliasCallType, LuaArrayLen, LuaArrayType, LuaMemberInfo,
    LuaMemberKey, LuaObjectType, LuaTupleStatus, LuaTupleType, LuaType, TypeOps, VariadicType,
    get_member_map,
    semantic::{
        generic::key_type_to_member_key,
        member::{find_members, infer_raw_member_type},
        type_check,
    },
};

use super::{TypeSubstitutor, instantiate_type_generic};

pub fn instantiate_alias_call(
    db: &DbIndex,
    alias_call: &LuaAliasCallType,
    substitutor: &TypeSubstitutor,
) -> LuaType {
    let operand_exprs = alias_call.get_operands();
    let operands = operand_exprs
        .iter()
        .map(|it| instantiate_type_generic(db, it, substitutor))
        .collect::<Vec<_>>();

    match alias_call.get_call_kind() {
        LuaAliasCallKind::Sub => {
            if operands.len() != 2 {
                return LuaType::Unknown;
            }
            // If the type is `Union` with a single type, unwrap the `Union`
            TypeOps::Remove.apply(db, &operands[0], &operands[1])
        }
        LuaAliasCallKind::Add => {
            if operands.len() != 2 {
                return LuaType::Unknown;
            }

            TypeOps::Union.apply(db, &operands[0], &operands[1])
        }
        LuaAliasCallKind::KeyOf => {
            if operands.len() != 1 {
                return LuaType::Unknown;
            }

            let members = get_keyof_members(db, &operands[0]).unwrap_or_default();
            let member_key_types = members
                .iter()
                .filter_map(|m| match &m.key {
                    LuaMemberKey::Integer(i) => Some(LuaType::DocIntegerConst(*i)),
                    LuaMemberKey::Name(s) => Some(LuaType::DocStringConst(s.clone())),
                    _ => None,
                })
                .collect::<Vec<_>>();
            LuaType::Tuple(LuaTupleType::new(member_key_types, LuaTupleStatus::InferResolve).into())
        }
        // Conditional types are not handled here
        LuaAliasCallKind::Extends => {
            if operands.len() != 2 {
                return LuaType::Unknown;
            }

            let compact = type_check::check_type_compact(db, &operands[0], &operands[1]).is_ok();
            LuaType::BooleanConst(compact)
        }
        LuaAliasCallKind::Select => {
            if operands.len() != 2 {
                return LuaType::Unknown;
            }

            instantiate_select_call(&operands[0], &operands[1])
        }
        LuaAliasCallKind::Unpack => instantiate_unpack_call(db, &operands),
        LuaAliasCallKind::RawGet => {
            if operands.len() != 2 {
                return LuaType::Unknown;
            }

            let key = resolve_literal_operand(operand_exprs.get(1), substitutor)
                .unwrap_or_else(|| operands[1].clone());

            instantiate_rawget_call(db, &operands[0], &key)
        }
        LuaAliasCallKind::Index => {
            if operands.len() != 2 {
                return LuaType::Unknown;
            }

            let key = resolve_literal_operand(operand_exprs.get(1), substitutor)
                .unwrap_or_else(|| operands[1].clone());

            instantiate_index_call(db, &operands[0], &key)
        }
        LuaAliasCallKind::Merge => instantiate_merge_call(db, &operands),
        LuaAliasCallKind::Split => instantiate_split_call(&operands),
        LuaAliasCallKind::GlobalValue => {
            LuaType::Call(LuaAliasCallType::new(LuaAliasCallKind::GlobalValue, operands).into())
        }
    }
}

fn instantiate_merge_call(db: &DbIndex, operands: &[LuaType]) -> LuaType {
    if operands.len() != 2 {
        return LuaType::Unknown;
    }

    let left_members = find_members(db, &operands[0]);
    let right_members = find_members(db, &operands[1]);
    if left_members.is_none() && right_members.is_none() {
        return LuaType::Unknown;
    }

    let mut left_map: BTreeMap<_, _> = BTreeMap::new();
    for member in left_members.unwrap_or_default() {
        left_map.entry(member.key).or_insert(member.typ);
    }

    let mut right_map: BTreeMap<_, _> = BTreeMap::new();
    for member in right_members.unwrap_or_default() {
        right_map.entry(member.key).or_insert(member.typ);
    }

    let left_index = take_open_index(&operands[0], &mut left_map);
    let mut index_access = take_open_index(&operands[1], &mut right_map);
    for (key, value) in left_index {
        if !index_access.iter().any(|(taken, _)| *taken == key) {
            index_access.push((key, value));
        }
    }

    let mut fields = left_map;
    for (k, v) in right_map {
        fields.insert(k, v);
    }

    LuaType::Object(LuaObjectType::new_with_fields(fields, index_access).into())
}

/// The keys `operand` holds without naming each, with their value types.
/// Tuple enumeration describes the open tail as an integer field, which is
/// taken out of `fields` to keep it readable by both indexing and RawGet.
fn take_open_index(
    operand: &LuaType,
    fields: &mut BTreeMap<LuaMemberKey, LuaType>,
) -> Vec<(LuaType, LuaType)> {
    match operand {
        LuaType::Object(object) => object.get_index_access().to_vec(),
        LuaType::Tuple(_) => fields
            .remove(&LuaMemberKey::ExprType(Box::new(LuaType::Integer)))
            .map(|tail| (LuaType::Integer, tail))
            .into_iter()
            .collect(),
        _ => Vec::new(),
    }
}

fn resolve_literal_operand(
    operand: Option<&LuaType>,
    substitutor: &TypeSubstitutor,
) -> Option<LuaType> {
    match operand {
        Some(LuaType::TplRef(tpl_ref)) | Some(LuaType::ConstTplRef(tpl_ref)) => {
            substitutor.get_raw_type(tpl_ref.get_tpl_id()).cloned()
        }
        _ => None,
    }
}

#[derive(Debug)]
enum NumOrLen {
    Num(i64),
    Len,
    LenUnknown,
}

fn instantiate_select_call(source: &LuaType, index: &LuaType) -> LuaType {
    let num_or_len = match index {
        LuaType::DocIntegerConst(i) => {
            if *i == 0 {
                return LuaType::Unknown;
            }
            NumOrLen::Num(*i)
        }
        LuaType::IntegerConst(i) => {
            if *i == 0 {
                return LuaType::Unknown;
            }
            NumOrLen::Num(*i)
        }
        LuaType::DocStringConst(s) => {
            if s.as_str() == "#" {
                NumOrLen::Len
            } else {
                NumOrLen::LenUnknown
            }
        }
        LuaType::StringConst(s) => {
            if s.as_str() == "#" {
                NumOrLen::Len
            } else {
                NumOrLen::LenUnknown
            }
        }
        _ => return LuaType::Unknown,
    };

    let multi_return = if let LuaType::Variadic(multi) = source {
        multi.deref()
    } else {
        &VariadicType::Base(source.clone())
    };

    match num_or_len {
        NumOrLen::Num(i) => match multi_return {
            VariadicType::Base(_) => LuaType::Variadic(multi_return.clone().into()),
            VariadicType::Multi(_) => {
                let Some(total_len) = multi_return.get_min_len() else {
                    return source.clone();
                };

                let start = if i < 0 { total_len as i64 + i } else { i - 1 };
                if start < 0 || start >= (total_len as i64) {
                    return source.clone();
                }

                let multi = multi_return.get_new_variadic_from(start as usize);
                LuaType::Variadic(multi.into())
            }
        },
        NumOrLen::Len => {
            let len = multi_return.get_min_len();
            if let Some(len) = len {
                LuaType::IntegerConst(len as i64)
            } else {
                LuaType::Integer
            }
        }
        NumOrLen::LenUnknown => LuaType::Integer,
    }
}

fn instantiate_unpack_call(db: &DbIndex, operands: &[LuaType]) -> LuaType {
    if operands.is_empty() {
        return LuaType::Unknown;
    }

    let need_unpack_type = &operands[0];
    let mut start = -1;
    // todo use end
    #[allow(unused)]
    let mut end = -1;
    if operands.len() > 1 {
        if let LuaType::DocIntegerConst(i) = &operands[1] {
            start = *i - 1;
        } else if let LuaType::IntegerConst(i) = &operands[1] {
            start = *i - 1;
        }
    }

    #[allow(unused)]
    if operands.len() > 2 {
        if let LuaType::DocIntegerConst(i) = &operands[2] {
            end = *i;
        } else if let LuaType::IntegerConst(i) = &operands[2] {
            end = *i;
        }
    }

    match &need_unpack_type {
        LuaType::Tuple(tuple) => {
            let mut types = tuple.get_types().to_vec();
            if start > 0 {
                if start as usize > types.len() {
                    return LuaType::Unknown;
                }

                if start < types.len() as i64 {
                    types = types[start as usize..].to_vec();
                }
            }

            LuaType::Variadic(VariadicType::Multi(types).into())
        }
        LuaType::Array(array_type) => LuaType::Variadic(
            VariadicType::Base(TypeOps::Union.apply(db, array_type.get_base(), &LuaType::Nil))
                .into(),
        ),
        LuaType::TableGeneric(table) => {
            if table.len() != 2 {
                return LuaType::Unknown;
            }

            let value = table[1].clone();
            LuaType::Variadic(
                VariadicType::Base(TypeOps::Union.apply(db, &value, &LuaType::Nil)).into(),
            )
        }
        LuaType::Unknown | LuaType::Any => LuaType::Unknown,
        _ => {
            // This fallback walks the member map; it can be expensive.
            let mut multi_types = vec![];
            let members = match get_member_map(db, need_unpack_type) {
                Some(members) => members,
                None => return LuaType::Unknown,
            };

            for i in 1..10 {
                let member_key = LuaMemberKey::Integer(i);
                if let Some(member_info) = members.get(&member_key) {
                    multi_types.push(
                        member_info
                            .iter()
                            .map(|sub_member_info| sub_member_info.typ.clone())
                            .reduce(|left, right| TypeOps::Union.apply(db, &left, &right))
                            // Nothing to union: pin the escape value, not the seed.
                            .unwrap_or(LuaType::Unknown),
                    );
                } else {
                    break;
                }
            }
            let open = members
                .iter()
                .filter(|(key, _)| {
                    matches!(
                        key,
                        LuaMemberKey::ExprType(t)
                            if matches!(t.as_ref(), LuaType::Integer | LuaType::Number)
                    )
                })
                .flat_map(|(_, infos)| infos.iter().map(|info| info.typ.clone()))
                .chain(object_index_values(need_unpack_type))
                .reduce(|left, right| TypeOps::Union.apply(db, &left, &right));
            if let Some(open) = open {
                multi_types.push(LuaType::Variadic(
                    VariadicType::Base(TypeOps::Union.apply(db, &open, &LuaType::Nil)).into(),
                ));
            }

            LuaType::Variadic(VariadicType::Multi(multi_types).into())
        }
    }
}

/// The values an object holds under integer keys it does not name.
fn object_index_values(typ: &LuaType) -> impl Iterator<Item = LuaType> + '_ {
    let index_access = match typ {
        LuaType::Object(object) => object.get_index_access(),
        _ => &[],
    };
    index_access
        .iter()
        .filter(|(key, _)| matches!(key, LuaType::Integer | LuaType::Number))
        .map(|(_, value)| value.clone())
}

fn instantiate_rawget_call(db: &DbIndex, owner: &LuaType, key: &LuaType) -> LuaType {
    let member_key = match key {
        LuaType::DocStringConst(s) => LuaMemberKey::Name(s.clone()),
        LuaType::StringConst(s) => LuaMemberKey::Name(s.clone()),
        LuaType::DocIntegerConst(i) => LuaMemberKey::Integer(*i),
        LuaType::IntegerConst(i) => LuaMemberKey::Integer(*i),
        _ => return LuaType::Unknown,
    };

    infer_raw_member_type(db, None, owner, &member_key).unwrap_or(LuaType::Unknown)
}

fn instantiate_index_call(db: &DbIndex, owner: &LuaType, key: &LuaType) -> LuaType {
    if let LuaType::Variadic(variadic) = owner {
        match variadic.deref() {
            VariadicType::Base(base) => {
                return base.clone();
            }
            VariadicType::Multi(types) => {
                if let LuaType::IntegerConst(key) | LuaType::DocIntegerConst(key) = key {
                    return types.get(*key as usize).cloned().unwrap_or(LuaType::Never);
                }
            }
        }
    }

    if let Some(member_key) = key_type_to_member_key(key) {
        infer_raw_member_type(db, None, owner, &member_key).unwrap_or(LuaType::Never)
    } else {
        LuaType::Never
    }
}

pub fn get_keyof_members(db: &DbIndex, prefix_type: &LuaType) -> Option<Vec<LuaMemberInfo>> {
    match prefix_type {
        LuaType::Variadic(variadic) => match variadic.deref() {
            VariadicType::Base(base) => Some(vec![LuaMemberInfo {
                property_owner_id: None,
                key: LuaMemberKey::Integer(0),
                typ: base.clone(),
                feature: None,
                overload_index: None,
            }]),
            VariadicType::Multi(types) => {
                let mut members = Vec::new();
                for (idx, typ) in types.iter().enumerate() {
                    members.push(LuaMemberInfo {
                        property_owner_id: None,
                        key: LuaMemberKey::Integer(idx as i64),
                        typ: typ.clone(),
                        feature: None,
                        overload_index: None,
                    });
                }

                Some(members)
            }
        },
        _ => find_members(db, prefix_type),
    }
}

/// When both `Sep` and `Str` are string constants, splits `Str` by `Sep` and returns a tuple of
/// `StringConst` elements. Falls back to `string[]` when either operand is not a known constant.
fn instantiate_split_call(operands: &[LuaType]) -> LuaType {
    let string_array =
        || LuaType::Array(LuaArrayType::new(LuaType::String, LuaArrayLen::None).into());

    if operands.len() < 2 {
        return LuaType::Unknown;
    }

    let sep = match &operands[0] {
        LuaType::DocStringConst(s) | LuaType::StringConst(s) => s.as_str().to_owned(),
        _ => return string_array(),
    };

    if sep.is_empty() {
        return string_array();
    }

    let str_val = match &operands[1] {
        LuaType::DocStringConst(s) | LuaType::StringConst(s) => s.as_str().to_owned(),
        _ => return string_array(),
    };

    let parts: Vec<LuaType> = str_val
        .split(sep.as_str())
        .map(|part| LuaType::StringConst(SmolStr::new(part).into()))
        .collect();

    LuaType::Tuple(LuaTupleType::new(parts, LuaTupleStatus::InferResolve).into())
}
