use std::borrow::Cow;
use std::mem::discriminant;

use rustc_hash::FxHashSet;

use super::{
    LuaArrayType, LuaFunctionType, LuaGenericType, LuaIntersectionType, LuaMergedTableType,
    LuaObjectType, LuaTableGenericType, LuaTupleType, LuaType, LuaUnionType, VariadicType,
};
use crate::{DbIndex, LuaMemberInfo, LuaMemberOwner};

/// `member`, one of a value of type `table`, as a record copied from the value
/// keeps it: with a plain table for each record in it that was itself copied
/// from the member's owner. Followed through, such a record would nest one level
/// deeper each time it is copied.
///
/// The owner of a member that holds a record joins `holders`, for the copy's
/// [`LuaType::with_holders`].
pub(crate) fn copy_member<'a>(
    db: &DbIndex,
    table: &LuaType,
    member: &'a LuaMemberInfo,
    holders: &mut Vec<LuaMemberOwner>,
) -> Cow<'a, LuaType> {
    if !holds_record(&member.typ) {
        return Cow::Borrowed(&member.typ);
    }
    let Some(owner) = member.owner(db, table) else {
        return Cow::Borrowed(&member.typ);
    };
    let copied = without_copies_of(&member.typ, &owner);
    if !holders.contains(&owner) {
        holders.push(owner);
    }
    copied
}

/// `member`, one of a value of type `table`, as a loop over the value yields it:
/// a record that holds another is one copied from the member's owner, as in
/// [`copy_member`].
pub(crate) fn yield_member<'a>(
    db: &DbIndex,
    table: &LuaType,
    member: &'a LuaMemberInfo,
) -> Cow<'a, LuaType> {
    if !nests_record(&member.typ) {
        return Cow::Borrowed(&member.typ);
    }
    member
        .owner(db, table)
        .map_or(Cow::Borrowed(&member.typ), |owner| {
            Cow::Owned(yielded_from(&member.typ, &owner))
        })
}

fn yielded_from(typ: &LuaType, owner: &LuaMemberOwner) -> LuaType {
    match typ {
        LuaType::Union(_) => map_parts(typ, |part| yielded_from(part, owner)),
        LuaType::Object(_) if !nests_record(typ) => typ.clone(),
        LuaType::Object(_) => {
            let holders = [typ.get_holders(), std::slice::from_ref(owner)].concat();
            map_parts(typ, |part| without_copies_of(part, owner).into_owned()).with_holders(holders)
        }
        _ => without_copies_of(typ, owner).into_owned(),
    }
}

/// `typ`, a value given to the call at `site`, as the type that call makes
/// holds it: with a plain table or function for each alternative of it that the
/// call made. What `typ` was copied from joins `holders`, for the
/// [`LuaType::with_holders`] of the type made.
///
/// Holders only gather, so which alternatives are plain does not depend on the
/// order the calls that hold one another are evaluated in.
pub(crate) fn hold_in_call(
    typ: &LuaType,
    site: &LuaMemberOwner,
    holders: &mut Vec<LuaMemberOwner>,
) -> LuaType {
    if let LuaType::Union(_) | LuaType::Variadic(_) = typ {
        return map_parts(typ, |part| hold_in_call(part, site, holders));
    }
    let known = holders.len();
    collect_holders(typ, holders, &mut FxHashSet::default());
    if !holders[known..].contains(site) {
        return typ.clone();
    }
    match typ {
        LuaType::DocFunction(_) => LuaType::Function,
        LuaType::Generic(generic) => generic.get_base_type(),
        _ => LuaType::Table,
    }
}

/// Whether `typ`, or a type it is a union of, holds others by value.
pub(crate) fn holds_by_value(typ: &LuaType) -> bool {
    match typ {
        LuaType::Union(_) | LuaType::Variadic(_) => any_part(typ, holds_by_value),
        LuaType::DocFunction(_) => true,
        _ => any_part(typ, |_| true),
    }
}

/// Adds what `typ` and the types in it were copied from to `holders`. A type
/// that several hold is one allocation, which `visited` looks into once.
fn collect_holders(
    typ: &LuaType,
    holders: &mut Vec<LuaMemberOwner>,
    visited: &mut FxHashSet<*const LuaType>,
) {
    if !visited.insert(typ) {
        return;
    }
    holders.extend_from_slice(typ.get_holders());
    any_part(typ, |part| {
        collect_holders(part, holders, visited);
        false
    });
}

/// `left` and `right`, which differ, as one type if they do so only in what the
/// types in them were copied from.
pub(crate) fn merge_copies(left: &LuaType, right: &LuaType) -> Option<LuaType> {
    if discriminant(left) != discriminant(right) || !(is_copy(left) || is_copy(right)) {
        return None;
    }
    let (left_parts, right_parts) = (parts(left), parts(right));
    if left_parts.len() != right_parts.len() {
        return None;
    }
    let holders = [left.get_holders(), right.get_holders()].concat();
    Some(match (left, right) {
        (LuaType::Object(record), LuaType::Object(other)) => {
            if !record.get_fields().keys().eq(other.get_fields().keys()) {
                return None;
            }
            let merged = merge_each(&left_parts, &right_parts)?;
            map_parts(left, in_turn(merged)).with_holders(holders)
        }
        (LuaType::MergedTable(_), _) => {
            let merged = merge_sets(&left_parts, right_parts)?;
            LuaType::MergedTable(LuaMergedTableType::new(merged).into())
        }
        (LuaType::Union(union), _) => {
            let merged = if union.types().all(LuaUnionType::is_order_insensitive_member) {
                merge_sets(&left_parts, right_parts)?
            } else {
                merge_each(&left_parts, &right_parts)?
            };
            LuaType::Union(LuaUnionType::from_vec(merged).into())
        }
        _ => {
            let merged = merge_each(&left_parts, &right_parts)?;
            let right_parts = right_parts.into_iter().cloned().collect();
            let alike = map_parts(left, in_turn(right_parts));
            if alike.with_holders(right.get_holders().to_vec()) != *right {
                return None;
            }
            map_parts(left, in_turn(merged)).with_holders(holders)
        }
    })
}

/// [`merge_copies`] of each two of `types` it makes one, in the place of the
/// first.
pub(crate) fn merge_copies_among(types: &mut Vec<LuaType>) {
    let mut at = 0;
    while at < types.len() {
        let merged = is_copy(&types[at])
            .then(|| {
                let mut others = types.iter().enumerate().filter(|(other, _)| *other != at);
                others.find_map(|(other, typ)| Some((other, merge_copies(typ, &types[at])?)))
            })
            .flatten();
        match merged {
            Some((other, merged)) => {
                types[at.min(other)] = merged;
                types.remove(at.max(other));
            }
            None => at += 1,
        }
    }
}

fn merge_alike(left: &LuaType, right: &LuaType) -> Option<LuaType> {
    if left == right {
        return Some(left.clone());
    }
    merge_copies(left, right)
}

fn merge_each(left: &[&LuaType], right: &[&LuaType]) -> Option<Vec<LuaType>> {
    left.iter()
        .zip(right)
        .map(|(left, right)| merge_alike(left, right))
        .collect()
}

/// [`merge_each`] of two sets, whatever order each is in.
fn merge_sets(left: &[&LuaType], mut right: Vec<&LuaType>) -> Option<Vec<LuaType>> {
    left.iter()
        .map(|left| {
            let (at, merged) = right
                .iter()
                .enumerate()
                .find_map(|(at, right)| Some((at, merge_alike(left, right)?)))?;
            right.swap_remove(at);
            Some(merged)
        })
        .collect()
}

/// Whether `typ` has a record in it by value, as against a table it names.
fn holds_record(typ: &LuaType) -> bool {
    matches!(typ, LuaType::Object(_)) || any_part(typ, holds_record)
}

/// Whether `typ` has a type in it that names what it was copied from.
fn is_copy(typ: &LuaType) -> bool {
    !typ.get_holders().is_empty() || any_part(typ, is_copy)
}

/// Whether `typ`, or a type it is a union of, has a record in it at some depth.
fn nests_record(typ: &LuaType) -> bool {
    match typ {
        LuaType::Union(union) => union.types().any(nests_record),
        _ => any_part(typ, holds_record),
    }
}

/// Whether `typ` has a record in it that was copied from `owner`.
fn holds_copy_of(typ: &LuaType, owner: &LuaMemberOwner) -> bool {
    is_copy_of(typ, owner) || any_part(typ, |part| holds_copy_of(part, owner))
}

fn is_copy_of(typ: &LuaType, owner: &LuaMemberOwner) -> bool {
    matches!(typ, LuaType::Object(_)) && typ.get_holders().contains(owner)
}

/// `typ` with a plain table for each record in it copied from `owner`.
fn without_copies_of<'a>(typ: &'a LuaType, owner: &LuaMemberOwner) -> Cow<'a, LuaType> {
    if is_copy_of(typ, owner) {
        Cow::Owned(LuaType::Table)
    } else if holds_copy_of(typ, owner) {
        Cow::Owned(map_parts(typ, |part| {
            without_copies_of(part, owner).into_owned()
        }))
    } else {
        Cow::Borrowed(typ)
    }
}

fn parts(typ: &LuaType) -> Vec<&LuaType> {
    let mut parts = Vec::new();
    any_part(typ, |part| {
        parts.push(part);
        false
    });
    parts
}

/// Whether `is_wanted` of a type that `typ` has directly in it by value.
fn any_part<'a>(typ: &'a LuaType, mut is_wanted: impl FnMut(&'a LuaType) -> bool) -> bool {
    match typ {
        LuaType::Object(record) => {
            record.get_fields().values().any(&mut is_wanted)
                || record
                    .get_index_access()
                    .iter()
                    .any(|(key, value)| is_wanted(key) || is_wanted(value))
        }
        LuaType::Union(union) => union.types().any(is_wanted),
        LuaType::Intersection(intersection) => intersection.get_types().iter().any(is_wanted),
        LuaType::Array(array) => is_wanted(array.get_base()),
        LuaType::Tuple(tuple) => tuple.get_types().iter().any(is_wanted),
        LuaType::MergedTable(merged) => merged.get_types().iter().any(is_wanted),
        LuaType::TableGeneric(params) => params.iter().any(is_wanted),
        LuaType::Generic(generic) => generic.get_params().iter().any(is_wanted),
        LuaType::DocFunction(function) => {
            let mut params = function
                .get_params()
                .iter()
                .filter_map(|(_, typ)| typ.as_ref());
            params.any(&mut is_wanted) || is_wanted(function.get_ret())
        }
        LuaType::Variadic(variadic) => match variadic.as_ref() {
            VariadicType::Multi(types) => types.iter().any(is_wanted),
            VariadicType::Base(base) => is_wanted(base),
        },
        _ => false,
    }
}

/// `typ` with `map` of each type that [`any_part`] visits, in the same order,
/// copied from the same holders.
fn map_parts(typ: &LuaType, mut map: impl FnMut(&LuaType) -> LuaType) -> LuaType {
    let mut map_each = |types: &[LuaType]| types.iter().map(&mut map).collect::<Vec<_>>();
    let mapped = match typ {
        LuaType::Object(record) => {
            let fields = record
                .get_fields()
                .iter()
                .map(|(key, typ)| (key.clone(), map(typ)))
                .collect();
            let index_access = record
                .get_index_access()
                .iter()
                .map(|(key, typ)| (map(key), map(typ)))
                .collect();
            LuaObjectType::new_with_fields(fields, index_access).into()
        }
        LuaType::Union(union) => LuaType::from_inferred_vec(union.types().map(map).collect()),
        LuaType::Intersection(intersection) => {
            LuaIntersectionType::new(map_each(intersection.get_types())).into()
        }
        LuaType::Array(array) => {
            LuaType::Array(LuaArrayType::new(map(array.get_base()), array.get_len().clone()).into())
        }
        LuaType::Tuple(tuple) => {
            LuaType::Tuple(LuaTupleType::new(map_each(tuple.get_types()), tuple.status).into())
        }
        LuaType::MergedTable(merged) => {
            LuaType::MergedTable(LuaMergedTableType::new(map_each(merged.get_types())).into())
        }
        LuaType::TableGeneric(params) => LuaTableGenericType::new(map_each(params)).into(),
        LuaType::Generic(generic) => {
            let params = map_each(generic.get_params());
            LuaType::Generic(LuaGenericType::new(generic.get_base_type_id(), params).into())
        }
        LuaType::DocFunction(function) => {
            let params = function
                .get_params()
                .iter()
                .map(|(name, typ)| (name.clone(), typ.as_ref().map(&mut map)))
                .collect();
            let ret = map(function.get_ret());
            let function = LuaFunctionType::new(
                function.get_async_state(),
                function.is_colon_define(),
                function.is_variadic(),
                params,
                ret,
            )
            .with_optional_params(function.get_optional_params().to_vec())
            .with_call_arg_roles(function.get_call_arg_roles().to_vec());
            LuaType::DocFunction(function.into())
        }
        LuaType::Variadic(variadic) => LuaType::Variadic(
            match variadic.as_ref() {
                VariadicType::Multi(types) => VariadicType::Multi(map_each(types)),
                VariadicType::Base(base) => VariadicType::Base(map(base)),
            }
            .into(),
        ),
        _ => return typ.clone(),
    };
    match typ.get_holders() {
        [] => mapped,
        holders => mapped.with_holders(holders.to_vec()),
    }
}

fn in_turn(types: Vec<LuaType>) -> impl FnMut(&LuaType) -> LuaType {
    let mut types = types.into_iter();
    move |part| types.next().unwrap_or_else(|| part.clone())
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;
    use smol_str::SmolStr;

    use super::*;
    use crate::LuaIndexAccessKey;

    fn record(held: LuaType, holders: &[LuaMemberOwner]) -> LuaType {
        LuaType::from(LuaObjectType::new(vec![(
            LuaIndexAccessKey::String("held".into()),
            held,
        )]))
        .with_holders(holders.to_vec())
    }

    /// Only what a copy is nested in repeats it.
    #[gtest]
    fn a_copy_a_table_holds_is_folded_where_a_record_nests_it() {
        let tree = LuaMemberOwner::from(SmolStr::new("Tree"));
        let copy = record(LuaType::Integer, std::slice::from_ref(&tree));
        let held = LuaType::from_vec(vec![
            LuaType::String,
            copy.clone(),
            record(record(copy.clone(), &[]), &[]),
        ]);

        let folded = record(record(LuaType::Table, &[]), std::slice::from_ref(&tree));
        expect_that!(
            yielded_from(&held, &tree),
            eq(&LuaType::from_vec(vec![LuaType::String, copy, folded]))
        );
    }
}
