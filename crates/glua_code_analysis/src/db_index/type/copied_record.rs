use rowan::TextRange;
use std::borrow::Cow;

use super::{
    LuaArrayType, LuaGenericType, LuaMergedTableType, LuaObjectType, LuaTupleType, LuaType,
};
use crate::InFiled;

/// A field of `table` as a record copied from the table keeps it: with a plain
/// table for each record in it that was itself copied from `table`. Followed
/// through, such a record would nest one level deeper each time it is copied.
///
/// A table whose field holds a record joins `holders`, for the copy's
/// [`LuaObjectType::with_holders`].
pub(crate) fn copy_table_field<'a>(
    field: &'a LuaType,
    table: &InFiled<TextRange>,
    holders: &mut Vec<InFiled<TextRange>>,
) -> Cow<'a, LuaType> {
    if !holds_record(field) {
        return Cow::Borrowed(field);
    }
    if !holders.contains(table) {
        holders.push(table.clone());
    }
    fold_copies_of(field, table).map_or(Cow::Borrowed(field), Cow::Owned)
}

/// Whether `typ` has a record in it by value, as against a table it names.
fn holds_record(typ: &LuaType) -> bool {
    match typ {
        LuaType::Object(_) => true,
        LuaType::Union(union) => union.types().any(holds_record),
        LuaType::Array(array) => holds_record(array.get_base()),
        LuaType::Tuple(tuple) => tuple.get_types().iter().any(holds_record),
        LuaType::MergedTable(merged) => merged.get_types().iter().any(holds_record),
        LuaType::TableGeneric(params) => params.iter().any(holds_record),
        LuaType::Generic(generic) => generic.get_params().iter().any(holds_record),
        _ => false,
    }
}

/// `typ` with a plain table for each record in it copied from `table`, or
/// `None` if there is none.
fn fold_copies_of(typ: &LuaType, table: &InFiled<TextRange>) -> Option<LuaType> {
    match typ {
        LuaType::Object(object) => {
            if object.get_holders().contains(table) {
                return Some(LuaType::Table);
            }
            let (keys, types) = object.get_fields().iter().unzip::<_, _, Vec<_>, Vec<_>>();
            let types = fold_each(types, table)?;
            let fields = keys.into_iter().cloned().zip(types).collect();
            Some(LuaType::Object(
                LuaObjectType::new_with_fields(fields, object.get_index_access().to_vec())
                    .with_holders(object.get_holders().to_vec())
                    .into(),
            ))
        }
        LuaType::Union(union) => fold_each(union.types(), table).map(LuaType::from_inferred_vec),
        LuaType::Array(array) => {
            let base = fold_copies_of(array.get_base(), table)?;
            Some(LuaType::Array(
                LuaArrayType::new(base, array.get_len().clone()).into(),
            ))
        }
        LuaType::Tuple(tuple) => fold_each(tuple.get_types(), table)
            .map(|types| LuaType::Tuple(LuaTupleType::new(types, tuple.status).into())),
        LuaType::MergedTable(merged) => fold_each(merged.get_types(), table)
            .map(|types| LuaType::MergedTable(LuaMergedTableType::new(types).into())),
        LuaType::TableGeneric(params) => {
            fold_each(params.iter(), table).map(|params| LuaType::TableGeneric(params.into()))
        }
        LuaType::Generic(generic) => fold_each(generic.get_params(), table).map(|params| {
            LuaType::Generic(LuaGenericType::new(generic.get_base_type_id(), params).into())
        }),
        _ => None,
    }
}

/// [`fold_copies_of`] each of `types`, or `None` if it leaves all of them.
fn fold_each<'a>(
    types: impl IntoIterator<Item = &'a LuaType>,
    table: &InFiled<TextRange>,
) -> Option<Vec<LuaType>> {
    let mut changed = false;
    let folded = types
        .into_iter()
        .map(|typ| {
            let folded = fold_copies_of(typ, table);
            changed |= folded.is_some();
            folded.unwrap_or_else(|| typ.clone())
        })
        .collect();
    changed.then_some(folded)
}
