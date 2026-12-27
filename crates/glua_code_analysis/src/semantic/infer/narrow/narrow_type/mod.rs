mod false_or_nil_type;

use crate::{
    DbIndex, LuaInstanceType, LuaIntersectionType, LuaType, TypeOps, check_type_compact,
    get_real_type, semantic::type_check::is_sub_type_of,
};
pub use false_or_nil_type::{
    narrow_direct_name_false_or_nil, narrow_false_or_nil, remove_false_or_nil,
};

fn is_class_def(db: &DbIndex, declared_type: &LuaType) -> bool {
    match declared_type {
        LuaType::Def(type_id) => db
            .get_type_index()
            .get_type_decl(type_id)
            .is_some_and(|decl| decl.is_class()),
        _ => false,
    }
}

/// A union `source` that holds `target` as one of its arms can produce exactly
/// the target, so a narrow toward the target keeps it. An instance arm
/// otherwise narrows through its base table and cannot match itself.
fn union_source_contains(db: &DbIndex, source: &LuaType, target: &LuaType) -> bool {
    get_real_type(db, source).is_some_and(|real| match real {
        LuaType::Union(union) => union.types().any(|arm| arm == target),
        _ => false,
    })
}

// need to be optimized
// `source` is the current/antecedent type, `target` is the narrowing candidate (e.g. assignment RHS).
pub fn narrow_down_type(
    db: &DbIndex,
    source: LuaType,
    target: LuaType,
    declared: Option<LuaType>,
) -> Option<LuaType> {
    if source == target {
        return Some(source);
    }

    let declared_override = if let Some(declared_type) = &declared
        && matches!(declared_type, LuaType::Def(_) | LuaType::Ref(_))
    {
        let is_class_def = is_class_def(db, declared_type);
        match &target {
            // Preserve structural object fields by intersecting with the declared type.
            LuaType::Object(_) => {
                Some(LuaIntersectionType::new(vec![declared_type.clone(), target.clone()]).into())
            }
            // Preserve declared class/alias types while keeping concrete table fields.
            LuaType::TableConst(range) if !is_class_def => Some(LuaType::Instance(
                LuaInstanceType::new(declared_type.clone(), range.clone()).into(),
            )),
            LuaType::Instance(inst) if !is_class_def => Some(LuaType::Instance(
                LuaInstanceType::new(declared_type.clone(), inst.get_range().clone()).into(),
            )),
            _ => None,
        }
    } else {
        None
    };

    if let Some(result) = declared_override {
        return Some(result);
    }

    let real_source_ref = get_real_type(db, &source).unwrap_or(&source);
    match &target {
        LuaType::Number => {
            if real_source_ref.is_number() {
                return Some(source);
            }
        }
        LuaType::Integer => {
            if real_source_ref.is_integer() {
                return Some(source);
            }
        }
        LuaType::String => {
            if real_source_ref.is_string() {
                return Some(source);
            }
        }
        LuaType::Boolean => {
            if real_source_ref.is_boolean() {
                return Some(source);
            }
        }
        LuaType::Table => match real_source_ref {
            LuaType::TableConst(_) => {
                return Some(source);
            }
            LuaType::Object(_) => {
                return Some(source);
            }
            LuaType::MergedTable(_) => {
                return Some(source);
            }
            LuaType::Table | LuaType::Userdata | LuaType::Any | LuaType::Unknown => {
                return Some(LuaType::Table);
            }
            // TODO: should match precisely according to the template constraint
            LuaType::TplRef(_) => return Some(source),
            LuaType::Global
            | LuaType::Array(_)
            | LuaType::Tuple(_)
            | LuaType::Generic(_)
            | LuaType::TableGeneric(_) => return Some(source),
            LuaType::Ref(type_decl_id) | LuaType::Def(type_decl_id) => {
                let type_decl = db.get_type_index().get_type_decl(type_decl_id)?;
                // An enum is actually enum.field when used, and is not equal to table
                if type_decl.is_enum() {
                    return None;
                }

                if let Some(super_types) = db.get_type_index().get_super_types_iter(type_decl_id) {
                    for super_type in super_types {
                        if super_type.is_userdata() {
                            return None;
                        }
                    }
                }

                return Some(source);
            }
            _ => {}
        },
        LuaType::Function => {
            if real_source_ref.is_function() {
                return Some(source);
            }
        }
        LuaType::Signature(_) => {
            if real_source_ref.is_function() {
                // Prefer the assigned closure signature, even when the antecedent is a doc function.
                return Some(target.clone());
            }
        }
        LuaType::Thread => {
            if real_source_ref.is_thread() {
                return Some(source);
            }
        }
        LuaType::Userdata => {
            if real_source_ref.is_userdata() {
                return Some(source);
            }
        }
        LuaType::Nil => {
            if real_source_ref.is_nil() {
                return Some(source);
            }
        }
        LuaType::Any | LuaType::Unknown => {
            return Some(source);
        }
        LuaType::FloatConst(f) => {
            if real_source_ref.is_number() {
                return Some(LuaType::Number);
            } else if real_source_ref.is_unknown() {
                return Some(LuaType::FloatConst(*f));
            }
        }
        LuaType::IntegerConst(i) => match real_source_ref {
            LuaType::DocIntegerConst(i2) => {
                if i == i2 {
                    return Some(LuaType::IntegerConst(*i));
                }
            }
            LuaType::Number
            | LuaType::Integer
            | LuaType::Any
            | LuaType::Unknown
            | LuaType::IntegerConst(_) => {
                return Some(LuaType::Integer);
            }
            _ => {}
        },
        LuaType::StringConst(s) => match real_source_ref {
            LuaType::DocStringConst(s2) => {
                if s == s2 {
                    return Some(LuaType::DocStringConst(s.clone()));
                }
            }
            LuaType::String | LuaType::Any | LuaType::Unknown | LuaType::StringConst(_) => {
                return Some(LuaType::String);
            }
            _ => {}
        },
        LuaType::TableConst(t) => match real_source_ref {
            LuaType::TableConst(s) => {
                return Some(LuaType::TableConst(s.clone()));
            }
            LuaType::MergedTable(_) => {
                return Some(source);
            }
            LuaType::Table | LuaType::Userdata | LuaType::Any | LuaType::Unknown => {
                return Some(LuaType::TableConst(t.clone()));
            }
            LuaType::Ref(_)
            | LuaType::Def(_)
            | LuaType::Global
            | LuaType::Array(_)
            | LuaType::Tuple(_)
            | LuaType::Generic(_)
            | LuaType::TableGeneric(_) => return Some(source),
            _ => {}
        },
        LuaType::TableOf(_) => match real_source_ref {
            LuaType::TableOf(_) => {
                if check_type_compact(db, &target, &source).is_ok() {
                    return Some(target.clone());
                }

                if check_type_compact(db, &source, &target).is_ok() {
                    return Some(source);
                }
            }
            LuaType::Table | LuaType::Any | LuaType::Unknown => {
                return Some(target.clone());
            }
            _ => {}
        },
        LuaType::Instance(base) => {
            return match narrow_down_type(db, source.clone(), base.get_base().clone(), declared) {
                Some(narrowed) => Some(narrowed),
                None => union_source_contains(db, &source, &target).then(|| target.clone()),
            };
        }
        LuaType::BooleanConst(b) => {
            if real_source_ref.is_boolean() {
                return Some(LuaType::Boolean);
            } else if real_source_ref.is_unknown() {
                return Some(LuaType::BooleanConst(*b));
            }
        }
        LuaType::Union(target_u) => {
            // An unknown source declares nothing an arm could be dropped against.
            let keeps_unmatched_arms = real_source_ref.is_unknown();
            let source_types = target_u
                .into_vec()
                .into_iter()
                .filter_map(|t| {
                    if let Some(narrowed) =
                        narrow_down_type(db, real_source_ref.clone(), t.clone(), declared.clone())
                    {
                        return Some(narrowed);
                    }
                    (keeps_unmatched_arms || union_source_contains(db, real_source_ref, &t))
                        .then_some(t)
                })
                .collect::<Vec<_>>();

            if source_types.is_empty() {
                return None;
            }

            let mut result_type = LuaType::Never;
            for source_type in source_types {
                result_type = TypeOps::Union.apply(db, &result_type, &source_type);
            }
            return Some(result_type);
        }
        LuaType::Variadic(_) => return Some(source),
        LuaType::Def(type_id) | LuaType::Ref(type_id) => match real_source_ref {
            LuaType::Def(ref_id) | LuaType::Ref(ref_id) => {
                if is_sub_type_of(db, ref_id, type_id) {
                    return Some(source);
                }
                if is_sub_type_of(db, type_id, ref_id) {
                    return Some(target);
                }
            }
            _ => {}
        },

        _ => {}
    }

    match real_source_ref {
        LuaType::Union(union) => {
            let union_types = union
                .into_vec()
                .into_iter()
                .filter_map(|t| narrow_down_type(db, t, target.clone(), declared.clone()))
                .collect::<Vec<_>>();

            return (!union_types.is_empty()).then_some(LuaType::from_vec(union_types));
        }
        LuaType::MultiLineUnion(multi_line_union) => {
            let union_types = multi_line_union
                .get_unions()
                .iter()
                .filter_map(|(ty, _)| {
                    narrow_down_type(db, ty.clone(), target.clone(), declared.clone())
                })
                .collect::<Vec<_>>();

            return (!union_types.is_empty()).then_some(LuaType::from_vec(union_types));
        }
        _ => {}
    }

    None
}
