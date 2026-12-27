use std::collections::HashSet;
use std::sync::Arc;

use rustc_hash::FxHashSet;

use crate::{DbIndex, LuaSemanticDeclId, db_index::derivation};

use super::access_invisible::property_can_report_access_invisible;
use super::deprecated::property_can_report_deprecated;
use super::readonly_check::property_can_report_readonly;
use super::{DiagnosticContext, SharedRead};

/// The names a property-driven checker could possibly report on. Derived from
/// the property index, so it is the same for every file in a run.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct PrecomputedPropertyNameCandidates {
    pub deprecated: HashSet<String>,
    pub readonly: HashSet<String>,
    pub access_invisible: HashSet<String>,
}

/// The candidates a checker of `context`'s file filters its names by. A name
/// left out is looked at no further, so the docs that could add it are recorded
/// as read here: those of the globals the file names. A member's are part of
/// the member object, which resolving the member reads.
pub(super) fn property_name_candidates(
    context: &mut DiagnosticContext,
) -> Arc<PrecomputedPropertyNameCandidates> {
    if derivation::recording() {
        note_global_docs_reads(context);
    }
    context
        .shared_data(SharedRead::PropertyNames)
        .map(|shared_data| shared_data.property_name_candidates.clone())
        .unwrap_or_else(|| Arc::new(precompute_property_name_candidates(context.db)))
}

fn note_global_docs_reads(context: &mut DiagnosticContext) {
    let Some(buckets) = context.file_buckets() else {
        return;
    };
    let names: FxHashSet<_> = buckets
        .name_exprs
        .iter()
        .filter_map(|name_expr| name_expr.get_name_text())
        .collect();
    let property_index = context.db.get_property_index();
    for name in names {
        let decl_ids = context.db.get_global_index().get_global_decl_ids(&name);
        for decl_id in decl_ids.into_iter().flatten() {
            property_index.note_use_marks_read(*decl_id);
        }
    }
}

pub fn precompute_property_name_candidates(db: &DbIndex) -> PrecomputedPropertyNameCandidates {
    let mut candidates = PrecomputedPropertyNameCandidates::default();

    for (owner_id, property) in db.get_property_index().iter_owner_properties() {
        let deprecated = property_can_report_deprecated(property);
        let readonly = property_can_report_readonly(property);
        let access_invisible = property_can_report_access_invisible(property);
        if !deprecated && !readonly && !access_invisible {
            continue;
        }

        match owner_id {
            LuaSemanticDeclId::LuaDecl(decl_id) => {
                let Some(decl) = db.get_decl_index().get_decl(decl_id) else {
                    continue;
                };
                let name = decl.get_name();
                if deprecated {
                    candidates.deprecated.insert(name.to_string());
                }
                if readonly {
                    candidates.readonly.insert(name.to_string());
                }
                if access_invisible {
                    candidates.access_invisible.insert(name.to_string());
                }
            }
            LuaSemanticDeclId::Member(member_id) => {
                let Some(name) = db
                    .get_member_index()
                    .get_member(member_id)
                    .and_then(|member| member.get_key().get_name())
                else {
                    continue;
                };
                if deprecated {
                    candidates.deprecated.insert(name.to_string());
                }
                if readonly {
                    candidates.readonly.insert(name.to_string());
                }
                if access_invisible {
                    candidates.access_invisible.insert(name.to_string());
                }
            }
            // A type declaration names no runtime access, so the visibility
            // checker does not take it.
            LuaSemanticDeclId::TypeDecl(type_decl_id) => {
                if deprecated {
                    candidates
                        .deprecated
                        .insert(type_decl_id.get_name().to_string());
                    candidates
                        .deprecated
                        .insert(type_decl_id.get_simple_name().to_string());
                }
                if readonly {
                    candidates
                        .readonly
                        .insert(type_decl_id.get_name().to_string());
                    candidates
                        .readonly
                        .insert(type_decl_id.get_simple_name().to_string());
                }
            }
            LuaSemanticDeclId::Signature(_) => {}
        }
    }

    candidates
}
