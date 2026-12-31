//! What a derivation an edit leaves standing stored, taken out before its file
//! is rebuilt and filed again where the edit moved it.

use std::sync::Arc;

use rowan::{TextRange, TextSize};

use super::FileRemap;
use crate::db_index::call_site_param::CallSiteParamContribution;
use crate::db_index::derivation::{DerivedFact, FactKey};
use crate::db_index::dynamic_field::{DynamicFieldIndex, SiteFact};
use crate::db_index::member::LayeredMember;
use crate::db_index::metatable::MetatableBinding;
use crate::db_index::net_site::{StoredNetCall, carried_range, carry_calls, carry_fact};
use crate::db_index::property::LuaInferredStringDefault;
use crate::db_index::signature::LayeredSignature;
use crate::db_index::r#type::{LayeredType, carry_type, carry_type_fact};
use crate::{
    DbIndex, InFiled, InstalledSiteRecord, LuaCallTarget, LuaDeclId, LuaDefinitionId, LuaMemberId,
    LuaMemberOwner, LuaSignatureId, LuaType, LuaTypeFact, Remap, SpecialCallFact,
};

type Site = InFiled<TextRange>;

/// The value of one primary fact, with the site it is filed under.
#[derive(Debug)]
pub(crate) enum PreservedFact {
    /// Nothing is stored under the key.
    Empty,
    CallTarget {
        site: Site,
        target: LuaCallTarget,
        role_target: Option<LuaSignatureId>,
    },
    NetCall {
        body: Site,
        calls: Vec<(TextRange, StoredNetCall)>,
    },
    NetHelper {
        body: Site,
        summary: PreservedSummary,
    },
    CallSiteParam {
        site: Site,
        contributions: Vec<CallSiteParamContribution>,
    },
    InstalledSite {
        site: Site,
        record: Arc<InstalledSiteRecord>,
    },
    DynamicFieldSite {
        site: Site,
        facts: Vec<SiteFact>,
    },
    Type(Box<LayeredType>),
    Signature(Box<LayeredSignature>),
    Member(Box<LayeredMember>),
    /// The global paths a derivation proposed classes for, with the owner each
    /// resolved to. The proposals outlive the index of their file.
    PathClasses(Vec<(LuaMemberOwner, LuaMemberOwner)>),
    DeclClaim {
        decl_id: LuaDeclId,
        position: TextSize,
        reads_through_call_or_index: bool,
    },
    MemberCollection {
        member_id: LuaMemberId,
        base: LuaType,
    },
    Definition {
        definition: LuaDefinitionId,
        fact: LuaTypeFact,
    },
    SpecialCall(Vec<SpecialCallFact>),
    Metatable {
        table: Site,
        bindings: Vec<MetatableBinding>,
    },
    StringDefaults {
        decl_id: LuaDeclId,
        defaults: Vec<LuaInferredStringDefault>,
    },
}

pub(crate) struct PreservedSummary(Arc<dyn DerivedFact>);

impl std::fmt::Debug for PreservedSummary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("NetHelper")
    }
}

impl PreservedFact {
    /// The fact with its site and every position of `remap`'s file its value
    /// names moved to their new place, if all of them have one.
    pub(crate) fn remap(self, remap: &FileRemap) -> Option<Self> {
        let moved = |site: Site| {
            let range = carried_range(remap, site.file_id, site.value)?;
            Some(InFiled::new(site.file_id, range))
        };
        Some(match self {
            Self::Empty => Self::Empty,
            Self::CallTarget {
                site,
                mut target,
                mut role_target,
            } => {
                for signature_id in target.signature_ids_mut().chain(&mut role_target) {
                    match remap.signature_id(*signature_id) {
                        Remap::Moved(new) => *signature_id = new,
                        Remap::Unrelated => {}
                        Remap::Lost => return None,
                    }
                }
                Self::CallTarget {
                    site: moved(site)?,
                    target,
                    role_target,
                }
            }
            Self::NetCall { body, calls } => Self::NetCall {
                calls: carry_calls(body.file_id, calls, remap)?,
                body: moved(body)?,
            },
            Self::NetHelper { body, summary } => Self::NetHelper {
                summary: PreservedSummary(carry_fact(body.file_id, summary.0, remap)?),
                body: moved(body)?,
            },
            Self::CallSiteParam {
                site,
                contributions,
            } => Self::CallSiteParam {
                site: moved(site)?,
                contributions: contributions
                    .into_iter()
                    .map(|contribution| contribution.carried(remap))
                    .collect::<Option<_>>()?,
            },
            Self::InstalledSite { site, record } => {
                match DynamicFieldIndex::remap_installed_record(&site, &record, remap).ok()? {
                    Some((site, record)) => Self::InstalledSite {
                        site,
                        record: Arc::new(record),
                    },
                    None => Self::InstalledSite { site, record },
                }
            }
            Self::DynamicFieldSite { site, facts } => Self::DynamicFieldSite {
                facts: facts
                    .into_iter()
                    .map(|fact| fact.carried(site.file_id, remap))
                    .collect::<Option<_>>()?,
                site: moved(site)?,
            },
            Self::Type(layered) => Self::Type(Box::new(layered.carried(remap)?)),
            Self::Signature(layered) => Self::Signature(Box::new(layered.carried(remap)?)),
            Self::Member(layered) => Self::Member(Box::new(layered.carried(remap)?)),
            Self::PathClasses(paths) => Self::PathClasses(paths),
            Self::DeclClaim {
                decl_id,
                position,
                reads_through_call_or_index,
            } => Self::DeclClaim {
                decl_id: remap.decl_id(decl_id).carry(decl_id)?,
                position: remap.pos(decl_id.file_id, position).carry(position)?,
                reads_through_call_or_index,
            },
            Self::MemberCollection { member_id, base } => Self::MemberCollection {
                member_id: remap.carry_written_member(member_id)?,
                base: carry_type(base, remap)?,
            },
            Self::Definition { definition, fact } => Self::Definition {
                definition: remap.definition_id(&definition).carry(definition)?,
                fact: carry_type_fact(fact, remap)?,
            },
            Self::SpecialCall(facts) => Self::SpecialCall(
                facts
                    .into_iter()
                    .map(|fact| fact.carried(remap))
                    .collect::<Option<_>>()?,
            ),
            Self::Metatable { table, bindings } => Self::Metatable {
                table: remap.table_range(&table).carry(table)?,
                bindings: bindings
                    .into_iter()
                    .map(|binding| binding.carried(remap))
                    .collect::<Option<_>>()?,
            },
            Self::StringDefaults { decl_id, defaults } => Self::StringDefaults {
                decl_id: remap.decl_id(decl_id).carry(decl_id)?,
                defaults: defaults
                    .into_iter()
                    .map(|default| {
                        let range = carried_range(remap, decl_id.file_id, default.source_range)?;
                        Some(LuaInferredStringDefault {
                            source_range: range,
                            ..default
                        })
                    })
                    .collect::<Option<_>>()?,
            },
        })
    }
}

impl DbIndex {
    /// Whether [`Self::snapshot_fact`] can take what is stored under `key`.
    pub(crate) fn supports_standing_snapshot(key: &FactKey) -> bool {
        matches!(
            key,
            FactKey::CallTarget(_)
                | FactKey::NetCall(_)
                | FactKey::NetHelper(_)
                | FactKey::CallSiteParam(_)
                | FactKey::InstalledSite(_)
                | FactKey::DynamicFieldSite(_)
                | FactKey::DeclClaim(_)
                | FactKey::MemberCollection(_)
                | FactKey::DefinitionFact(_)
                | FactKey::SpecialCall(..)
                | FactKey::Metatable(_)
                | FactKey::DeclDefault(_)
                | FactKey::PathClassContrib(_)
        ) || Self::layers_over_source(key)
    }

    /// Whether what a derivation stored under `key` lies over what the source
    /// layer of the file owning it did, which [`Self::stands_on_source`]
    /// compares.
    pub(crate) fn layers_over_source(key: &FactKey) -> bool {
        matches!(
            key,
            FactKey::TypeCacheDecl(_)
                | FactKey::TypeCacheMember(_)
                | FactKey::TypeCacheSyntax(_)
                | FactKey::Signature(_)
                | FactKey::Member(_)
        )
    }

    /// Whether the source layer leaves what `fact` lies over as it left it when
    /// the derivation stored it, and the global paths it goes by resolve to the
    /// owners they did.
    pub(crate) fn stands_on_source(&self, fact: &PreservedFact) -> bool {
        match fact {
            PreservedFact::Type(layered) => self.get_type_index().stands_on_source(layered),
            PreservedFact::Signature(layered) => {
                self.get_signature_index().stands_on_source(layered)
            }
            PreservedFact::Member(layered) => self.get_member_index().stands_on_source(layered),
            PreservedFact::PathClasses(paths) => paths.iter().all(|(path, owner)| {
                self.get_member_index().canonical_owner(path.clone()) == *owner
            }),
            _ => true,
        }
    }

    /// What is stored under the primary fact `key`; `None` for a key
    /// [`Self::supports_standing_snapshot`] refuses, or a value that cannot be
    /// filed again as it is.
    pub(crate) fn snapshot_fact(&self, key: &FactKey) -> Option<PreservedFact> {
        let fact = match key {
            FactKey::CallTarget(site) => {
                let index = self.get_call_target_index();
                index
                    .target(site.file_id, site.value)
                    .map(|target| PreservedFact::CallTarget {
                        site: site.clone(),
                        target,
                        role_target: index.role_target(site.file_id, site.value),
                    })
            }
            FactKey::NetCall(body) => {
                self.stored_net_calls(body)
                    .map(|calls| PreservedFact::NetCall {
                        body: body.clone(),
                        calls: calls.to_vec(),
                    })
            }
            FactKey::NetHelper(body) => {
                self.stored_net_helper(body)
                    .map(|summary| PreservedFact::NetHelper {
                        body: body.clone(),
                        summary: PreservedSummary(summary),
                    })
            }
            FactKey::CallSiteParam(site) => {
                let contributions = self
                    .get_call_site_param_index()
                    .call_contributions(site.file_id, site.value);
                (!contributions.is_empty()).then(|| PreservedFact::CallSiteParam {
                    site: site.clone(),
                    contributions: contributions.to_vec(),
                })
            }
            FactKey::InstalledSite(site) => self
                .get_dynamic_field_index()
                .get_installed_site(site)
                .map(|record| PreservedFact::InstalledSite {
                    site: site.clone(),
                    record,
                }),
            FactKey::DynamicFieldSite(site) => {
                let facts = self.get_dynamic_field_index().site_facts(site);
                (!facts.is_empty()).then(|| PreservedFact::DynamicFieldSite {
                    site: site.clone(),
                    facts,
                })
            }
            FactKey::Signature(signature_id) => Some(PreservedFact::Signature(Box::new(
                self.get_signature_index().layered_signature(*signature_id),
            ))),
            FactKey::Member(member_id) => Some(PreservedFact::Member(Box::new(
                self.get_member_index().layered_member(member_id.to_id())?,
            ))),
            FactKey::PathClassContrib(id) => Some(PreservedFact::PathClasses(
                self.get_member_index().proposed_path_owners(&id.to_id()),
            )),
            FactKey::DeclClaim(decl_id) => self.get_type_index().stored_decl_claim(decl_id).map(
                |(position, reads_through_call_or_index)| PreservedFact::DeclClaim {
                    decl_id: *decl_id,
                    position,
                    reads_through_call_or_index,
                },
            ),
            FactKey::MemberCollection(member_id) => {
                let member_id = member_id.to_id();
                self.get_type_index()
                    .stored_collection_base(&member_id)
                    .map(|base| PreservedFact::MemberCollection {
                        member_id,
                        base: base.clone(),
                    })
            }
            FactKey::DefinitionFact(definition) => self
                .get_type_index()
                .stored_definition_fact(definition)
                .map(|fact| PreservedFact::Definition {
                    definition: **definition,
                    fact: fact.clone(),
                }),
            FactKey::SpecialCall(file_id, position) => {
                let facts = self.get_flow_index().settled_facts_at(*file_id, *position);
                (!facts.is_empty()).then(|| PreservedFact::SpecialCall(facts.to_vec()))
            }
            FactKey::Metatable(table) => {
                let bindings = self.get_metatable_index().bindings(table);
                (!bindings.is_empty()).then(|| PreservedFact::Metatable {
                    table: table.clone(),
                    bindings: bindings.to_vec(),
                })
            }
            FactKey::DeclDefault(decl_id) => {
                let defaults = self.get_property_index().stored_string_defaults(decl_id);
                (!defaults.is_empty()).then(|| PreservedFact::StringDefaults {
                    decl_id: *decl_id,
                    defaults: defaults.to_vec(),
                })
            }
            _ => {
                let owner = key.as_type_owner()?;
                let layered = self.get_type_index().layered_type(owner);
                Some(PreservedFact::Type(Box::new(layered)))
            }
        };
        Some(fact.unwrap_or(PreservedFact::Empty))
    }

    /// Files `fact` as the derivation that computed it did.
    pub(crate) fn restore_fact(&mut self, fact: PreservedFact) {
        match fact {
            PreservedFact::Empty | PreservedFact::PathClasses(_) => {}
            PreservedFact::CallTarget {
                site,
                target,
                role_target,
            } => self.get_call_target_index_mut().set_target(
                site.file_id,
                site.value,
                target,
                role_target,
            ),
            PreservedFact::NetCall { body, calls } => {
                self.store_net_calls(body.file_id, body.value, calls);
            }
            PreservedFact::NetHelper { body, summary } => {
                self.store_net_helper(body.file_id, body.value, summary.0);
            }
            PreservedFact::CallSiteParam {
                site,
                contributions,
            } => self.get_call_site_param_index_mut().set_call_contributions(
                site.file_id,
                site.value,
                contributions,
            ),
            PreservedFact::InstalledSite { site, record } => self
                .get_dynamic_field_index_mut()
                .set_installed_site(&site, Arc::unwrap_or_clone(record)),
            PreservedFact::DynamicFieldSite { site, facts } => self
                .get_dynamic_field_index_mut()
                .file_site_facts(&site, facts),
            PreservedFact::Type(layered) => {
                self.get_type_index_mut().restore_layered_type(*layered);
            }
            PreservedFact::Signature(layered) => self
                .get_signature_index_mut()
                .restore_layered_signature(*layered),
            PreservedFact::Member(layered) => {
                self.get_member_index_mut().restore_layered_member(*layered);
            }
            PreservedFact::DeclClaim {
                decl_id,
                position,
                reads_through_call_or_index,
            } => self.get_type_index_mut().record_decl_write_claim(
                decl_id,
                position,
                reads_through_call_or_index,
            ),
            PreservedFact::MemberCollection { member_id, base } => self
                .get_type_index_mut()
                .set_member_collection_base(member_id, Some(base)),
            PreservedFact::Definition { definition, fact } => {
                self.get_type_index_mut()
                    .bind_definition_fact(definition, fact);
            }
            PreservedFact::SpecialCall(facts) => {
                self.get_flow_index_mut().restore_special_call(facts);
            }
            PreservedFact::Metatable { table, bindings } => self
                .get_metatable_index_mut()
                .restore_bindings(&table, bindings),
            PreservedFact::StringDefaults { decl_id, defaults } => self
                .get_property_index_mut()
                .restore_string_defaults(decl_id, defaults),
        }
    }

    fn stored_net_calls(&self, body: &Site) -> Option<&[(TextRange, StoredNetCall)]> {
        self.net_sites.get(&body.file_id)?.calls_of(body.value)
    }

    fn stored_net_helper(&self, body: &Site) -> Option<Arc<dyn DerivedFact>> {
        let (summary, _) = self.net_sites.get(&body.file_id)?.get_helper(body.value)?;
        Some(summary.clone())
    }
}
