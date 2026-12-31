//! What a derivation an edit leaves standing stored, taken out before its file
//! is rebuilt and filed again where the edit moved it.

use std::sync::Arc;

use rowan::TextRange;

use super::FileRemap;
use crate::db_index::call_site_param::CallSiteParamContribution;
use crate::db_index::derivation::{DerivedFact, FactKey};
use crate::db_index::dynamic_field::{DynamicFieldIndex, SiteFact};
use crate::db_index::net_site::{StoredNetCall, carried_range, carry_calls, carry_fact};
use crate::{DbIndex, InFiled, InstalledSiteRecord, LuaCallTarget, LuaSignatureId, Remap};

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
        )
    }

    /// What is stored under the primary fact `key`; `None` for a key
    /// [`Self::supports_standing_snapshot`] refuses.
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
            _ => return None,
        };
        Some(fact.unwrap_or(PreservedFact::Empty))
    }

    /// Files `fact` as the derivation that computed it did.
    pub(crate) fn restore_fact(&mut self, fact: PreservedFact) {
        match fact {
            PreservedFact::Empty => {}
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
