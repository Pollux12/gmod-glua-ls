//! A file's net call facts and function-body summaries, each filed under the
//! range of the call or body it describes.

use std::sync::Arc;

use glua_parser::{LuaKind, LuaSyntaxId, LuaSyntaxKind};
use rowan::{TextRange, TextSize};
use rustc_hash::FxHashMap;

use super::derivation::{self, DerivedFact, FactKey, Fingerprint};
use super::stored_fact_fingerprint;
use crate::{FileId, InFiled};

/// A stored fact with its fingerprint when stored.
pub(crate) type NetSite = (Arc<dyn DerivedFact>, Fingerprint);

/// Compact storage for a call's net fact. Most calls have no net role and are
/// not net-helper candidates, carrying only a target function body — stored
/// inline in 16 bytes with no heap allocation.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum StoredNetCall {
    TargetOnly(InFiled<TextRange>),
    Full(Box<NetSite>),
}

const _: () = assert!(std::mem::size_of::<StoredNetCall>() == 16);

impl StoredNetCall {
    /// `fact`, of a call in `own`.
    pub(super) fn full(own: FileId, fact: Arc<dyn DerivedFact>) -> Self {
        let fingerprint = derivation::in_file(Some(own), || fact.fingerprint()).max(1);
        Self::Full(Box::new((fact, fingerprint)))
    }

    pub(super) fn fingerprint(&self, own: FileId) -> Fingerprint {
        match self {
            Self::TargetOnly(target) => target_only_fingerprint(own, target),
            Self::Full(site) => stored_fact_fingerprint(site),
        }
    }

    pub(super) fn remap(&self, remap: &crate::FileRemap) -> crate::Remap<Self> {
        match self {
            Self::TargetOnly(target) => {
                let block = LuaSyntaxId::new(LuaKind::Syntax(LuaSyntaxKind::Block), target.value);
                match remap.syntax_id(target.file_id, block) {
                    crate::Remap::Moved(block) if block.get_range() != target.value => {
                        crate::Remap::Moved(Self::TargetOnly(InFiled::new(
                            target.file_id,
                            block.get_range(),
                        )))
                    }
                    crate::Remap::Lost => crate::Remap::Lost,
                    crate::Remap::Moved(_) | crate::Remap::Unrelated => crate::Remap::Unrelated,
                }
            }
            Self::Full(site) => match site.0.remap(remap) {
                crate::Remap::Moved(fact) => {
                    let fingerprint = fact.fingerprint().max(1);
                    crate::Remap::Moved(Self::Full(Box::new((fact, fingerprint))))
                }
                crate::Remap::Lost => crate::Remap::Lost,
                crate::Remap::Unrelated => crate::Remap::Unrelated,
            },
        }
    }
}

/// `calls`, of a body in `own`, with every position of `remap`'s file they name
/// and their own moved to their new place, if all of them have one.
pub(super) fn carry_calls(
    own: FileId,
    calls: Vec<(TextRange, StoredNetCall)>,
    remap: &crate::FileRemap,
) -> Option<Vec<(TextRange, StoredNetCall)>> {
    calls
        .into_iter()
        .map(|(range, call)| {
            let call = match call {
                StoredNetCall::Full(site) => {
                    StoredNetCall::full(own, carry_fact(own, site.0, remap)?)
                }
                StoredNetCall::TargetOnly(_) => match call.remap(remap) {
                    crate::Remap::Moved(call) => call,
                    crate::Remap::Unrelated => call,
                    crate::Remap::Lost => return None,
                },
            };
            Some((carried_range(remap, own, range)?, call))
        })
        .collect()
}

/// `fact`, filed in `own`, with every position of `remap`'s file it holds moved
/// to its new place, if all of them have one.
pub(super) fn carry_fact(
    own: FileId,
    fact: Arc<dyn DerivedFact>,
    remap: &crate::FileRemap,
) -> Option<Arc<dyn DerivedFact>> {
    let moved = if own == remap.file_id {
        fact.remap_own(remap)
    } else {
        fact.remap(remap)
    };
    match moved {
        crate::Remap::Moved(fact) => Some(fact),
        crate::Remap::Unrelated => Some(fact),
        crate::Remap::Lost => None,
    }
}

/// Where `range` of `own` stands once `remap`'s file moved, if it still does.
pub(super) fn carried_range(
    remap: &crate::FileRemap,
    own: FileId,
    range: TextRange,
) -> Option<TextRange> {
    match remap.range(own, range) {
        crate::Remap::Moved(range) => Some(range),
        crate::Remap::Unrelated => Some(range),
        crate::Remap::Lost => None,
    }
}

/// `calls` with the positions of `remap`'s file they name moved to their new
/// place, if any moved, and whether one named a position that is gone.
pub(super) fn remap_calls(
    calls: &[(TextRange, StoredNetCall)],
    remap: &crate::FileRemap,
) -> (Option<Vec<(TextRange, StoredNetCall)>>, bool) {
    let mut moved = None;
    let mut lost = false;
    for (at, (_, call)) in calls.iter().enumerate() {
        match call.remap(remap) {
            crate::Remap::Moved(call) => {
                moved.get_or_insert_with(|| calls.to_vec())[at].1 = call;
            }
            crate::Remap::Lost => lost = true,
            crate::Remap::Unrelated => {}
        }
    }
    (moved, lost)
}

fn target_only_fingerprint(own: FileId, target: &InFiled<TextRange>) -> Fingerprint {
    derivation::in_file(Some(own), || derivation::fingerprint_of(&(0u8, target))).max(1)
}

/// Stands for the body of the calls outside every function. A chunk's own range
/// moves with every edit of its file; no function body with a call in it is
/// empty.
pub(crate) const TOP_LEVEL_BODY: TextRange = TextRange::empty(TextSize::new(0));

/// What a net site describes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum NetSiteKind {
    /// The calls directly in a function body, by the body's block, or in none,
    /// by [`TOP_LEVEL_BODY`]: the net role of each and the function body it
    /// expands into.
    Calls,
    /// A function body: its net summary, by the body's block.
    Helper,
}

impl NetSiteKind {
    pub(super) fn key(self, file_id: FileId, range: TextRange) -> FactKey {
        let site = InFiled::new(file_id, range);
        match self {
            Self::Calls => FactKey::NetCall(site),
            Self::Helper => FactKey::NetHelper(site),
        }
    }
}

/// The net facts of the calls directly in one body, in range order.
#[derive(Debug, Clone, PartialEq)]
struct BodyCalls {
    calls: Box<[(TextRange, StoredNetCall)]>,
    fingerprint: Fingerprint,
}

impl BodyCalls {
    fn new(own: FileId, mut calls: Vec<(TextRange, StoredNetCall)>) -> Self {
        calls.sort_unstable_by_key(|(range, _)| (range.start(), range.end()));
        Self {
            fingerprint: calls_fingerprint(own, &calls),
            calls: calls.into_boxed_slice(),
        }
    }

    fn fingerprint(&self, own: FileId) -> Fingerprint {
        if derivation::mapping_back() {
            calls_fingerprint(own, &self.calls)
        } else {
            self.fingerprint
        }
    }

    fn get(&self, range: TextRange) -> Option<&StoredNetCall> {
        let at = self
            .calls
            .binary_search_by_key(&(range.start(), range.end()), |(range, _)| {
                (range.start(), range.end())
            })
            .ok()?;
        Some(&self.calls[at].1)
    }
}

fn calls_fingerprint(own: FileId, calls: &[(TextRange, StoredNetCall)]) -> Fingerprint {
    derivation::in_file(Some(own), || {
        calls
            .iter()
            .map(|(range, call)| {
                derivation::fingerprint_of(&(InFiled::new(own, *range), call.fingerprint(own)))
            })
            .fold(0, Fingerprint::wrapping_add)
            .max(1)
    })
}

/// One file's net sites, and how many of them name a position in each other
/// file. Two are the same when they file the same stored facts.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct FileNetSites {
    calls: FxHashMap<TextRange, BodyCalls>,
    helpers: FxHashMap<TextRange, NetSite>,
    named: FxHashMap<FileId, usize>,
}

impl FileNetSites {
    /// The fact of the call at `range`, directly in the body at `body`.
    pub(super) fn get_call(&self, body: TextRange, range: TextRange) -> Option<&StoredNetCall> {
        self.calls.get(&body)?.get(range)
    }

    /// The facts of the calls directly in the body at `body`.
    pub(super) fn calls_of(&self, body: TextRange) -> Option<&[(TextRange, StoredNetCall)]> {
        self.calls.get(&body).map(|calls| &*calls.calls)
    }

    pub(super) fn get_helper(&self, range: TextRange) -> Option<&NetSite> {
        self.helpers.get(&range)
    }

    pub(super) fn contains(&self, kind: NetSiteKind, range: TextRange) -> bool {
        match kind {
            NetSiteKind::Calls => self.calls.contains_key(&range),
            NetSiteKind::Helper => self.helpers.contains_key(&range),
        }
    }

    pub(super) fn site_fingerprint(
        &self,
        own: FileId,
        kind: NetSiteKind,
        range: TextRange,
    ) -> Option<Fingerprint> {
        match kind {
            NetSiteKind::Calls => self.calls.get(&range).map(|calls| calls.fingerprint(own)),
            NetSiteKind::Helper => self.helpers.get(&range).map(stored_fact_fingerprint),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.calls.is_empty() && self.helpers.is_empty()
    }

    /// Every body with call facts, in range order, with those facts.
    pub(super) fn sorted_calls(&self) -> Vec<(TextRange, &[(TextRange, StoredNetCall)])> {
        let mut bodies = self
            .calls
            .iter()
            .map(|(body, calls)| (*body, &*calls.calls))
            .collect::<Vec<_>>();
        bodies.sort_unstable_by_key(|(body, _)| (body.start(), body.end()));
        bodies
    }

    /// Every helper site, in range order.
    pub(super) fn sorted_helpers(&self) -> Vec<(TextRange, &NetSite)> {
        let mut sites = self
            .helpers
            .iter()
            .map(|(range, site)| (*range, site))
            .collect::<Vec<_>>();
        sites.sort_unstable_by_key(|(range, _)| (range.start(), range.end()));
        sites
    }

    /// The files whose positions some site names.
    pub(super) fn named_files(&self) -> impl Iterator<Item = FileId> + '_ {
        self.named.keys().copied()
    }

    /// Files `calls`, those directly in the body at `body`, adding to `linked`
    /// each file that came to be named and to `unlinked` each that no site
    /// names any more.
    pub(super) fn insert_calls(
        &mut self,
        own: FileId,
        body: TextRange,
        calls: Vec<(TextRange, StoredNetCall)>,
        linked: &mut Vec<FileId>,
        unlinked: &mut Vec<FileId>,
    ) {
        for (_, call) in &calls {
            self.name_call(own, call, linked);
        }
        if let Some(previous) = self.calls.insert(body, BodyCalls::new(own, calls)) {
            for (_, call) in &previous.calls {
                self.unname_call(own, call, unlinked);
            }
        }
    }

    /// Files a helper `site` under `range`, adding to `linked` each file that
    /// came to be named and to `unlinked` each that no site names any more.
    pub(super) fn insert_helper(
        &mut self,
        own: FileId,
        range: TextRange,
        site: NetSite,
        linked: &mut Vec<FileId>,
        unlinked: &mut Vec<FileId>,
    ) {
        self.name_fact(own, &*site.0, linked);
        if let Some((previous, _)) = self.helpers.insert(range, site) {
            self.unname_fact(own, &*previous, unlinked);
        }
    }

    /// Drops the site under `range`, adding to `unlinked` each file that no
    /// site names any more. Returns whether there was one.
    pub(super) fn remove(
        &mut self,
        own: FileId,
        kind: NetSiteKind,
        range: TextRange,
        unlinked: &mut Vec<FileId>,
    ) -> bool {
        match kind {
            NetSiteKind::Calls => {
                let Some(previous) = self.calls.remove(&range) else {
                    return false;
                };
                for (_, call) in &previous.calls {
                    self.unname_call(own, call, unlinked);
                }
                true
            }
            NetSiteKind::Helper => {
                let Some((previous, _)) = self.helpers.remove(&range) else {
                    return false;
                };
                self.unname_fact(own, &*previous, unlinked);
                true
            }
        }
    }

    fn name_file(&mut self, file_id: FileId, linked: &mut Vec<FileId>) {
        let count = self.named.entry(file_id).or_default();
        *count += 1;
        if *count == 1 {
            linked.push(file_id);
        }
    }

    fn unname_file(&mut self, file_id: FileId, unlinked: &mut Vec<FileId>) {
        let Some(count) = self.named.get_mut(&file_id) else {
            return;
        };
        *count -= 1;
        if *count == 0 {
            self.named.remove(&file_id);
            unlinked.push(file_id);
        }
    }

    fn name_call(&mut self, own: FileId, call: &StoredNetCall, linked: &mut Vec<FileId>) {
        match call {
            StoredNetCall::TargetOnly(target) => {
                if target.file_id != own {
                    self.name_file(target.file_id, linked);
                }
            }
            StoredNetCall::Full(site) => self.name_fact(own, &*site.0, linked),
        }
    }

    fn unname_call(&mut self, own: FileId, call: &StoredNetCall, unlinked: &mut Vec<FileId>) {
        match call {
            StoredNetCall::TargetOnly(target) => {
                if target.file_id != own {
                    self.unname_file(target.file_id, unlinked);
                }
            }
            StoredNetCall::Full(site) => self.unname_fact(own, &*site.0, unlinked),
        }
    }

    fn name_fact(&mut self, own: FileId, fact: &dyn DerivedFact, linked: &mut Vec<FileId>) {
        for file_id in fact.named_files(own) {
            self.name_file(file_id, linked);
        }
    }

    fn unname_fact(&mut self, own: FileId, fact: &dyn DerivedFact, unlinked: &mut Vec<FileId>) {
        for file_id in fact.named_files(own) {
            self.unname_file(file_id, unlinked);
        }
    }

    /// The sites as one fingerprint, for comparing two analyses.
    pub(super) fn fingerprint(&self, file_id: FileId) -> Fingerprint {
        derivation::in_file(Some(file_id), || {
            let calls = self
                .sorted_calls()
                .into_iter()
                .flat_map(|(_, calls)| calls)
                .map(|(range, call)| (NetSiteKind::Calls, *range, call.fingerprint(file_id)));
            let helpers = self
                .sorted_helpers()
                .into_iter()
                .map(|(range, (_, fp))| (NetSiteKind::Helper, range, *fp));
            calls
                .chain(helpers)
                .map(|(kind, range, fingerprint)| {
                    derivation::fingerprint_of(&(
                        kind as u8,
                        derivation::Local(&range),
                        fingerprint,
                    ))
                })
                .fold(0u64, u64::wrapping_add)
                .max(1)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fact;

    impl DerivedFact for Fact {
        fn fingerprint(&self) -> Fingerprint {
            1
        }
    }

    fn sites_with(fact: Arc<dyn DerivedFact>) -> FileNetSites {
        let mut sites = FileNetSites::default();
        let call = TextRange::new(0.into(), 4.into());
        sites.insert_calls(
            FileId::new(1),
            call,
            vec![(call, StoredNetCall::Full(Box::new((fact, 1))))],
            &mut Vec::new(),
            &mut Vec::new(),
        );
        sites
    }

    /// Sites that file another fact under the same fingerprint are not the
    /// same: an install that took them for unchanged would keep the old fact.
    #[test]
    fn sites_filing_another_fact_with_the_same_fingerprint_differ() {
        let fact: Arc<dyn DerivedFact> = Arc::new(Fact);

        assert_eq!(sites_with(fact.clone()), sites_with(fact));
        assert_ne!(sites_with(Arc::new(Fact)), sites_with(Arc::new(Fact)));
    }
}
