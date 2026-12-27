use crate::FileId;
// Source-owned class-loader contributions folded into each target file.
// Dependency graph and lexical inference adapters are intentionally separate.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct LoaderClassShape {
    // Source positions and wrapper spelling do not change what the target sees.
    pub slot: String,
    pub name: String,
    pub base: Option<String>,
    pub getters: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LoaderClassContribution {
    pub target: FileId,
    pub shape: LoaderClassShape,
    pub realm_bits: u8,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LoaderClassSelection {
    Absent,
    Unique {
        shape: LoaderClassShape,
        covered: u8,
    },
    Conflict,
}

impl LoaderClassSelection {
    pub(crate) fn definite_in(&self, considered: u8) -> Option<&LoaderClassShape> {
        match self {
            Self::Unique { shape, covered }
                if considered != 0 && considered & covered == considered =>
            {
                Some(shape)
            }
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct LoaderClassProjection {
    source: BTreeMap<FileId, BTreeMap<FileId, BTreeMap<LoaderClassShape, u8>>>,
    // The reverse buckets contain only resolved and still live source rows.
    target: BTreeMap<FileId, BTreeMap<FileId, BTreeMap<LoaderClassShape, u8>>>,
    // Materialized semantic target value; hot readers and fingerprinting
    // borrow this map and never rescan source contributions.
    folded: BTreeMap<FileId, BTreeMap<LoaderClassShape, u8>>,
}

impl LoaderClassProjection {
    /// Replace or withdraw a whole source's *published* contribution. A
    /// transient syntax reset is not a publication and never calls this.
    ///
    /// Returns only targets whose semantic class plan changed. The adapter
    /// still registers each source's owned key every evaluation; the engine
    /// uses the projection fingerprint to avoid invalidating equal readers.
    pub(crate) fn replace(
        &mut self,
        source: FileId,
        contributions: impl IntoIterator<Item = LoaderClassContribution>,
    ) -> Vec<FileId> {
        let mut next = BTreeMap::<FileId, BTreeMap<LoaderClassShape, u8>>::new();
        for LoaderClassContribution {
            target,
            shape,
            realm_bits,
        } in contributions
        {
            // Unknown or unresolved realms are not authorization to create
            // names. The adapter passes explicit realm evidence.
            if realm_bits != 0 {
                *next.entry(target).or_default().entry(shape).or_default() |= realm_bits;
            }
        }
        let old = self.source.get(&source);
        if old.is_some_and(|old| old == &next) || (old.is_none() && next.is_empty()) {
            return Vec::new();
        }
        let affected = old
            .into_iter()
            .flat_map(|r| r.keys().copied())
            .chain(next.keys().copied())
            .collect::<BTreeSet<_>>();
        for &target in &affected {
            if let Some(roles) = next.get(&target) {
                self.target
                    .entry(target)
                    .or_default()
                    .insert(source, roles.clone());
            } else if let Some(bucket) = self.target.get_mut(&target) {
                bucket.remove(&source);
                if bucket.is_empty() {
                    self.target.remove(&target);
                }
            }
        }
        if next.is_empty() {
            self.source.remove(&source);
        } else {
            self.source.insert(source, next);
        }
        let mut changed = Vec::new();
        for target in affected {
            let next = self.fold_sources(target);
            if next.is_empty() {
                if self.folded.remove(&target).is_some() {
                    changed.push(target);
                }
            } else if self.folded.get(&target) != Some(&next) {
                self.folded.insert(target, next);
                changed.push(target);
            }
        }
        changed
    }

    /// Removal/rename of a real target never waits for caller text to change.
    /// Republish existing callers after they resolve the target's new path.
    pub(crate) fn withdraw_target(&mut self, target: FileId) -> Vec<FileId> {
        let Some(by_source) = self.target.remove(&target) else {
            return Vec::new();
        };
        self.folded.remove(&target);
        let callers = by_source.into_keys().collect::<Vec<_>>();
        for caller in &callers {
            if let Some(plans) = self.source.get_mut(caller) {
                plans.remove(&target);
                if plans.is_empty() {
                    self.source.remove(caller);
                }
            }
        }
        callers
    }

    pub(crate) fn has_source(&self, source: FileId) -> bool {
        self.source.contains_key(&source)
    }

    pub(crate) fn folded(&self, target: FileId) -> Option<&BTreeMap<LoaderClassShape, u8>> {
        self.folded.get(&target)
    }

    pub(crate) fn targets(&self) -> impl Iterator<Item = FileId> + '_ {
        self.folded.keys().copied()
    }

    fn fold_sources(&self, target: FileId) -> BTreeMap<LoaderClassShape, u8> {
        let mut combined = BTreeMap::new();
        if let Some(sources) = self.target.get(&target) {
            for source in sources.values() {
                for (shape, realms) in source {
                    *combined.entry(shape.clone()).or_default() |= *realms;
                }
            }
        }
        combined
    }

    /// Validate conflicts against a consumer's proven realm. A consumer that
    /// needs one shared shape abstains rather than arbitrarily picking a plan.
    /// The adapter records this target even when no contribution exists yet.
    pub(crate) fn select(&self, target: FileId, realm_bits: u8) -> LoaderClassSelection {
        let Some(by_shape) = self.folded.get(&target) else {
            return LoaderClassSelection::Absent;
        };
        let mut shapes = by_shape.iter().filter_map(|(shape, bits)| {
            let covered = bits & realm_bits;
            (covered != 0).then_some((shape, covered))
        });
        match (shapes.next(), shapes.next()) {
            (None, _) => LoaderClassSelection::Absent,
            (Some((shape, covered)), None) => LoaderClassSelection::Unique {
                shape: shape.clone(),
                covered,
            },
            (Some(_), Some(_)) => LoaderClassSelection::Conflict,
        }
    }
}
