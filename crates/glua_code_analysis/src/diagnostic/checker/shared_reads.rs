//! What a file's diagnostics read of the data every file's share, which
//! checkers read without recording the facts it was computed from.

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::SharedDiagnosticData;
use crate::db_index::derivation::Parts;
use crate::{FileId, WorkspaceId};

/// When a piece of the shared data was computed: later data has a greater one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct SharedVersion(u64);

impl SharedVersion {
    pub(crate) fn next() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// A piece of the shared data as a checker reads it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum SharedRead {
    GmMethodRealms,
    RequiredFields,
    PropertyNames,
    SendFlows,
    /// The realms of the access paths of one shard of them.
    PathRealms(u16),
    /// The realms the declarations of a file resolve to as callees.
    CalleeRealms(FileId),
}

/// The version of each piece of the shared data that is held whole.
#[derive(Debug, Clone, Copy)]
pub(crate) struct WholeVersions {
    gm_method_realms: SharedVersion,
    required_fields: SharedVersion,
    property_names: SharedVersion,
    send_flows: SharedVersion,
}

impl WholeVersions {
    pub(crate) fn all(version: SharedVersion) -> Self {
        Self {
            gm_method_realms: version,
            required_fields: version,
            property_names: version,
            send_flows: version,
        }
    }
}

impl SharedDiagnosticData {
    /// Gives each piece that `held` holds the same value of the version it has
    /// there.
    pub(crate) fn keep_versions(&mut self, held: &Self) {
        let mut versions = self.whole_versions;
        if same_values(&self.gm_method_realms, &held.gm_method_realms) {
            versions.gm_method_realms = held.whole_versions.gm_method_realms;
        }
        if Arc::ptr_eq(&self.missing_required_fields, &held.missing_required_fields) {
            versions.required_fields = held.whole_versions.required_fields;
        }
        if Arc::ptr_eq(
            &self.property_name_candidates,
            &held.property_name_candidates,
        ) {
            versions.property_names = held.whole_versions.property_names;
        }
        if Arc::ptr_eq(&self.sorted_send_flows, &held.sorted_send_flows) {
            versions.send_flows = held.whole_versions.send_flows;
        }
        self.whole_versions = versions;
    }

    /// The version of what `read` reads for a file of `workspace_id`, or `None`
    /// if there is none.
    fn version_of(&self, workspace_id: WorkspaceId, read: SharedRead) -> Option<SharedVersion> {
        match read {
            SharedRead::GmMethodRealms => Some(self.whole_versions.gm_method_realms),
            SharedRead::RequiredFields => Some(self.whole_versions.required_fields),
            SharedRead::PropertyNames => Some(self.whole_versions.property_names),
            SharedRead::SendFlows => Some(self.whole_versions.send_flows),
            SharedRead::PathRealms(shard) => self
                .realm_call_candidates_by_workspace
                .get(&workspace_id)?
                .version_of(shard),
            SharedRead::CalleeRealms(file_id) => self
                .callee_realms_by_workspace
                .get(&workspace_id)?
                .version_of(file_id),
        }
    }
}

fn same_values<T>(now: &HashMap<WorkspaceId, Arc<T>>, held: &HashMap<WorkspaceId, Arc<T>>) -> bool {
    now.len() == held.len()
        && now.iter().all(|(workspace_id, value)| {
            held.get(workspace_id)
                .is_some_and(|held| Arc::ptr_eq(value, held))
        })
}

/// What a file's diagnostics read of the shared data, and the parts that read
/// each piece.
#[derive(Debug, Clone)]
pub(crate) struct SharedReads {
    workspace_id: WorkspaceId,
    /// The version of the shared data read, if there was any.
    version: Option<SharedVersion>,
    /// Sorted, each piece once.
    reads: Box<[(SharedRead, Parts)]>,
}

impl SharedReads {
    pub(super) fn new(
        workspace_id: WorkspaceId,
        shared: Option<&SharedDiagnosticData>,
        reads: impl IntoIterator<Item = (SharedRead, Parts)>,
    ) -> Self {
        Self {
            workspace_id,
            version: shared.map(|shared| shared.version),
            reads: merged(reads.into_iter().collect()),
        }
    }

    /// The parts that read a piece that `shared` holds another value of.
    pub(crate) fn moved_parts(&self, shared: Option<&SharedDiagnosticData>) -> Parts {
        let moved = |read: SharedRead| {
            let (Some(seen), Some(shared)) = (self.version, shared) else {
                return true;
            };
            shared
                .version_of(self.workspace_id, read)
                .is_none_or(|version| version > seen)
        };
        self.reads
            .iter()
            .filter(|(read, _)| moved(*read))
            .fold(Parts::NONE, |held, (_, parts)| held | *parts)
    }

    /// Adds what the parts other than `checked` read when they last were.
    pub(crate) fn keep(&mut self, last: &Self, checked: Parts) {
        let kept = last
            .reads
            .iter()
            .map(|(read, parts)| (*read, parts.without(checked)))
            .filter(|(_, parts)| !parts.is_empty());
        self.reads = merged(self.reads.iter().copied().chain(kept).collect());
    }
}

#[cfg(test)]
impl Default for SharedReads {
    fn default() -> Self {
        Self::new(WorkspaceId::MAIN, None, [])
    }
}

fn merged(mut reads: Vec<(SharedRead, Parts)>) -> Box<[(SharedRead, Parts)]> {
    reads.sort_unstable_by_key(|(read, _)| *read);
    reads.dedup_by(|next, kept| {
        let same = next.0 == kept.0;
        if same {
            kept.1 |= next.1;
        }
        same
    });
    reads.into_boxed_slice()
}
