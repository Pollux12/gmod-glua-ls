//! Keeps the derivations of an edited file that the edit leaves standing: their
//! records stay in the reader graph under the ids the edit gave them, and what
//! they stored is filed again where the edit moved it. One the edit moved a read
//! of is checked and evaluated as a reader in any other file is.

use rustc_hash::{FxHashMap, FxHashSet};

use super::engine::{Engine, InFlight, unrecorded_reads};
use crate::db_index::PreservedFact;
use crate::db_index::derivation::{
    self, DerivationId, DerivationKind, FactKey, HashedKey, ReaderGraph,
};
use crate::vfs::Standing;
use crate::{DbIndex, FileId, FileRemap};

/// What of the files about to be rebuilt may be kept.
pub(super) struct Candidates<'a> {
    /// What the edits being taken in leave of each file with the rules it had.
    pub(super) standing: &'a FxHashMap<FileId, Standing>,
    /// What the edits before them left to settle.
    pub(super) in_flight: InFlight,
}

impl Candidates<'_> {
    /// Whether what `id` stored is what a run that settled left. What ran since
    /// may have read what had yet to settle.
    fn is_settled(&self, graph: &ReaderGraph, id: DerivationId) -> bool {
        !self.in_flight.unsettled.contains(&id) && !graph.ran_since_settled(&id)
    }
}

/// The derivations of the files about to be rebuilt that are kept.
#[derive(Default)]
pub(super) struct Preserved {
    /// The id each had, and the one the edit gave it.
    moved: FxHashMap<DerivationId, DerivationId>,
    /// What each stored, under the id the edit gave it, in order.
    facts: Vec<(DerivationId, Vec<PreservedFact>)>,
    /// What those that had yet to be checked read that may have moved.
    unchecked: Vec<HashedKey>,
}

impl Preserved {
    /// Takes what those of `file_ids`' derivations stored that settled and that
    /// `engine`'s edits leave standing, and has their records hold what a file's
    /// own derivations read of it without one.
    pub(super) fn take(
        db: &mut DbIndex,
        engine: &Engine,
        file_ids: &[FileId],
        candidates: &Candidates,
    ) -> Self {
        let mut moved = FxHashMap::default();
        let mut images = FxHashSet::default();
        for file_id in file_ids {
            // A file whose index was dropped outside a run stores nothing.
            if db.get_module_index().registered_path(*file_id).is_none() {
                continue;
            }
            let Some(tree) = db.get_vfs().get_syntax_tree(file_id) else {
                continue;
            };
            let root = tree.get_red_root();
            let graph = db.reader_graph();
            for id in graph.derivations_of_file(*file_id) {
                if let Some(image) = engine.standing_image(candidates.standing, id)
                    && image.syntax_id().to_node_from_root(&root).is_some()
                    && candidates.is_settled(graph, id)
                    && can_take(graph, id)
                    && images.insert(image)
                {
                    moved.insert(id, image);
                }
            }
        }
        let graph = db.reader_graph();
        let mut taken = moved
            .iter()
            .filter_map(|(id, image)| {
                let facts = primary_outputs(graph, *id)
                    .map(|key| db.snapshot_fact(key))
                    .collect::<Option<Vec<_>>>()?;
                Some((*id, (*image, facts)))
            })
            .collect::<FxHashMap<_, _>>();
        let mut kept = taken.keys().copied().collect();
        retain_whole(graph, &mut kept);
        moved.retain(|id, _| kept.contains(id));

        let mut ids = kept.into_iter().collect::<Vec<_>>();
        ids.sort_unstable();
        let facts = ids.iter().filter_map(|id| taken.remove(id)).collect();
        let graph = db.reader_graph();
        let unchecked = ids
            .iter()
            .filter(|id| candidates.in_flight.unchecked.contains(id))
            .flat_map(|id| graph.reads_of(*id))
            .cloned()
            .map(HashedKey::new)
            .filter(|key| engine.may_have_touched(key))
            .collect();
        for of_file in ids.chunk_by(|left, right| left.file_id == right.file_id) {
            let file_id = of_file[0].file_id;
            if !matches!(
                candidates.standing.get(&file_id),
                Some(Standing::Statements(_))
            ) {
                continue;
            }
            let reads = unrecorded_reads(db, file_id);
            for id in of_file {
                db.reader_graph_mut().add_reads(*id, &reads);
            }
        }
        Self {
            moved,
            facts,
            unchecked,
        }
    }

    /// The keys whose readers have to be checked for those kept that had yet to
    /// be, positioned as before the edits.
    pub(super) fn take_unchecked(&mut self) -> Vec<HashedKey> {
        std::mem::take(&mut self.unchecked)
    }

    pub(super) fn moved(&self) -> &FxHashMap<DerivationId, DerivationId> {
        &self.moved
    }

    pub(super) fn contains(&self, id: &DerivationId) -> bool {
        self.moved.contains_key(id)
    }

    /// The ids the edit gave those kept.
    pub(super) fn images(&self) -> FxHashSet<DerivationId> {
        self.moved.values().copied().collect()
    }

    /// Files again what each stored, where `remaps` of the edited files moved
    /// it, and queues each that stored a position an edit destroyed or stored
    /// over what the source layer now leaves otherwise. Returns every key whose
    /// value may have changed.
    pub(super) fn restore(
        self,
        db: &mut DbIndex,
        engine: &mut Engine,
        remaps: Vec<FileRemap>,
    ) -> Vec<HashedKey> {
        let remaps = remaps
            .into_iter()
            .map(FileRemap::from_before)
            .collect::<Vec<_>>();
        let carried = self
            .facts
            .into_iter()
            .map(|(id, facts)| {
                let facts = facts
                    .into_iter()
                    .map(|fact| {
                        remaps
                            .iter()
                            .try_fold(fact, PreservedFact::remap)
                            .filter(|fact| db.stands_on_source(fact))
                    })
                    .collect::<Option<Vec<_>>>();
                (id, facts)
            })
            .collect::<Vec<_>>();
        let mut kept = carried
            .iter()
            .filter(|(_, facts)| facts.is_some())
            .map(|(id, _)| *id)
            .collect::<FxHashSet<_>>();
        if kept.len() < carried.len() {
            retain_whole(db.reader_graph(), &mut kept);
        }

        db.get_member_index_mut().move_path_classes(&self.moved);
        let mut touched = Vec::new();
        let lost = carried
            .iter()
            .map(|(id, _)| *id)
            .filter(|id| !kept.contains(id))
            .collect::<Vec<_>>();
        engine.note_standing_lost(db, &lost);
        let lost = db.reader_graph_mut().detach_derivations(&lost);
        for (id, facts) in carried {
            let Some(facts) = facts.filter(|_| kept.contains(&id)) else {
                continue;
            };
            // Its record stands: what is recorded here only says what moved.
            let _recording = derivation::begin(id);
            for fact in facts {
                db.restore_fact(fact);
            }
            let restored = derivation::end();
            touched.extend(restored.moved().cloned());
            let (_, _, written) = restored.into_parts(|_| derivation::ABSENT);
            touched.extend(written);
        }
        // What was kept is filed under the classes the lost proposed with it,
        // and moves off them as they go.
        for (id, outputs) in lost {
            for key in outputs.iter().filter(|key| is_own_path_class(id, key)) {
                touched.extend(derivation::capture_writes(|| db.reset_fact(key)));
            }
            touched.extend(outputs);
            engine.changed(id);
        }
        engine.note_standing_preserved(kept);
        touched
    }
}

fn primary_outputs(graph: &ReaderGraph, id: DerivationId) -> impl Iterator<Item = &FactKey> {
    graph.outputs_of(id).filter(|key| key.is_primary())
}

/// Whether what `id` stored can be filed again without evaluating it. What rests
/// on a guess is guessed again with its file, and a fact another file owns stays
/// in the indexes while its file does.
fn can_take(graph: &ReaderGraph, id: DerivationId) -> bool {
    is_preservable(id)
        && primary_outputs(graph, id).all(|key| {
            DbIndex::supports_standing_snapshot(key)
                && (key.owning_file() == Some(id.file_id) || is_own_path_class(id, key))
        })
        && graph
            .reads_of(id)
            .all(|key| key.as_fallback_owner().is_none())
}

/// Whether `key` is the class candidates `id` itself proposed, which outlive
/// the index of its file.
fn is_own_path_class(id: DerivationId, key: &FactKey) -> bool {
    matches!(key, FactKey::PathClassContrib(proposer) if proposer.to_id() == id)
}

/// The calls outside every function are one derivation of the whole chunk, which
/// no edit leaves standing.
fn is_preservable(id: DerivationId) -> bool {
    match id.kind {
        DerivationKind::CallTarget
        | DerivationKind::CallSiteParam
        | DerivationKind::DynamicFieldWrite
        | DerivationKind::NetHelper
        | DerivationKind::Guard => true,
        DerivationKind::NetCall => id.syntax_id().get_kind() != glua_parser::LuaSyntaxKind::Chunk,
        kind => kind.is_statement(),
    }
}

/// Drops from `kept` whatever shares a primary fact or a loop with a derivation
/// that is not in it, until none does: the two run together or not at all. A
/// source layer shares a fact without that where the fact lies over what it
/// left.
fn retain_whole(graph: &ReaderGraph, kept: &mut FxHashSet<DerivationId>) {
    loop {
        let shares = |id: &DerivationId| {
            primary_outputs(graph, *id).any(|key| {
                graph
                    .producers_of_fact(key)
                    .any(|producer| !kept.contains(&producer) && !is_own_source_of(producer, key))
            })
        };
        let mut split = kept.iter().copied().filter(shares).collect::<Vec<_>>();
        for (_, held, others) in graph.loops_holding(kept.iter().copied()) {
            if !others.is_empty() {
                split.extend(held);
            }
        }
        if split.is_empty() {
            return;
        }
        for id in split {
            kept.remove(&id);
        }
    }
}

/// Whether `producer` is the source layer whose value under `key` derivations
/// store over.
fn is_own_source_of(producer: DerivationId, key: &FactKey) -> bool {
    producer.kind == DerivationKind::Source
        && key.owning_file() == Some(producer.file_id)
        && DbIndex::layers_over_source(key)
}
