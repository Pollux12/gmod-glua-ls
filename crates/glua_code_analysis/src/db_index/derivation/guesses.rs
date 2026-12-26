//! Guesses: one run of a file's local fallbacks guesses each declaration from
//! that declaration's own uses, so what it read and wrote for each is filed
//! apart, as a [`DerivationKind::LocalGuess`]: a loop closes through the
//! guesses it rests on, not through every guess of the file.
//!
//! The run itself keeps every read and is what the engine evaluates; the
//! outputs are filed under the guesses alone.

use std::collections::BTreeMap;

use rustc_hash::FxHashMap;

use super::{
    DerivationId, DerivationKind, Evaluation, FactKey, HashedKey, KeyIdx, RECORDER,
    frames::{self, OpenFrame},
};
use crate::{LuaDeclId, LuaTypeOwner};

/// What an evaluation of local fallbacks notes of its guesses while it runs.
#[derive(Debug, Default)]
pub(super) struct GuessLog {
    /// The part of the read log made for each guess, a guess in any number of
    /// parts.
    spans: Vec<(DerivationId, std::ops::Range<u32>)>,
    /// The guess of each key that does not name its declaration.
    claims: FxHashMap<HashedKey, DerivationId>,
}

/// One guess of an ended evaluation.
#[derive(Debug)]
pub(crate) struct Guess {
    pub(crate) id: DerivationId,
    /// In no order, and any of them more than once.
    pub(super) reads: Vec<KeyIdx>,
    pub(super) outputs: Vec<HashedKey>,
}

/// While it lives, what the evaluation recording on this thread reads is read
/// for one declaration's guess.
#[must_use]
pub struct GuessScope(Option<(OpenFrame, DerivationId)>);

/// Reads from here on, until the scope drops, are read to guess `decl_id`. What
/// it is guessed from must not include a memo of an earlier guess that cannot
/// vouch for its reads (see [`crate::LuaInferCache::clear`]).
pub fn guess_scope(decl_id: LuaDeclId) -> GuessScope {
    GuessScope(frames::open_frame().map(|frame| (frame, DerivationId::guess(decl_id))))
}

impl Drop for GuessScope {
    fn drop(&mut self) {
        let Some((frame, id)) = self.0.take() else {
            return;
        };
        RECORDER.with(|r| {
            if let Some(evaluation) = r.current.borrow_mut().as_mut()
                && let Some(span) = frames::end_span(evaluation, frame)
            {
                evaluation
                    .guesses
                    .get_or_insert_default()
                    .spans
                    .push((id, span));
            }
        });
    }
}

/// Files `key`, about to be written, as guessed for `decl_id`. A type
/// published for a declaration is that declaration's unclaimed.
pub fn claim_guess(decl_id: LuaDeclId, key: FactKey) {
    RECORDER.with(|r| {
        if let Some(evaluation) = r.current.borrow_mut().as_mut() {
            evaluation
                .guesses
                .get_or_insert_default()
                .claims
                .insert(HashedKey::new(key), DerivationId::guess(decl_id));
        }
    });
}

impl Evaluation {
    /// The guesses an evaluation of local fallbacks wrote, each with what it
    /// read, in canonical order; none for any other evaluation. What no guess
    /// claims is filed as read from everything the evaluation read.
    pub(crate) fn take_guesses(&mut self) -> Vec<Guess> {
        let log = self.guesses.take().unwrap_or_default();
        if self.id.kind != DerivationKind::LocalFallbacks || self.outputs.is_empty() {
            return Vec::new();
        }
        let unclaimed = DerivationId::unclaimed_guess(self.id.file_id);
        let mut outputs = BTreeMap::<DerivationId, Vec<HashedKey>>::new();
        for key in &self.outputs {
            let guess = log.claims.get(key).copied().unwrap_or_else(|| {
                let owner = key.key().as_fallback_owner();
                match owner.or_else(|| key.key().as_type_owner()) {
                    Some(LuaTypeOwner::Decl(decl_id)) => DerivationId::guess(decl_id),
                    _ => unclaimed,
                }
            });
            outputs.entry(guess).or_default().push(key.clone());
        }
        let mut reads = FxHashMap::<DerivationId, Vec<KeyIdx>>::default();
        for (guess, span) in log.spans {
            if outputs.contains_key(&guess) {
                reads
                    .entry(guess)
                    .or_default()
                    .extend_from_slice(&self.log[span.start as usize..span.end as usize]);
            }
        }
        outputs
            .into_iter()
            .map(|(id, mut outputs)| {
                outputs.sort_unstable_by_key(|key| key.hash);
                outputs.dedup();
                let reads = if id == unclaimed {
                    self.read.clone()
                } else {
                    reads.remove(&id).unwrap_or_default()
                };
                Guess { id, reads, outputs }
            })
            .collect()
    }
}
