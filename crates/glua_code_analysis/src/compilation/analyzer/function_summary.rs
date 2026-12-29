//! Each file's function-body summaries: what its functions' syntax and local
//! references decide, built with its source layer so that other files' passes
//! read them instead of walking the bodies.

use std::hash::{Hash, Hasher};
use std::sync::Arc;

use glua_parser::{
    BinaryOperator, LuaAssignStat, LuaAstNode, LuaAstToken, LuaBlock, LuaChunk, LuaClosureExpr,
    LuaExpr, LuaIndexExpr, LuaIndexKey, LuaLocalFuncStat, LuaLocalStat, LuaNameExpr, LuaReturnStat,
    LuaStat, LuaVarExpr,
};
use rowan::{TextRange, TextSize};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use super::{
    call_site_params::{self, FormalActual, formal_actual_status},
    dynamic_field,
};
use crate::db_index::derivation::{
    DerivedFact, FactKey, Fingerprint, fingerprint_of, hash_local, in_file,
};
use crate::{DbIndex, FileId, LuaDeclExtra, LuaDeclId, LuaSignatureId};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum InstallerReceiver {
    Captured {
        name: SmolStr,
        table: crate::InFiled<TextRange>,
    },
    Param {
        param_idx: u16,
    },
    ImplicitSelf,
    Path {
        path: SmolStr,
    },
}

impl InstallerReceiver {
    pub(crate) fn sort_key(&self) -> (u8, &str, u32, u32) {
        match self {
            Self::Captured { name, table } => (
                0,
                name.as_str(),
                table.value.start().into(),
                table.value.end().into(),
            ),
            Self::Param { param_idx } => (1, "", *param_idx as u32, 0),
            Self::ImplicitSelf => (2, "", 0, 0),
            Self::Path { path } => (3, path.as_str(), 0, 0),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum InstallerKeySource {
    Literal(SmolStr),
    Integer(i64),
    Boolean(bool),
    Nil,
    Param {
        param_idx: u16,
    },
    ParamField {
        param_idx: u16,
        field: SmolStr,
    },
    Concat {
        parts: Vec<InstallerKeySource>,
    },
    Default {
        left: Box<InstallerKeySource>,
        right: Box<InstallerKeySource>,
    },
    ToString {
        inner: Box<InstallerKeySource>,
    },
}

impl InstallerKeySource {
    /// Whether the function's body names the key itself.
    pub(crate) fn is_fixed(&self) -> bool {
        matches!(self, Self::Literal(_) | Self::Integer(_) | Self::Boolean(_))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum InstallerRhsSource {
    Param {
        param_idx: u16,
    },
    ParamField {
        param_idx: u16,
        field: SmolStr,
    },
    Nil,
    /// A known write whose value cannot be recovered from the call site.
    Unknown,
    Definition {
        range: TextRange,
        content: Fingerprint,
    },
}

impl InstallerRhsSource {
    fn variant_rank(&self) -> u8 {
        match self {
            Self::Param { .. } => 0,
            Self::Nil => 1,
            Self::Definition { .. } => 2,
            Self::ParamField { .. } => 3,
            Self::Unknown => 4,
        }
    }
}

impl PartialOrd for InstallerRhsSource {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for InstallerRhsSource {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Param { param_idx: left }, Self::Param { param_idx: right }) => left.cmp(right),
            (Self::Nil, Self::Nil) => std::cmp::Ordering::Equal,
            (
                Self::Definition {
                    range: left_range,
                    content: left_content,
                },
                Self::Definition {
                    range: right_range,
                    content: right_content,
                },
            ) => (left_range.start(), left_range.end(), *left_content).cmp(&(
                right_range.start(),
                right_range.end(),
                *right_content,
            )),
            (
                Self::ParamField {
                    param_idx: left_idx,
                    field: left_field,
                },
                Self::ParamField {
                    param_idx: right_idx,
                    field: right_field,
                },
            ) => (left_idx, left_field).cmp(&(right_idx, right_field)),
            _ => self.variant_rank().cmp(&other.variant_rank()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct NestedInstallerEffect {
    pub(crate) receiver: InstallerReceiver,
    pub(crate) key: InstallerKeySource,
    pub(crate) lhs: crate::InFiled<TextRange>,
}

impl Hash for NestedInstallerEffect {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_installer_receiver(&self.receiver, state);
        self.key.hash(state);
        self.lhs.hash(state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct InstallerEffect {
    pub(crate) ordinal: u32,
    pub(crate) receiver: InstallerReceiver,
    pub(crate) lhs: crate::InFiled<TextRange>,
    pub(crate) key: InstallerKeySource,
    pub(crate) rhs: InstallerRhsSource,
    pub(crate) conditional: bool,
    /// Whether it writes a fixed key of a parameter, whatever table the callers
    /// of the function pass there.
    pub(crate) on_passed_table: bool,
    pub(crate) forwarding: Vec<crate::InFiled<TextRange>>,
    pub(crate) chain: Vec<LuaSignatureId>,
    pub(crate) nested: Vec<NestedInstallerEffect>,
}

impl Hash for InstallerEffect {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.ordinal.hash(state);
        hash_installer_receiver(&self.receiver, state);
        self.lhs.hash(state);
        self.key.hash(state);
        self.rhs.hash(state);
        self.conditional.hash(state);
        self.on_passed_table.hash(state);
        self.forwarding.hash(state);
        self.chain.hash(state);
        self.nested.hash(state);
    }
}

fn hash_installer_receiver<H: Hasher>(receiver: &InstallerReceiver, state: &mut H) {
    match receiver {
        InstallerReceiver::Captured { name, table } => {
            0u8.hash(state);
            name.as_str().hash(state);
            table.hash(state);
        }
        InstallerReceiver::Param { param_idx } => {
            1u8.hash(state);
            param_idx.hash(state);
        }
        InstallerReceiver::ImplicitSelf => 2u8.hash(state),
        InstallerReceiver::Path { path } => {
            3u8.hash(state);
            path.as_str().hash(state);
        }
    }
}

fn hash_installer_rhs<H: Hasher>(rhs: &InstallerRhsSource, state: &mut H) {
    match rhs {
        InstallerRhsSource::Param { param_idx } => {
            0u8.hash(state);
            param_idx.hash(state);
        }
        InstallerRhsSource::ParamField { param_idx, field } => {
            3u8.hash(state);
            param_idx.hash(state);
            field.hash(state);
        }
        InstallerRhsSource::Nil => 1u8.hash(state),
        InstallerRhsSource::Unknown => 4u8.hash(state),
        InstallerRhsSource::Definition { range, content } => {
            2u8.hash(state);
            range.len().hash(state);
            content.hash(state);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OpenReceiver {
    pub(crate) receiver: InstallerReceiver,
}

impl Hash for OpenReceiver {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_installer_receiver(&self.receiver, state);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct InstallerSummary {
    pub(crate) represented: bool,
    pub(crate) effects: Vec<InstallerEffect>,
    pub(crate) open_receivers: Vec<OpenReceiver>,
}

impl InstallerSummary {
    /// Content digest without source positions: an unrelated edit that shifts
    /// the function's body does not move this value.
    pub(crate) fn semantic_digest(&self) -> Fingerprint {
        let mut effects = self.effects.iter().collect::<Vec<_>>();
        effects.sort_by_key(|effect| {
            (
                match &effect.receiver {
                    InstallerReceiver::Captured { name, .. } => {
                        (0u8, name.clone(), 0u16, String::new())
                    }
                    InstallerReceiver::Param { param_idx } => {
                        (1u8, SmolStr::new(""), *param_idx, String::new())
                    }
                    InstallerReceiver::ImplicitSelf => (2u8, SmolStr::new(""), 0, String::new()),
                    InstallerReceiver::Path { path } => {
                        (3u8, SmolStr::new(""), 0, path.to_string())
                    }
                },
                effect.key.clone(),
                effect.rhs.clone(),
                effect.conditional,
                effect.on_passed_table,
                effect.forwarding.len(),
                effect.nested.len(),
            )
        });
        let mut open_receivers = self.open_receivers.iter().collect::<Vec<_>>();
        open_receivers
            .sort_by(|left, right| left.receiver.sort_key().cmp(&right.receiver.sort_key()));
        open_receivers
            .dedup_by(|left, right| left.receiver.sort_key() == right.receiver.sort_key());
        let mut hasher = std::hash::DefaultHasher::new();
        self.represented.hash(&mut hasher);
        effects.len().hash(&mut hasher);
        for effect in effects {
            match &effect.receiver {
                InstallerReceiver::Captured { name, .. } => {
                    0u8.hash(&mut hasher);
                    name.as_str().hash(&mut hasher);
                }
                InstallerReceiver::Param { param_idx } => {
                    1u8.hash(&mut hasher);
                    param_idx.hash(&mut hasher);
                }
                InstallerReceiver::ImplicitSelf => 2u8.hash(&mut hasher),
                InstallerReceiver::Path { path } => {
                    3u8.hash(&mut hasher);
                    path.as_str().hash(&mut hasher);
                }
            }
            effect.key.hash(&mut hasher);
            hash_installer_rhs(&effect.rhs, &mut hasher);
            effect.conditional.hash(&mut hasher);
            effect.on_passed_table.hash(&mut hasher);
            effect.forwarding.len().hash(&mut hasher);
            let mut nested = effect.nested.iter().collect::<Vec<_>>();
            nested.sort_by_key(|entry| {
                (
                    entry.receiver.sort_key(),
                    entry.key.clone(),
                    entry.lhs.value.len(),
                )
            });
            nested.len().hash(&mut hasher);
            for entry in nested {
                match &entry.receiver {
                    InstallerReceiver::Captured { name, .. } => {
                        0u8.hash(&mut hasher);
                        name.as_str().hash(&mut hasher);
                    }
                    InstallerReceiver::Param { param_idx } => {
                        1u8.hash(&mut hasher);
                        param_idx.hash(&mut hasher);
                    }
                    InstallerReceiver::ImplicitSelf => 2u8.hash(&mut hasher),
                    InstallerReceiver::Path { path } => {
                        3u8.hash(&mut hasher);
                        path.as_str().hash(&mut hasher);
                    }
                }
                entry.key.hash(&mut hasher);
            }
        }
        open_receivers.len().hash(&mut hasher);
        for receiver in open_receivers {
            crate::db_index::derivation::fingerprint_of(receiver).hash(&mut hasher);
        }
        let digest = hasher.finish();
        if digest == 0 { 1 } else { digest }
    }
}

/// A file's function summaries, each keyed by its closure's position.
#[derive(Debug, Default)]
pub(crate) struct FileFunctionSummaries {
    /// The closures whose body writes `table_param[key_param]`.
    pub(super) field_setter_helpers: FxHashMap<TextSize, Vec<dynamic_field::FieldSetterHelper>>,
    /// The parameters each function statement assigns to.
    pub(super) mutated_params: FxHashMap<TextSize, Vec<usize>>,
    /// The parameters each function installs named members on.
    pub(super) installer_params: FxHashMap<TextSize, Vec<usize>>,
    /// The parameters each function assigns named fields onto.
    pub(super) filled_params: FxHashMap<TextSize, Vec<usize>>,
    /// The closures whose unmutated explicit `self` parameter is returned.
    pub(super) returns_explicit_self: FxHashSet<TextSize>,
    /// Access path → the signatures of the function statements declaring it,
    /// by position. Left out of the fingerprint: only the file's own passes
    /// read it, and its source layer replaces them.
    pub(super) source_signatures: FxHashMap<String, Vec<LuaSignatureId>>,
    /// Per-signature projections of writes to captured table locals, keyed by
    /// the closure's position. Left out of the whole-file fingerprint: callers
    /// read [`FactKey::InstallerSummary`] per signature instead.
    pub(super) installer_summaries: FxHashMap<TextSize, Arc<InstallerSummary>>,
    /// Installer write LHS ranges to their summary position and represented
    /// flag, so source residual checks find an installer write without
    /// scanning every summary of the file. Left out of the fingerprint.
    pub(super) installer_effects: FxHashMap<TextRange, (TextSize, bool)>,
    /// Call ranges that forward into another installer summary. Their own
    /// call site is represented by the outer wrapper call, not bound standalone.
    forwarding_call_sites: FxHashSet<TextRange>,
}

impl FileFunctionSummaries {
    fn is_empty(&self) -> bool {
        self.field_setter_helpers.is_empty()
            && self.mutated_params.is_empty()
            && self.installer_params.is_empty()
            && self.filled_params.is_empty()
            && self.returns_explicit_self.is_empty()
            && self.source_signatures.is_empty()
            && self.installer_summaries.is_empty()
    }

    /// Whether the whole-file summary has content beyond the per-signature
    /// installer projection. Installer-only files keep an absent whole-file
    /// fingerprint, so adding an unrelated installer closure does not wake
    /// readers of `FunctionSummaries(file)`.
    fn has_whole_file_content(&self) -> bool {
        !(self.field_setter_helpers.is_empty()
            && self.mutated_params.is_empty()
            && self.installer_params.is_empty()
            && self.filled_params.is_empty()
            && self.returns_explicit_self.is_empty()
            && self.source_signatures.is_empty())
    }

    /// The last function statement at or before `position` declaring `path`.
    pub(super) fn source_signature_at(
        &self,
        path: &str,
        position: TextSize,
    ) -> Option<LuaSignatureId> {
        self.source_signatures
            .get(path)?
            .iter()
            .rev()
            .copied()
            .find(|signature_id| signature_id.get_position() <= position)
    }

    pub(crate) fn installer_positions(&self) -> Vec<TextSize> {
        let mut positions = self.installer_summaries.keys().copied().collect::<Vec<_>>();
        positions.sort_unstable();
        positions
    }

    pub(crate) fn installer_digest_at(&self, position: TextSize) -> Option<Fingerprint> {
        self.installer_summaries
            .get(&position)
            .map(|summary| summary.semantic_digest())
    }

    pub(crate) fn installer_effect_signature(&self, lhs: TextRange) -> Option<(TextSize, bool)> {
        self.installer_effects.get(&lhs).copied()
    }

    fn is_forwarding_call_site(&self, range: TextRange) -> bool {
        self.forwarding_call_sites.contains(&range)
    }
}

fn hash_sorted<H: Hasher, V: Hash>(entries: &FxHashMap<TextSize, V>, state: &mut H) {
    let mut entries = entries.iter().collect::<Vec<_>>();
    entries.sort_by_key(|(position, _)| **position);
    entries.len().hash(state);
    for (position, value) in entries {
        hash_local(position, state);
        value.hash(state);
    }
}

impl Hash for FileFunctionSummaries {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_sorted(&self.field_setter_helpers, state);
        hash_sorted(&self.mutated_params, state);
        hash_sorted(&self.installer_params, state);
        hash_sorted(&self.filled_params, state);
        let mut returns_explicit_self = self.returns_explicit_self.iter().collect::<Vec<_>>();
        returns_explicit_self.sort();
        returns_explicit_self.len().hash(state);
        for position in returns_explicit_self {
            hash_local(position, state);
        }
    }
}

impl DerivedFact for FileFunctionSummaries {
    fn fingerprint(&self) -> Fingerprint {
        if self.has_whole_file_content() {
            fingerprint_of(self)
        } else {
            crate::db_index::derivation::ABSENT
        }
    }
}

/// `file_id`'s function summaries and their fingerprint, absent when it has
/// none: part of its source layer, after its references are complete.
pub(super) fn collect_function_summaries(
    db: &DbIndex,
    file_id: FileId,
    root: &LuaChunk,
) -> Option<(Arc<FileFunctionSummaries>, Fingerprint)> {
    let (mutated_params, installer_params, filled_params, returns_explicit_self) =
        call_site_params::collect_param_summaries(db, file_id, root);
    let (installer_summaries, closure_writes) = collect_installer_summaries(db, file_id, root);
    let mut installer_effects = FxHashMap::default();
    let mut forwarding_call_sites = FxHashSet::default();
    for (range, position) in closure_writes {
        installer_effects.insert(range, (position, true));
    }
    for (position, summary) in &installer_summaries {
        for effect in &summary.effects {
            // Parameter and method-self writes keep 04's body field definitions:
            // typed-class shapes are declared from the function body even when
            // no call is visible, and call bindings add the per-actual values.
            let legacy_represented = !matches!(
                effect.receiver,
                InstallerReceiver::Param { .. } | InstallerReceiver::ImplicitSelf
            );
            if legacy_represented && summary.represented {
                installer_effects
                    .entry(effect.lhs.value)
                    .and_modify(|(earliest, represented)| {
                        if *position < *earliest {
                            *earliest = *position;
                        }
                        *represented = true;
                    })
                    .or_insert((*position, true));
            }
            for forwarded in &effect.forwarding {
                if forwarded.file_id == file_id {
                    forwarding_call_sites.insert(forwarded.value);
                }
            }
        }
    }
    let summaries = FileFunctionSummaries {
        field_setter_helpers: dynamic_field::collect_field_setter_helpers(root),
        mutated_params,
        installer_params,
        filled_params,
        returns_explicit_self,
        source_signatures: call_site_params::source_signatures_in_file(file_id, root),
        installer_summaries,
        installer_effects,
        forwarding_call_sites,
    };
    if summaries.is_empty() {
        return None;
    }
    let summaries = Arc::new(summaries);
    let fingerprint = in_file(Some(file_id), || summaries.fingerprint());
    Some((summaries, fingerprint))
}

/// `file_id`'s function summaries, recorded as a read.
pub(super) fn function_summaries(
    db: &DbIndex,
    file_id: FileId,
) -> Option<Arc<FileFunctionSummaries>> {
    db.get_function_summaries(file_id)
}

/// The projected installer summary of `signature_id`, recorded as a read of
/// [`FactKey::InstallerSummary`] alone.
pub(crate) fn installer_summary(
    db: &DbIndex,
    signature_id: LuaSignatureId,
) -> Option<Arc<InstallerSummary>> {
    crate::db_index::derivation::note_read(|| FactKey::InstallerSummary(signature_id));
    db.with_raw_function_summaries::<FileFunctionSummaries, _>(
        signature_id.get_file_id(),
        |summaries| {
            summaries
                .installer_summaries
                .get(&signature_id.get_position())
                .cloned()
        },
    )
    .flatten()
}

/// Whether `lhs` is an installer write target in `file_id` and whether that
/// installer's represented (closed) summary accounts for its key.
pub(crate) fn installer_effect_represented(
    db: &DbIndex,
    file_id: FileId,
    lhs: TextRange,
) -> Option<bool> {
    let found = db
        .with_raw_function_summaries::<FileFunctionSummaries, _>(file_id, |summaries| {
            summaries.installer_effect_signature(lhs)
        })??;
    let (position, represented) = found;
    crate::db_index::derivation::note_read(|| {
        FactKey::InstallerSummary(LuaSignatureId::new(file_id, position))
    });
    Some(represented)
}

/// Whether `range` in `file_id` is a forwarding call site represented by an
/// enclosing wrapper's summary.
pub(crate) fn is_forwarding_call_site(db: &DbIndex, file_id: FileId, range: TextRange) -> bool {
    db.with_raw_function_summaries::<FileFunctionSummaries, _>(file_id, |summaries| {
        summaries.is_forwarding_call_site(range)
    })
    .unwrap_or(false)
}

/// Notifies [`FactKey::InstallerSummary`] readers of signatures whose
/// projected installer summary changed between `old` and `new`.
pub(crate) fn notify_installer_summary_changes(
    file_id: FileId,
    old: Option<&FileFunctionSummaries>,
    new: Option<&FileFunctionSummaries>,
) {
    let mut positions = old
        .map(FileFunctionSummaries::installer_positions)
        .unwrap_or_default();
    positions.extend(
        new.map(FileFunctionSummaries::installer_positions)
            .unwrap_or_default(),
    );
    positions.sort_unstable();
    positions.dedup();
    for position in positions {
        let old_digest = old.and_then(|summaries| summaries.installer_digest_at(position));
        let new_digest = new.and_then(|summaries| summaries.installer_digest_at(position));
        if old_digest != new_digest {
            crate::db_index::derivation::note_write(|| {
                crate::db_index::derivation::FactKey::InstallerSummary(LuaSignatureId::new(
                    file_id, position,
                ))
            });
        }
    }
}

fn collect_installer_summaries<'a>(
    db: &'a DbIndex,
    file_id: FileId,
    root: &'a LuaChunk,
) -> (
    FxHashMap<TextSize, Arc<InstallerSummary>>,
    FxHashMap<TextRange, TextSize>,
) {
    let Some(refs) = db.get_reference_index().get_local_reference(&file_id) else {
        return (FxHashMap::default(), FxHashMap::default());
    };
    let mut works: Vec<ClosureWork<'a>> = Vec::new();
    let mut work_by_pos: FxHashMap<TextSize, usize> = FxHashMap::default();
    for closure in root.descendants::<LuaClosureExpr>() {
        let decl_id = closure_decl_id(db, file_id, &closure);
        let Some(params) = closure_params(file_id, &closure) else {
            continue;
        };
        let signature_id = LuaSignatureId::from_closure(file_id, &closure);
        let Some(block) = closure.get_block() else {
            continue;
        };
        let mut extractor = InstallerExtractor {
            db,
            file_id,
            root,
            refs,
            params,
            signature_id,
            allowed_cells: FxHashMap::default(),
            receiver_decls: FxHashSet::default(),
            written_receivers: Vec::new(),
            parameter_field_writes: Vec::new(),
            effects: Vec::new(),
            slot_writes: FxHashSet::default(),
            param_effect_tables: Vec::new(),
            unaccounted_writes: false,
            ordinal: 0,
        };
        let mut writes = block
            .descendants::<LuaStat>()
            .filter(|stat| matches!(stat, LuaStat::AssignStat(_) | LuaStat::FuncStat(_)))
            .filter(|stat| {
                stat.ancestors::<LuaClosureExpr>()
                    .next()
                    .as_ref()
                    .is_some_and(|owner| owner.get_range() == closure.get_range())
            })
            .collect::<Vec<_>>();
        writes.sort_by_key(|stat| (stat.get_range().start(), stat.get_range().end()));
        for write in writes {
            let conditional = node_is_conditional(write.syntax());
            let (vars, exprs) = match &write {
                LuaStat::AssignStat(assign) => assign.get_var_and_expr_list(),
                LuaStat::FuncStat(func) => (
                    func.get_func_name().into_iter().collect(),
                    func.get_closure()
                        .map(LuaExpr::ClosureExpr)
                        .into_iter()
                        .collect(),
                ),
                _ => continue,
            };
            for (var_idx, var) in vars.iter().enumerate() {
                let LuaVarExpr::IndexExpr(index_expr) = var else {
                    continue;
                };
                let Some(receiver_expr) = index_expr.get_prefix_expr() else {
                    continue;
                };
                extractor.record_parameter_field_write(
                    &receiver_expr,
                    index_expr.get_index_key(),
                    write.get_range().end(),
                );
                let Some(resolved) = extractor.resolve_receiver(&receiver_expr) else {
                    continue;
                };
                let on_param = matches!(resolved.receiver, InstallerReceiver::Param { .. });
                if matches!(write, LuaStat::FuncStat(_)) && !on_param {
                    continue;
                }
                extractor.account_receiver_use(&resolved);
                let key = match index_expr.get_index_key() {
                    Some(LuaIndexKey::Expr(expr)) => extractor.extract_key(&expr),
                    Some(LuaIndexKey::Name(token)) => Some(InstallerKeySource::Literal(
                        SmolStr::new(token.get_name_text()),
                    )),
                    Some(LuaIndexKey::String(token)) => {
                        Some(InstallerKeySource::Literal(SmolStr::new(token.get_value())))
                    }
                    Some(LuaIndexKey::Integer(token)) => match token.get_number_value() {
                        glua_parser::NumberResult::Int(value) => {
                            Some(InstallerKeySource::Integer(value))
                        }
                        glua_parser::NumberResult::Uint(value) => {
                            i64::try_from(value).ok().map(InstallerKeySource::Integer)
                        }
                        glua_parser::NumberResult::Float(_) => None,
                    },
                    _ => None,
                };
                extractor.slot_writes.insert(SlotWrite {
                    receiver: resolved.receiver.clone(),
                    key: key.clone(),
                    value: exprs
                        .get(var_idx)
                        .map_or(SlotValue::Unknown, |value| extractor.slot_value(value)),
                    conditional,
                    range: write.get_range(),
                });
                let fixed_key = key.as_ref().is_some_and(InstallerKeySource::is_fixed);
                let named = matches!(key, Some(InstallerKeySource::Literal(_)));
                if fixed_key
                    && (resolved.receiver == InstallerReceiver::ImplicitSelf || on_param && !named)
                {
                    continue;
                }
                let Some(key) = key else {
                    extractor.written_receivers.push(resolved.receiver.clone());
                    extractor.unaccounted_writes = true;
                    continue;
                };
                let Some(rhs_expr) = exprs.get(var_idx) else {
                    extractor.written_receivers.push(resolved.receiver.clone());
                    extractor.unaccounted_writes = true;
                    continue;
                };
                let Some(rhs) = extractor.extract_rhs(rhs_expr) else {
                    extractor.written_receivers.push(resolved.receiver.clone());
                    extractor.unaccounted_writes = true;
                    continue;
                };
                if fixed_key
                    && matches!(
                        resolved.receiver,
                        InstallerReceiver::Captured { .. } | InstallerReceiver::Path { .. }
                    )
                    && matches!(rhs, InstallerRhsSource::Definition { .. })
                    && !extractor.rhs_depends_on_actuals(rhs_expr)
                {
                    continue;
                }
                extractor.written_receivers.push(resolved.receiver.clone());
                if on_param && matches!(owned_unparen(&receiver_expr), LuaExpr::IndexExpr(_)) {
                    extractor
                        .param_effect_tables
                        .push((extractor.ordinal, receiver_expr));
                }
                extractor.push_effect(&resolved.receiver, index_expr, key, rhs, conditional);
            }
        }
        let pos = signature_id.get_position();
        work_by_pos.insert(pos, works.len());
        works.push(ClosureWork {
            closure,
            signature_id,
            decl_id,
            direct: extractor,
        });
    }

    let mut summaries: FxHashMap<TextSize, Arc<InstallerSummary>> = FxHashMap::default();
    for work in &works {
        if let Some(summary) =
            build_summary_from_extractor(db, file_id, root, refs, work.decl_id, &work.direct)
        {
            summaries.insert(work.signature_id.get_position(), Arc::new(summary));
        }
    }
    propagate_forwarded_installers(
        db,
        file_id,
        root,
        refs,
        &works,
        &work_by_pos,
        &mut summaries,
    );
    let closure_by_range = works
        .iter()
        .enumerate()
        .map(|(index, work)| (work.closure.get_range(), index))
        .collect::<FxHashMap<_, _>>();
    let mut closure_writes = FxHashMap::default();
    let mut nested_by_closure: FxHashMap<TextRange, Vec<NestedInstallerEffect>> =
        FxHashMap::default();
    for (position, summary) in &summaries {
        if !summary.represented {
            continue;
        }
        let Some(&outer_idx) = work_by_pos.get(position) else {
            continue;
        };
        let outer_extractor = &works[outer_idx].direct;
        for effect in &summary.effects {
            let InstallerRhsSource::Definition { range, .. } = &effect.rhs else {
                continue;
            };
            let Some(&closure_idx) = closure_by_range.get(range) else {
                continue;
            };
            let work = &works[closure_idx];
            let Some(block) = work.closure.get_block() else {
                continue;
            };
            let mut assigns = block
                .descendants::<LuaAssignStat>()
                .filter(|assign| {
                    assign
                        .ancestors::<LuaClosureExpr>()
                        .next()
                        .as_ref()
                        .is_some_and(|owner| owner.get_range() == work.closure.get_range())
                })
                .collect::<Vec<_>>();
            assigns.sort_by_key(|assign| (assign.get_range().start(), assign.get_range().end()));
            let mut nested_effects = Vec::new();
            for assign in assigns {
                let (vars, _) = assign.get_var_and_expr_list();
                for var in vars.iter() {
                    let LuaVarExpr::IndexExpr(index_expr) = var else {
                        continue;
                    };
                    let Some(receiver_expr) = index_expr.get_prefix_expr() else {
                        continue;
                    };
                    let Some(resolved) = outer_extractor.resolve_receiver(&receiver_expr) else {
                        continue;
                    };
                    if resolved.receiver != effect.receiver {
                        continue;
                    }
                    let key = match index_expr.get_index_key() {
                        Some(LuaIndexKey::Expr(expr)) => outer_extractor.extract_key(&expr),
                        Some(LuaIndexKey::Name(token)) => Some(InstallerKeySource::Literal(
                            SmolStr::new(token.get_name_text()),
                        )),
                        Some(LuaIndexKey::String(token)) => {
                            Some(InstallerKeySource::Literal(SmolStr::new(token.get_value())))
                        }
                        Some(LuaIndexKey::Integer(token)) => match token.get_number_value() {
                            glua_parser::NumberResult::Int(value) => {
                                Some(InstallerKeySource::Integer(value))
                            }
                            glua_parser::NumberResult::Uint(value) => {
                                i64::try_from(value).ok().map(InstallerKeySource::Integer)
                            }
                            glua_parser::NumberResult::Float(_) => None,
                        },
                        _ => None,
                    };
                    let Some(key) = key else {
                        continue;
                    };
                    closure_writes
                        .entry(index_expr.get_range())
                        .or_insert(*position);
                    nested_effects.push(NestedInstallerEffect {
                        receiver: resolved.receiver,
                        key,
                        lhs: crate::InFiled::new(file_id, index_expr.get_range()),
                    });
                }
            }
            nested_effects.sort_by_key(|entry| (entry.lhs.value.start(), entry.lhs.value.end()));
            nested_effects.dedup();
            if !nested_effects.is_empty() {
                nested_by_closure.entry(*range).or_insert(nested_effects);
            }
        }
    }
    if !nested_by_closure.is_empty() {
        for summary in summaries.values_mut() {
            let needs_attachment = summary.effects.iter().any(|effect| {
                matches!(
                    &effect.rhs,
                    InstallerRhsSource::Definition { range, .. }
                        if nested_by_closure.contains_key(range)
                )
            });
            if !needs_attachment {
                continue;
            }
            let summary = Arc::make_mut(summary);
            for effect in &mut summary.effects {
                if let InstallerRhsSource::Definition { range, .. } = &effect.rhs
                    && let Some(nested) = nested_by_closure.get(range)
                {
                    effect.nested = nested.clone();
                }
            }
        }
    }
    (summaries, closure_writes)
}

struct ClosureWork<'a> {
    closure: LuaClosureExpr,
    signature_id: LuaSignatureId,
    decl_id: Option<LuaDeclId>,
    direct: InstallerExtractor<'a>,
}

#[derive(Clone)]
struct ForwardLink {
    callee_pos: TextSize,
    call_range: TextRange,
}

fn propagate_forwarded_installers<'a>(
    db: &'a DbIndex,
    file_id: FileId,
    root: &'a LuaChunk,
    refs: &'a crate::FileReference,
    works: &[ClosureWork<'a>],
    work_by_pos: &FxHashMap<TextSize, usize>,
    summaries: &mut FxHashMap<TextSize, Arc<InstallerSummary>>,
) {
    let mut links: FxHashMap<TextSize, Vec<ForwardLink>> = FxHashMap::default();
    let mut active_scanned: FxHashSet<TextSize> = FxHashSet::default();
    let mut processed_scans: FxHashSet<(LuaDeclId, TextSize)> = FxHashSet::default();
    // Kept from round to round: a replaced table stays replaced, so rounds end.
    let mut slot_writes: FxHashMap<TextSize, FxHashSet<SlotWrite>> = FxHashMap::default();
    loop {
        let mut new_link = false;
        let mut active_positions = summaries
            .iter()
            .filter(|(_, summary)| !summary.effects.is_empty())
            .map(|(position, _)| *position)
            .collect::<Vec<_>>();
        active_positions.sort_unstable();
        for callee_pos in active_positions {
            if !active_scanned.insert(callee_pos) {
                continue;
            }
            let Some(&callee_idx) = work_by_pos.get(&callee_pos) else {
                continue;
            };
            let Some(callee_decl) = works[callee_idx].decl_id else {
                continue;
            };
            // The reference index identifies the lexical slot, not the
            // function that reaches a call through a captured mutable slot.
            if refs
                .get_decl_references(&callee_decl)
                .is_some_and(|references| {
                    references.is_written_after_declaration(callee_decl.position)
                })
            {
                continue;
            }
            let mut ref_queue = vec![callee_decl];
            let mut visited_decls: FxHashSet<LuaDeclId> = FxHashSet::default();
            while let Some(ref_decl) = ref_queue.pop() {
                if !visited_decls.insert(ref_decl) {
                    continue;
                }
                if !processed_scans.insert((ref_decl, callee_pos)) {
                    continue;
                }
                let Some(decl_refs) = refs.get_decl_references(&ref_decl) else {
                    continue;
                };
                let decl_range = db
                    .get_decl_index()
                    .get_decl(&ref_decl)
                    .map(|decl| decl.get_range());
                for cell in decl_refs.cells.iter() {
                    if Some(cell.range) == decl_range {
                        continue;
                    }
                    if let Some(call_expr) = direct_call_for_name_cell(root, cell.range) {
                        let Some(caller_closure) = call_expr.ancestors::<LuaClosureExpr>().next()
                        else {
                            continue;
                        };
                        let caller_pos =
                            LuaSignatureId::from_closure(file_id, &caller_closure).get_position();
                        if caller_pos == callee_pos || !work_by_pos.contains_key(&caller_pos) {
                            continue;
                        }
                        let call_range = call_expr.get_range();
                        let entry = links.entry(caller_pos).or_default();
                        if !entry.iter().any(|link| {
                            link.callee_pos == callee_pos && link.call_range == call_range
                        }) {
                            entry.push(ForwardLink {
                                callee_pos,
                                call_range,
                            });
                            new_link = true;
                        }
                    } else if let Some(name_expr) = name_expr_at_range(root, cell.range) {
                        if let Some(alias_decl) = local_alias_decl_for_value(file_id, &name_expr) {
                            let dec = db.get_decl_index().get_decl(&alias_decl);
                            let alias_ok = dec.is_some_and(|decl| {
                                matches!(decl.extra, LuaDeclExtra::Local { .. })
                                    && refs.get_decl_references(&alias_decl).is_none_or(
                                        |references| {
                                            !references
                                                .is_written_after_declaration(decl.get_position())
                                        },
                                    )
                            });
                            if alias_ok && !visited_decls.contains(&alias_decl) {
                                ref_queue.push(alias_decl);
                            }
                        }
                    }
                }
            }
        }

        let mut changed = false;
        let mut caller_positions = links.keys().copied().collect::<Vec<_>>();
        caller_positions.sort_unstable();
        for caller_pos in caller_positions {
            let Some(&caller_idx) = work_by_pos.get(&caller_pos) else {
                continue;
            };
            let caller_work = &works[caller_idx];
            let mut extractor = caller_work.direct.clone();
            let slot_writes = slot_writes
                .entry(caller_pos)
                .or_insert_with(|| extractor.slot_writes.clone());
            extractor.slot_writes.clone_from(slot_writes);
            let mut caller_links = links[&caller_pos].clone();
            caller_links.sort_by_key(|link| {
                (
                    link.call_range.start(),
                    link.call_range.end(),
                    link.callee_pos,
                )
            });
            for link in caller_links {
                let Some(&callee_idx) = work_by_pos.get(&link.callee_pos) else {
                    continue;
                };
                let callee_signature_id = works[callee_idx].signature_id;
                let Some(callee_summary) = summaries.get(&link.callee_pos).cloned() else {
                    continue;
                };
                let Some(call_expr) = call_expr_at_range(&caller_work.closure, link.call_range)
                else {
                    continue;
                };
                compose_forwarded_summary(
                    db,
                    file_id,
                    caller_work.signature_id,
                    &mut extractor,
                    callee_signature_id,
                    &callee_summary,
                    &call_expr,
                );
            }
            extractor.drop_effects_on_replaced_tables();
            if extractor.slot_writes.len() > slot_writes.len() {
                changed = true;
                slot_writes.clone_from(&extractor.slot_writes);
            }
            let new_summary = build_summary_from_extractor(
                db,
                file_id,
                root,
                refs,
                caller_work.decl_id,
                &extractor,
            );
            let old = summaries.get(&caller_pos);
            let differs = match (&new_summary, old) {
                (Some(new), Some(old)) => **old != *new,
                (Some(_), None) => true,
                (None, Some(_)) => true,
                (None, None) => false,
            };
            if differs {
                changed = true;
                if let Some(new_summary) = new_summary {
                    summaries.insert(caller_pos, Arc::new(new_summary));
                } else {
                    summaries.remove(&caller_pos);
                }
            }
        }
        if !changed && !new_link {
            break;
        }
    }
}

fn expr_at_range(root: &LuaChunk, range: TextRange) -> Option<LuaExpr> {
    root.syntax()
        .covering_element(range)
        .ancestors()
        .find_map(LuaExpr::cast)
        .filter(|expr| expr.get_range() == range)
}

fn name_expr_at_range(root: &LuaChunk, range: TextRange) -> Option<LuaNameExpr> {
    match expr_at_range(root, range)? {
        LuaExpr::NameExpr(name) => Some(name),
        _ => None,
    }
}

fn direct_call_for_name_cell(
    root: &LuaChunk,
    range: TextRange,
) -> Option<glua_parser::LuaCallExpr> {
    let name_expr = name_expr_at_range(root, range)?;
    let mut node = name_expr.syntax().clone();
    loop {
        let parent = node.parent()?;
        if let Some(paren) = glua_parser::LuaParenExpr::cast(parent.clone())
            && paren
                .get_expr()
                .is_some_and(|inner| inner.syntax() == &node)
        {
            node = parent;
            continue;
        }
        if let Some(call) = glua_parser::LuaCallExpr::cast(parent)
            && call
                .get_prefix_expr()
                .is_some_and(|prefix| prefix.syntax() == &node)
        {
            return Some(call);
        }
        return None;
    }
}

fn call_expr_at_range(
    closure: &LuaClosureExpr,
    range: TextRange,
) -> Option<glua_parser::LuaCallExpr> {
    closure
        .descendants::<glua_parser::LuaCallExpr>()
        .find(|call| call.get_range() == range)
}

fn compose_forwarded_summary(
    db: &DbIndex,
    file_id: FileId,
    caller_signature_id: LuaSignatureId,
    extractor: &mut InstallerExtractor,
    callee_signature_id: LuaSignatureId,
    callee_summary: &InstallerSummary,
    call_expr: &glua_parser::LuaCallExpr,
) {
    let Some(callee_signature) = db.get_signature_index().get_declared(&callee_signature_id) else {
        return;
    };
    let Some(args_list) = call_expr.get_args_list() else {
        return;
    };
    let call_args = args_list.get_args().collect::<Vec<_>>();
    let call_conditional = node_is_conditional(call_expr.syntax());
    for effect in &callee_summary.effects {
        if effect.chain.contains(&caller_signature_id) {
            continue;
        }
        let Some(receiver) = map_forward_receiver(
            extractor,
            &effect.receiver,
            &callee_signature,
            call_expr,
            &call_args,
        ) else {
            continue;
        };
        let Some(key) = map_forward_key(
            extractor,
            &effect.key,
            &callee_signature,
            call_expr,
            &call_args,
        ) else {
            extractor.unaccounted_writes = true;
            extractor.slot_writes.insert(SlotWrite {
                receiver: receiver.clone(),
                key: None,
                value: SlotValue::Unknown,
                conditional: true,
                range: call_expr.get_range(),
            });
            extractor.written_receivers.push(receiver);
            continue;
        };
        let rhs = map_forward_rhs(
            extractor,
            effect.rhs.clone(),
            &callee_signature,
            call_expr,
            &call_args,
        );
        let conditional = effect.conditional || call_conditional;
        extractor.slot_writes.insert(SlotWrite {
            receiver: receiver.clone(),
            key: Some(key.clone()),
            value: match &rhs {
                Some(InstallerRhsSource::Param { param_idx }) => SlotValue::Param(*param_idx),
                Some(InstallerRhsSource::Nil) => SlotValue::Scalar,
                Some(InstallerRhsSource::Definition { range, .. }) => {
                    expr_at_range(extractor.root, *range)
                        .map_or(SlotValue::Unknown, |value| extractor.slot_value(&value))
                }
                _ => SlotValue::Unknown,
            },
            conditional,
            range: call_expr.get_range(),
        });
        let Some(rhs) = rhs else {
            continue;
        };
        let mut forwarding = Vec::with_capacity(effect.forwarding.len() + 1);
        forwarding.push(crate::InFiled::new(file_id, call_expr.get_range()));
        forwarding.extend(effect.forwarding.iter().cloned());
        let mut chain = Vec::with_capacity(effect.chain.len() + 1);
        chain.push(caller_signature_id);
        chain.extend(effect.chain.iter().copied());
        let composed = InstallerEffect {
            ordinal: extractor.ordinal,
            receiver,
            lhs: effect.lhs.clone(),
            key,
            rhs,
            conditional,
            on_passed_table: effect.on_passed_table,
            forwarding,
            chain,
            nested: Vec::new(),
        };
        extractor.ordinal += 1;
        extractor.effects.push(composed);
    }
    if !callee_summary.represented {
        extractor.unaccounted_writes = true;
        for receiver in callee_summary
            .open_receivers
            .iter()
            .map(|open| open.receiver.clone())
            .collect::<Vec<_>>()
        {
            if let Some(mapped) = map_forward_receiver(
                extractor,
                &receiver,
                &callee_signature,
                call_expr,
                &call_args,
            ) {
                extractor.written_receivers.push(mapped);
            }
        }
    }
}

fn colon_receiver_expr_syntax(call_expr: &glua_parser::LuaCallExpr) -> Option<LuaExpr> {
    if !call_expr.is_colon_call() {
        return None;
    }
    let LuaExpr::IndexExpr(index_expr) = call_expr.get_prefix_expr()? else {
        return None;
    };
    index_expr.get_prefix_expr()
}

fn formal_actual_expr_syntax(
    call_expr: &glua_parser::LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
    param_idx: u16,
) -> Option<LuaExpr> {
    let idx = usize::from(param_idx);
    if signature.is_colon_define {
        if call_expr.is_colon_call() {
            call_args.get(idx).cloned()
        } else {
            call_args.get(idx + 1).cloned()
        }
    } else if call_expr.is_colon_call() {
        if idx == 0 {
            colon_receiver_expr_syntax(call_expr)
        } else {
            call_args.get(idx - 1).cloned()
        }
    } else {
        call_args.get(idx).cloned()
    }
}

fn implicit_self_actual_expr_syntax(
    call_expr: &glua_parser::LuaCallExpr,
    call_args: &[LuaExpr],
    signature: &crate::LuaSignature,
) -> Option<LuaExpr> {
    if call_expr.is_colon_call() {
        colon_receiver_expr_syntax(call_expr)
    } else if signature.is_colon_define {
        call_args.first().cloned()
    } else {
        None
    }
}

fn map_forward_receiver(
    extractor: &mut InstallerExtractor,
    receiver: &InstallerReceiver,
    callee_signature: &crate::LuaSignature,
    call_expr: &glua_parser::LuaCallExpr,
    call_args: &[LuaExpr],
) -> Option<InstallerReceiver> {
    let actual = match receiver {
        InstallerReceiver::Param { param_idx } => {
            formal_actual_expr_syntax(call_expr, call_args, callee_signature, *param_idx)?
        }
        InstallerReceiver::ImplicitSelf => {
            implicit_self_actual_expr_syntax(call_expr, call_args, callee_signature)?
        }
        InstallerReceiver::Captured { .. } | InstallerReceiver::Path { .. } => {
            return Some(receiver.clone());
        }
    };
    let resolved = extractor.resolve_receiver(&actual)?;
    extractor.account_receiver_use(&resolved);
    Some(resolved.receiver)
}

fn forward_key_from_expr(
    extractor: &InstallerExtractor,
    expr: &LuaExpr,
) -> Option<InstallerKeySource> {
    extractor.extract_key(expr)
}

fn map_forward_key(
    extractor: &InstallerExtractor,
    source: &InstallerKeySource,
    callee_signature: &crate::LuaSignature,
    call_expr: &glua_parser::LuaCallExpr,
    call_args: &[LuaExpr],
) -> Option<InstallerKeySource> {
    match source {
        InstallerKeySource::Literal(_)
        | InstallerKeySource::Integer(_)
        | InstallerKeySource::Boolean(_)
        | InstallerKeySource::Nil => Some(source.clone()),
        InstallerKeySource::Param { param_idx } => {
            let Some(actual) =
                formal_actual_expr_syntax(call_expr, call_args, callee_signature, *param_idx)
            else {
                return Some(InstallerKeySource::Nil);
            };
            forward_key_from_expr(extractor, &actual)
        }
        InstallerKeySource::ParamField { param_idx, field } => {
            let Some(actual) =
                formal_actual_expr_syntax(call_expr, call_args, callee_signature, *param_idx)
            else {
                return Some(InstallerKeySource::Nil);
            };
            let actual = unparenthesized_expr_owned(actual);
            match &actual {
                LuaExpr::NameExpr(_) => {
                    let param_idx = extractor.resolve_param_index(&actual)?;
                    if extractor.parameter_field_written_before(
                        param_idx,
                        field,
                        call_expr.get_range().start(),
                    ) {
                        return None;
                    }
                    Some(InstallerKeySource::ParamField {
                        param_idx,
                        field: field.clone(),
                    })
                }
                LuaExpr::TableExpr(table_expr) => {
                    forward_key_from_table_literal_field(extractor, table_expr, field)
                }
                _ => None,
            }
        }
        InstallerKeySource::Concat { parts } => {
            let mut mapped_parts = Vec::new();
            for part in parts {
                let mapped =
                    map_forward_key(extractor, part, callee_signature, call_expr, call_args)?;
                match mapped {
                    InstallerKeySource::Concat { parts } => mapped_parts.extend(parts),
                    other => mapped_parts.push(other),
                }
            }
            if mapped_parts.len() < 2 {
                return None;
            }
            Some(InstallerKeySource::Concat {
                parts: mapped_parts,
            })
        }
        InstallerKeySource::Default { left, right } => Some(InstallerKeySource::Default {
            left: Box::new(map_forward_key(
                extractor,
                left,
                callee_signature,
                call_expr,
                call_args,
            )?),
            right: Box::new(map_forward_key(
                extractor,
                right,
                callee_signature,
                call_expr,
                call_args,
            )?),
        }),
        InstallerKeySource::ToString { inner } => Some(InstallerKeySource::ToString {
            inner: Box::new(map_forward_key(
                extractor,
                inner,
                callee_signature,
                call_expr,
                call_args,
            )?),
        }),
    }
}

fn forward_key_from_table_literal_field(
    extractor: &InstallerExtractor,
    table_expr: &glua_parser::LuaTableExpr,
    field: &str,
) -> Option<InstallerKeySource> {
    let mut last_value = None;
    for member in table_expr.get_fields() {
        let key_matches = match member.get_field_key()? {
            LuaIndexKey::Name(name) => name.get_name_text() == field,
            LuaIndexKey::String(value) => value.get_value() == field,
            LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_) => false,
            LuaIndexKey::Expr(_) => return None,
        };
        if key_matches {
            last_value = member.get_value_expr();
        }
    }
    let value = last_value?;
    extractor.extract_key(&value)
}

fn forward_rhs_from_table_literal_field(
    table_expr: &glua_parser::LuaTableExpr,
    field: &str,
) -> Option<LuaExpr> {
    let mut last_value = None;
    for member in table_expr.get_fields() {
        let key_matches = match member.get_field_key()? {
            LuaIndexKey::Name(name) => name.get_name_text() == field,
            LuaIndexKey::String(value) => value.get_value() == field,
            LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_) => false,
            LuaIndexKey::Expr(_) => return None,
        };
        if key_matches {
            last_value = member.get_value_expr();
        }
    }
    last_value
}

fn unparenthesized_expr_owned(expr: LuaExpr) -> LuaExpr {
    let mut current = expr;
    while let LuaExpr::ParenExpr(paren) = &current {
        let Some(inner) = paren.get_expr() else {
            break;
        };
        current = inner;
    }
    current
}

fn map_forward_rhs(
    extractor: &InstallerExtractor,
    source: InstallerRhsSource,
    callee_signature: &crate::LuaSignature,
    call_expr: &glua_parser::LuaCallExpr,
    call_args: &[LuaExpr],
) -> Option<InstallerRhsSource> {
    let actual =
        |param_idx| formal_actual_status(call_expr, call_args, callee_signature, param_idx);
    match source {
        InstallerRhsSource::Param { param_idx } => match actual(param_idx) {
            FormalActual::Present(actual) => extractor.extract_rhs(&actual),
            FormalActual::DefinitelyNil => Some(InstallerRhsSource::Nil),
            FormalActual::PossiblyExpanded => Some(InstallerRhsSource::Unknown),
        },
        InstallerRhsSource::ParamField { param_idx, field } => {
            let actual = match actual(param_idx) {
                FormalActual::Present(actual) => unparenthesized_expr_owned(actual),
                FormalActual::DefinitelyNil => return Some(InstallerRhsSource::Nil),
                FormalActual::PossiblyExpanded => return Some(InstallerRhsSource::Unknown),
            };
            match &actual {
                LuaExpr::NameExpr(_) => {
                    let param_idx = extractor.resolve_param_index(&actual)?;
                    if extractor.parameter_field_written_before(
                        param_idx,
                        &field,
                        call_expr.get_range().start(),
                    ) {
                        return Some(InstallerRhsSource::Unknown);
                    }
                    Some(InstallerRhsSource::ParamField { param_idx, field })
                }
                LuaExpr::TableExpr(table_expr) => {
                    let value = forward_rhs_from_table_literal_field(table_expr, field.as_str())?;
                    extractor.extract_rhs(&value)
                }
                _ => None,
            }
        }
        InstallerRhsSource::Nil
        | InstallerRhsSource::Unknown
        | InstallerRhsSource::Definition { .. } => Some(source),
    }
}

fn build_summary_from_extractor(
    db: &DbIndex,
    file_id: FileId,
    root: &LuaChunk,
    refs: &crate::FileReference,
    decl_id: Option<LuaDeclId>,
    extractor: &InstallerExtractor,
) -> Option<InstallerSummary> {
    if extractor.effects.is_empty() {
        return None;
    }
    let mut receiver_accounted = true;
    for receiver_id in &extractor.receiver_decls {
        let Some(decl_refs) = refs.get_decl_references(receiver_id) else {
            continue;
        };
        let decl_range = db
            .get_decl_index()
            .get_decl(receiver_id)
            .map(|decl| decl.get_range());
        if db
            .get_decl_index()
            .get_decl(receiver_id)
            .is_some_and(|decl| decl_refs.is_written_after_declaration(decl.get_position()))
        {
            receiver_accounted = false;
        }
        for cell in decl_refs.cells.iter() {
            if Some(cell.range) == decl_range
                || extractor
                    .allowed_cells
                    .get(receiver_id)
                    .is_some_and(|allowed| allowed.contains(&cell.range))
            {
                continue;
            }
            if !captured_receiver_read_is_closed(root, refs, *receiver_id, cell.range) {
                receiver_accounted = false;
            }
        }
    }
    let uses_accounted = decl_id.is_some_and(|decl_id| {
        closure_uses_accounted(db, file_id, root, refs, decl_id, &mut FxHashSet::default())
    });
    let represented = uses_accounted && receiver_accounted && !extractor.unaccounted_writes;
    let mut open_receivers = Vec::new();
    if !represented {
        open_receivers.extend(extractor.effects.iter().map(|effect| OpenReceiver {
            receiver: effect.receiver.clone(),
        }));
        open_receivers.extend(
            extractor
                .written_receivers
                .iter()
                .map(|receiver| OpenReceiver {
                    receiver: receiver.clone(),
                }),
        );
        open_receivers
            .sort_by(|left, right| left.receiver.sort_key().cmp(&right.receiver.sort_key()));
        open_receivers.dedup();
    }
    Some(InstallerSummary {
        represented,
        effects: extractor.effects.clone(),
        open_receivers,
    })
}

/// Whether a call expression only executes conditionally within its enclosing
/// function or chunk.
pub(crate) fn call_is_conditional(call_expr: &glua_parser::LuaCallExpr) -> bool {
    node_is_conditional(call_expr.syntax())
}

fn node_is_conditional(node: &glua_parser::LuaSyntaxNode) -> bool {
    let closure = node.ancestors().find_map(LuaClosureExpr::cast);
    let mut current = node.clone();
    while let Some(parent) = current.parent() {
        if matches!(
            parent.kind().into(),
            glua_parser::LuaSyntaxKind::Chunk | glua_parser::LuaSyntaxKind::ClosureExpr
        ) {
            break;
        }
        if matches!(
            LuaStat::cast(parent.clone()),
            Some(
                LuaStat::IfStat(_)
                    | LuaStat::ForStat(_)
                    | LuaStat::ForRangeStat(_)
                    | LuaStat::WhileStat(_)
                    | LuaStat::RepeatStat(_)
            )
        ) {
            return true;
        }
        if let Some(binary) = glua_parser::LuaBinaryExpr::cast(parent.clone())
            && binary.get_op_token().is_some_and(|op| {
                matches!(
                    op.get_op(),
                    glua_parser::BinaryOperator::OpAnd | glua_parser::BinaryOperator::OpOr
                )
            })
            && binary
                .get_exprs()
                .is_some_and(|(_, rhs)| rhs.get_range().contains_range(current.text_range()))
        {
            return true;
        }
        if let Some(block) = LuaBlock::cast(parent.clone())
            && block
                .get_stats()
                .take_while(|stat| stat.get_range().end() <= current.text_range().start())
                .any(|stat| {
                    stat.descendants::<LuaReturnStat>().any(|ret| {
                        let owner = ret.ancestors::<LuaClosureExpr>().next();
                        owner.as_ref().map(LuaClosureExpr::get_range)
                            == closure.as_ref().map(LuaClosureExpr::get_range)
                    })
                })
        {
            return true;
        }
        current = parent;
    }
    false
}

struct ReceiverResolution {
    receiver: InstallerReceiver,
    decls: Vec<LuaDeclId>,
    allowed_cells: Vec<(LuaDeclId, TextRange)>,
}

#[derive(Clone)]
struct InstallerExtractor<'a> {
    db: &'a DbIndex,
    file_id: FileId,
    root: &'a LuaChunk,
    refs: &'a crate::FileReference,
    params: FxHashMap<LuaDeclId, usize>,
    signature_id: LuaSignatureId,
    allowed_cells: FxHashMap<LuaDeclId, FxHashSet<TextRange>>,
    receiver_decls: FxHashSet<LuaDeclId>,
    written_receivers: Vec<InstallerReceiver>,
    parameter_field_writes: Vec<(u16, Option<SmolStr>, TextSize)>,
    effects: Vec<InstallerEffect>,
    slot_writes: FxHashSet<SlotWrite>,
    /// The slots effects on a parameter reach it through, by effect ordinal.
    param_effect_tables: Vec<(u32, LuaExpr)>,
    unaccounted_writes: bool,
    ordinal: u32,
}

/// A write the function makes to a slot of a table, itself or by a call.
#[derive(Clone, PartialEq, Eq, Hash)]
struct SlotWrite {
    receiver: InstallerReceiver,
    /// `None` when it cannot be told.
    key: Option<InstallerKeySource>,
    value: SlotValue,
    conditional: bool,
    range: TextRange,
}

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum SlotValue {
    /// A value no field can be written on.
    Scalar,
    Unknown,
    Param(u16),
}

impl SlotWrite {
    /// Whether the slot `key` of the same table, which holds the table passed
    /// as `param_idx`, may hold another table after this write. Storing the key
    /// itself does not count: it would then be a table and its own key.
    fn may_replace(&self, key: &InstallerKeySource, param_idx: u16) -> bool {
        let other_slot = self
            .key
            .as_ref()
            .is_some_and(|own| own != key && own.is_fixed() && key.is_fixed());
        let keeps_table = match &self.value {
            SlotValue::Param(value) => {
                *value == param_idx || *key == InstallerKeySource::Param { param_idx: *value }
            }
            SlotValue::Scalar => true,
            SlotValue::Unknown => false,
        };
        !other_slot && !keeps_table
    }
}

impl<'a> InstallerExtractor<'a> {
    fn parameter_is_unrebound(&self, decl_id: LuaDeclId) -> bool {
        self.refs
            .get_decl_references(&decl_id)
            .is_none_or(|references| !references.is_written_after_declaration(decl_id.position))
    }

    fn record_parameter_field_write(
        &mut self,
        receiver: &LuaExpr,
        key: Option<LuaIndexKey>,
        end: TextSize,
    ) {
        if self.params.is_empty() {
            return;
        }
        let Some(param_idx) = self.resolve_param_index(receiver) else {
            return;
        };
        let field = match key {
            Some(LuaIndexKey::Name(token)) => Some(SmolStr::new(token.get_name_text())),
            Some(LuaIndexKey::String(token)) => Some(SmolStr::new(token.get_value())),
            Some(LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_)) => return,
            // A dynamic index may name any projected field.
            _ => None,
        };
        self.parameter_field_writes.push((param_idx, field, end));
    }

    fn parameter_field_written_before(
        &self,
        param_idx: u16,
        field: &str,
        read_start: TextSize,
    ) -> bool {
        self.parameter_field_writes.iter().any(|(idx, key, end)| {
            *idx == param_idx && *end <= read_start && key.as_deref().is_none_or(|key| key == field)
        })
    }

    fn account_receiver_use(&mut self, resolved: &ReceiverResolution) {
        for decl in &resolved.decls {
            self.receiver_decls.insert(*decl);
        }
        for (decl, range) in &resolved.allowed_cells {
            self.allowed_cells.entry(*decl).or_default().insert(*range);
        }
    }

    fn push_effect(
        &mut self,
        receiver: &InstallerReceiver,
        index_expr: &LuaIndexExpr,
        key: InstallerKeySource,
        rhs: InstallerRhsSource,
        conditional: bool,
    ) {
        let effect = InstallerEffect {
            ordinal: self.ordinal,
            receiver: receiver.clone(),
            lhs: crate::InFiled::new(self.file_id, index_expr.get_range()),
            on_passed_table: key.is_fixed() && matches!(receiver, InstallerReceiver::Param { .. }),
            key,
            rhs,
            conditional,
            forwarding: Vec::new(),
            chain: vec![self.signature_id],
            nested: Vec::new(),
        };
        self.ordinal += 1;
        self.effects.push(effect);
    }

    /// Leaves out the effects on a passed table that a call replaced in the
    /// slot they reach it through.
    fn drop_effects_on_replaced_tables(&mut self) {
        let replaced = self
            .param_effect_tables
            .iter()
            .filter(|(_, table)| self.resolve_receiver(table).is_none())
            .map(|(ordinal, _)| *ordinal)
            .collect::<Vec<_>>();
        self.effects
            .retain(|effect| !replaced.contains(&effect.ordinal));
    }

    fn slot_value(&self, value: &LuaExpr) -> SlotValue {
        let value = owned_unparen(value);
        if let Some(param_idx) = self.resolve_param_index(&value) {
            return SlotValue::Param(param_idx);
        }
        let is_literal = |expr: &LuaExpr| matches!(expr, LuaExpr::LiteralExpr(_));
        let is_scalar = match &value {
            LuaExpr::LiteralExpr(_) | LuaExpr::ClosureExpr(_) => true,
            LuaExpr::BinaryExpr(binary) => {
                binary.get_op_token().is_some_and(|op| match op.get_op() {
                    BinaryOperator::OpAdd | BinaryOperator::OpSub => binary
                        .get_exprs()
                        .is_some_and(|(left, right)| is_literal(&left) || is_literal(&right)),
                    BinaryOperator::OpConcat => true,
                    _ => false,
                })
            }
            _ => false,
        };
        if is_scalar {
            SlotValue::Scalar
        } else {
            SlotValue::Unknown
        }
    }

    fn resolve_receiver(&self, expr: &LuaExpr) -> Option<ReceiverResolution> {
        let mut visiting = FxHashSet::default();
        self.resolve_receiver_expr(expr, &mut visiting)
    }

    fn resolve_receiver_expr(
        &self,
        expr: &LuaExpr,
        visiting: &mut FxHashSet<LuaDeclId>,
    ) -> Option<ReceiverResolution> {
        let expr = owned_unparen(expr);
        match &expr {
            LuaExpr::NameExpr(name_expr) => self.resolve_receiver_name(name_expr, visiting),
            LuaExpr::IndexExpr(index_expr) => {
                // A path rooted in a global/module (or an alias to one) names
                // the same owner as the global path members do.
                let Some(path) = self.literal_global_path(&expr) else {
                    return self.resolve_stored_param(index_expr, visiting);
                };
                Some(ReceiverResolution {
                    receiver: InstallerReceiver::Path { path },
                    decls: Vec::new(),
                    allowed_cells: Vec::new(),
                })
            }
            _ => None,
        }
    }

    /// The parameter `slot` holds since an earlier write of the function, one
    /// that ran if `slot` is reached, stored it there and none replaced it.
    fn resolve_stored_param(
        &self,
        slot: &LuaIndexExpr,
        visiting: &mut FxHashSet<LuaDeclId>,
    ) -> Option<ReceiverResolution> {
        if self.slot_writes.is_empty() {
            return None;
        }
        let LuaIndexKey::Expr(key) = slot.get_index_key()? else {
            return None;
        };
        let table = self
            .resolve_receiver_expr(&slot.get_prefix_expr()?, visiting)?
            .receiver;
        let key = self.extract_key(&key)?;
        let writes_before = || {
            self.slot_writes.iter().filter(|write| {
                write.receiver == table && write.range.end() <= slot.get_range().start()
            })
        };
        let stored = writes_before()
            .filter(|write| write.key.as_ref() == Some(&key))
            .max_by_key(|write| (write.range.start(), &write.value, !write.conditional))?;
        let SlotValue::Param(param_idx) = stored.value else {
            return None;
        };
        let ran_before_slot = !stored.conditional
            || slot
                .ancestors::<LuaBlock>()
                .flat_map(|block| block.get_stats().collect::<Vec<_>>())
                .any(|stat| {
                    matches!(stat, LuaStat::AssignStat(_))
                        && stat.get_range().contains_range(stored.range)
                });
        let replaced = writes_before()
            .filter(|write| write.range.start() >= stored.range.start())
            .any(|write| write.may_replace(&key, param_idx));
        if !ran_before_slot || replaced {
            return None;
        }
        Some(ReceiverResolution {
            receiver: InstallerReceiver::Param { param_idx },
            decls: Vec::new(),
            allowed_cells: Vec::new(),
        })
    }

    fn resolve_receiver_name(
        &self,
        name_expr: &LuaNameExpr,
        visiting: &mut FxHashSet<LuaDeclId>,
    ) -> Option<ReceiverResolution> {
        let range = name_expr.get_range();
        let Some(decl_id) = self.refs.get_decl_id(&range) else {
            let name = name_expr.get_name_text()?;
            return Some(ReceiverResolution {
                receiver: InstallerReceiver::Path {
                    path: SmolStr::new(name),
                },
                decls: Vec::new(),
                allowed_cells: Vec::new(),
            });
        };
        if let Some(param_idx) = self.params.get(&decl_id).copied() {
            self.parameter_is_unrebound(decl_id).then_some(())?;
            validate_param_decl(self.db, &decl_id, param_idx)?;
            return Some(ReceiverResolution {
                receiver: InstallerReceiver::Param {
                    param_idx: u16::try_from(param_idx).ok()?,
                },
                decls: Vec::new(),
                allowed_cells: Vec::new(),
            });
        }
        let decl = self.db.get_decl_index().get_decl(&decl_id)?;
        if decl.is_implicit_self() {
            self.parameter_is_unrebound(decl_id).then_some(())?;
            return Some(ReceiverResolution {
                receiver: InstallerReceiver::ImplicitSelf,
                decls: Vec::new(),
                allowed_cells: Vec::new(),
            });
        }
        if matches!(
            decl.extra,
            LuaDeclExtra::Global { .. } | LuaDeclExtra::Module { .. }
        ) {
            return Some(ReceiverResolution {
                receiver: InstallerReceiver::Path {
                    path: SmolStr::new(decl.get_name()),
                },
                decls: Vec::new(),
                allowed_cells: Vec::new(),
            });
        }
        if !matches!(decl.extra, LuaDeclExtra::Local { .. }) || !visiting.insert(decl_id) {
            return None;
        }
        if self
            .refs
            .get_decl_references(&decl_id)
            .is_some_and(|references| references.is_written_after_declaration(decl.get_position()))
        {
            visiting.remove(&decl_id);
            return None;
        }
        let mut resolution = if let Some(table_syntax) = decl.table_literal_initializer() {
            // A table constructed inside the function itself is a fresh local
            // table per invocation, not a captured registry declaration.
            if decl.get_position() >= self.signature_id.get_position() {
                visiting.remove(&decl_id);
                return None;
            }
            let table_range = syntax_range_in_root(self.root, table_syntax)?;
            ReceiverResolution {
                receiver: InstallerReceiver::Captured {
                    name: SmolStr::new(decl.get_name()),
                    table: crate::InFiled::new(self.file_id, table_range),
                },
                decls: vec![decl_id],
                allowed_cells: vec![(decl_id, range)],
            }
        } else {
            let value_syntax = decl.get_value_syntax_id()?;
            let value = value_syntax
                .to_node_from_root(self.root.syntax())?
                .pipe(LuaExpr::cast)?;
            let mut resolution = self.resolve_alias_value(&value, visiting)?;
            resolution.decls.push(decl_id);
            resolution.allowed_cells.push((decl_id, range));
            resolution
        };
        visiting.remove(&decl_id);
        if matches!(resolution.receiver, InstallerReceiver::Captured { .. }) {
            resolution.decls.dedup();
            resolution.allowed_cells.dedup();
        }
        Some(resolution)
    }

    fn resolve_alias_value(
        &self,
        value: &LuaExpr,
        visiting: &mut FxHashSet<LuaDeclId>,
    ) -> Option<ReceiverResolution> {
        let value = owned_unparen(value);
        match &value {
            LuaExpr::NameExpr(name_expr) => self.resolve_receiver_name(name_expr, visiting),
            LuaExpr::IndexExpr(_) => {
                let path = self.literal_global_path(&value)?;
                Some(ReceiverResolution {
                    receiver: InstallerReceiver::Path { path },
                    decls: Vec::new(),
                    allowed_cells: Vec::new(),
                })
            }
            LuaExpr::CallExpr(call_expr) => {
                let prefix = call_expr.get_prefix_expr()?;
                let LuaExpr::NameExpr(name_expr) = owned_unparen(&prefix) else {
                    return None;
                };
                if name_expr.get_name_text().as_deref() != Some("setmetatable") {
                    return None;
                }
                if let Some(decl_id) = self.refs.get_decl_id(&name_expr.get_range())
                    && let Some(decl) = self.db.get_decl_index().get_decl(&decl_id)
                    && decl.is_local()
                {
                    return None;
                }
                let first_arg = call_expr.get_args_list()?.get_args().next()?;
                self.resolve_alias_value(&first_arg, visiting)
            }
            _ => None,
        }
    }

    fn literal_global_path(&self, expr: &LuaExpr) -> Option<SmolStr> {
        fn collect(expr: &LuaExpr, segments: &mut Vec<SmolStr>) -> Option<()> {
            match expr {
                LuaExpr::NameExpr(name) => {
                    segments.push(SmolStr::new(name.get_name_text()?));
                    Some(())
                }
                LuaExpr::IndexExpr(index) => {
                    collect(&index.get_prefix_expr()?, segments)?;
                    match index.get_index_key()? {
                        LuaIndexKey::Name(token) => {
                            segments.push(SmolStr::new(token.get_name_text()))
                        }
                        LuaIndexKey::String(token) => {
                            segments.push(SmolStr::new(token.get_value()))
                        }
                        LuaIndexKey::Integer(token) => {
                            segments.push(SmolStr::new(token.get_number_value().to_string()))
                        }
                        _ => return None,
                    }
                    Some(())
                }
                LuaExpr::ParenExpr(paren) => collect(&paren.get_expr()?, segments),
                _ => None,
            }
        }
        let mut segments = Vec::new();
        collect(expr, &mut segments)?;
        let root_expr = {
            let mut current = expr.clone();
            loop {
                match current {
                    LuaExpr::ParenExpr(paren) => current = paren.get_expr()?,
                    LuaExpr::IndexExpr(index) => current = index.get_prefix_expr()?,
                    LuaExpr::NameExpr(name) => break name,
                    _ => return None,
                }
            }
        };
        if let Some(decl_id) = self.refs.get_decl_id(&root_expr.get_range()) {
            let decl = self.db.get_decl_index().get_decl(&decl_id)?;
            let is_global = matches!(
                decl.extra,
                LuaDeclExtra::Global { .. } | LuaDeclExtra::Module { .. }
            );
            if !is_global {
                return None;
            }
        }
        let path = segments.join(".");
        (!path.is_empty()).then_some(SmolStr::new(path))
    }

    fn resolve_param_index(&self, expr: &LuaExpr) -> Option<u16> {
        let mut visiting = FxHashSet::default();
        self.resolve_param_index_inner(expr, &mut visiting)
    }

    fn rhs_depends_on_actuals(&self, expr: &LuaExpr) -> bool {
        let mut visiting = FxHashSet::default();
        if self
            .resolve_param_index_inner(expr, &mut visiting)
            .is_some()
        {
            return true;
        }
        expr.descendants::<LuaNameExpr>().any(|name| {
            let Some(decl_id) = self.refs.get_decl_id(&name.get_range()) else {
                return false;
            };
            if self.params.contains_key(&decl_id) {
                return true;
            }
            if self
                .db
                .get_decl_index()
                .get_decl(&decl_id)
                .is_some_and(|decl| decl.is_implicit_self())
            {
                return true;
            }
            self.resolve_param_index_inner(
                &LuaExpr::NameExpr(name.clone()),
                &mut FxHashSet::default(),
            )
            .is_some()
        })
    }

    fn resolve_param_index_inner(
        &self,
        expr: &LuaExpr,
        visiting: &mut FxHashSet<LuaDeclId>,
    ) -> Option<u16> {
        let expr = owned_unparen(expr);
        match &expr {
            LuaExpr::NameExpr(name_expr) => {
                let range = name_expr.get_range();
                let decl_id = self.refs.get_decl_id(&range)?;
                if let Some(param_idx) = self.params.get(&decl_id).copied() {
                    self.parameter_is_unrebound(decl_id).then_some(())?;
                    validate_param_decl(self.db, &decl_id, param_idx)?;
                    return u16::try_from(param_idx).ok();
                }
                let decl = self.db.get_decl_index().get_decl(&decl_id)?;
                if !matches!(decl.extra, LuaDeclExtra::Local { .. }) || !visiting.insert(decl_id) {
                    return None;
                }
                if self
                    .refs
                    .get_decl_references(&decl_id)
                    .is_some_and(|references| {
                        references.is_written_after_declaration(decl.get_position())
                    })
                {
                    visiting.remove(&decl_id);
                    return None;
                }
                let result = (|| {
                    let value_syntax = decl.get_value_syntax_id()?;
                    let value = value_syntax
                        .to_node_from_root(self.root.syntax())?
                        .pipe(LuaExpr::cast)?;
                    self.resolve_param_index_inner(&value, visiting)
                })();
                visiting.remove(&decl_id);
                result
            }
            LuaExpr::CallExpr(call_expr) => {
                let prefix = call_expr.get_prefix_expr()?;
                let LuaExpr::NameExpr(name_expr) = owned_unparen(&prefix) else {
                    return None;
                };
                if name_expr.get_name_text().as_deref() != Some("setmetatable") {
                    return None;
                }
                if let Some(decl_id) = self.refs.get_decl_id(&name_expr.get_range())
                    && let Some(decl) = self.db.get_decl_index().get_decl(&decl_id)
                    && decl.is_local()
                {
                    return None;
                }
                let first_arg = call_expr.get_args_list()?.get_args().next()?;
                self.resolve_param_index_inner(&first_arg, visiting)
            }
            _ => None,
        }
    }

    fn extract_key(&self, expr: &LuaExpr) -> Option<InstallerKeySource> {
        let mut visiting = FxHashSet::default();
        self.extract_key_inner(expr, &mut visiting)
    }

    fn extract_key_inner(
        &self,
        expr: &LuaExpr,
        visiting: &mut FxHashSet<LuaDeclId>,
    ) -> Option<InstallerKeySource> {
        let expr = owned_unparen(expr);
        match &expr {
            LuaExpr::LiteralExpr(literal) => match literal.get_literal()? {
                glua_parser::LuaLiteralToken::String(token) => {
                    Some(InstallerKeySource::Literal(SmolStr::new(token.get_value())))
                }
                glua_parser::LuaLiteralToken::Number(token) => match token.get_number_value() {
                    glua_parser::NumberResult::Int(value) => {
                        Some(InstallerKeySource::Integer(value))
                    }
                    glua_parser::NumberResult::Uint(value) => {
                        i64::try_from(value).ok().map(InstallerKeySource::Integer)
                    }
                    glua_parser::NumberResult::Float(_) => None,
                },
                glua_parser::LuaLiteralToken::Bool(token) => {
                    Some(InstallerKeySource::Boolean(token.is_true()))
                }
                glua_parser::LuaLiteralToken::Nil(_) => Some(InstallerKeySource::Nil),
                glua_parser::LuaLiteralToken::Dots(_)
                | glua_parser::LuaLiteralToken::Question(_) => None,
            },
            LuaExpr::NameExpr(name_expr) => {
                let decl_id = self.refs.get_decl_id(&name_expr.get_range())?;
                if let Some(param_idx) = self.params.get(&decl_id).copied() {
                    self.parameter_is_unrebound(decl_id).then_some(())?;
                    validate_param_decl(self.db, &decl_id, param_idx)?;
                    return Some(InstallerKeySource::Param {
                        param_idx: u16::try_from(param_idx).ok()?,
                    });
                }
                let decl = self.db.get_decl_index().get_decl(&decl_id)?;
                if !matches!(decl.extra, LuaDeclExtra::Local { .. }) || !visiting.insert(decl_id) {
                    return None;
                }
                if self
                    .refs
                    .get_decl_references(&decl_id)
                    .is_some_and(|references| {
                        references.is_written_after_declaration(decl.get_position())
                    })
                {
                    visiting.remove(&decl_id);
                    return None;
                }
                let result = (|| {
                    let value_syntax = decl.get_value_syntax_id()?;
                    let value = value_syntax
                        .to_node_from_root(self.root.syntax())?
                        .pipe(LuaExpr::cast)?;
                    self.extract_key_inner(&value, visiting)
                })();
                visiting.remove(&decl_id);
                result
            }
            LuaExpr::IndexExpr(index_expr) => {
                let prefix = index_expr.get_prefix_expr()?;
                let param_idx = self.resolve_param_index(&prefix)?;
                let field = match index_expr.get_index_key()? {
                    LuaIndexKey::Name(token) => SmolStr::new(token.get_name_text()),
                    LuaIndexKey::String(token) => SmolStr::new(token.get_value()),
                    _ => return None,
                };
                if self.parameter_field_written_before(
                    param_idx,
                    &field,
                    index_expr.get_range().start(),
                ) {
                    return None;
                }
                Some(InstallerKeySource::ParamField { param_idx, field })
            }
            LuaExpr::BinaryExpr(binary) => {
                let op = binary.get_op_token()?.get_op();
                match op {
                    glua_parser::BinaryOperator::OpConcat => {
                        let mut parts = Vec::new();
                        self.collect_concat_parts(binary, &mut parts, visiting)?;
                        if parts.len() < 2 {
                            return None;
                        }
                        Some(InstallerKeySource::Concat { parts })
                    }
                    glua_parser::BinaryOperator::OpOr => {
                        let (left, right) = binary.get_exprs()?;
                        let left = self.extract_key_inner(&left, visiting)?;
                        let right = self.extract_key_inner(&right, visiting)?;
                        Some(InstallerKeySource::Default {
                            left: Box::new(left),
                            right: Box::new(right),
                        })
                    }
                    _ => None,
                }
            }
            LuaExpr::CallExpr(call_expr) => {
                let prefix = call_expr.get_prefix_expr()?;
                let LuaExpr::NameExpr(name_expr) = owned_unparen(&prefix) else {
                    return None;
                };
                if name_expr.get_name_text().as_deref() != Some("tostring") {
                    return None;
                }
                if let Some(decl_id) = self.refs.get_decl_id(&name_expr.get_range()) {
                    let decl = self.db.get_decl_index().get_decl(&decl_id)?;
                    if decl.is_local()
                        || self
                            .refs
                            .get_decl_references(&decl_id)
                            .is_some_and(|references| {
                                references.is_written_after_declaration(decl.get_position())
                            })
                    {
                        return None;
                    }
                }
                let first_arg = call_expr.get_args_list()?.get_args().next()?;
                let inner = self.extract_key_inner(&first_arg, visiting)?;
                Some(InstallerKeySource::ToString {
                    inner: Box::new(inner),
                })
            }
            _ => None,
        }
    }

    fn collect_concat_parts(
        &self,
        binary: &glua_parser::LuaBinaryExpr,
        parts: &mut Vec<InstallerKeySource>,
        visiting: &mut FxHashSet<LuaDeclId>,
    ) -> Option<()> {
        let (left, right) = binary.get_exprs()?;
        for expr in [left, right] {
            let expr = owned_unparen(&expr);
            if let LuaExpr::BinaryExpr(inner) = &expr
                && inner
                    .get_op_token()
                    .is_some_and(|op| op.get_op() == glua_parser::BinaryOperator::OpConcat)
            {
                self.collect_concat_parts(inner, parts, visiting)?;
                continue;
            }
            let source = self.extract_key_inner(&expr, visiting)?;
            match source {
                InstallerKeySource::Concat { parts: nested } => parts.extend(nested),
                other => parts.push(other),
            }
        }
        Some(())
    }

    fn extract_rhs(&self, expr: &LuaExpr) -> Option<InstallerRhsSource> {
        let unparenthesized = owned_unparen(expr);
        if let LuaExpr::IndexExpr(index_expr) = &unparenthesized {
            if let Some(prefix) = index_expr.get_prefix_expr()
                && let Some(param_idx) = self.resolve_param_index(&prefix)
            {
                let field = match index_expr.get_index_key()? {
                    LuaIndexKey::Name(token) => SmolStr::new(token.get_name_text()),
                    LuaIndexKey::String(token) => SmolStr::new(token.get_value()),
                    _ => return None,
                };
                if self.parameter_field_written_before(
                    param_idx,
                    &field,
                    index_expr.get_range().start(),
                ) {
                    return Some(InstallerRhsSource::Unknown);
                }
                return Some(InstallerRhsSource::ParamField { param_idx, field });
            }
        }
        if let Some(param_idx) = self.resolve_param_index(expr) {
            return Some(InstallerRhsSource::Param { param_idx });
        }
        let content = crate::db_index::derivation::fingerprint_of(
            &unparenthesized.syntax().text().to_string(),
        );
        Some(InstallerRhsSource::Definition {
            range: unparenthesized.get_range(),
            content,
        })
    }
}

trait Pipe: Sized {
    fn pipe<T>(self, f: impl FnOnce(Self) -> T) -> T {
        f(self)
    }
}
impl<T> Pipe for T {}

fn syntax_range_in_root(root: &LuaChunk, syntax_id: glua_parser::LuaSyntaxId) -> Option<TextRange> {
    let node = syntax_id.to_node_from_root(root.syntax())?;
    let table = glua_parser::LuaTableExpr::cast(node)?;
    Some(table.get_range())
}

fn closure_params(
    file_id: FileId,
    closure: &LuaClosureExpr,
) -> Option<FxHashMap<LuaDeclId, usize>> {
    let params_list = closure.get_params_list()?;
    let mut params = FxHashMap::default();
    for (idx, param) in params_list.get_params().enumerate() {
        let token = param.get_name_token()?;
        if token.get_name_text() == "..." {
            break;
        }
        let decl_id = LuaDeclId::new(file_id, token.get_range().start());
        params.insert(decl_id, idx);
    }
    Some(params)
}

fn closure_decl_id(db: &DbIndex, file_id: FileId, closure: &LuaClosureExpr) -> Option<LuaDeclId> {
    if let Some(local_func) = closure.get_parent::<LuaLocalFuncStat>() {
        let name = local_func.get_local_name()?;
        let decl_id = LuaDeclId::new(file_id, name.get_range().start());
        return db
            .get_decl_index()
            .get_decl(&decl_id)
            .is_some()
            .then_some(decl_id);
    }
    let values = closure.ancestors::<LuaLocalStat>().next()?;
    let value_exprs = values.get_value_exprs().collect::<Vec<_>>();
    let value_idx = value_exprs
        .iter()
        .position(|expr| owned_unparen(expr).get_syntax_id() == closure.get_syntax_id())?;
    let local_name = values.get_local_name_list().nth(value_idx)?;
    let decl_id = LuaDeclId::new(file_id, local_name.get_range().start());
    let decl = db.get_decl_index().get_decl(&decl_id)?;
    matches!(decl.extra, LuaDeclExtra::Local { .. }).then_some(decl_id)
}

fn validate_param_decl(db: &DbIndex, decl_id: &LuaDeclId, expected_idx: usize) -> Option<()> {
    let decl = db.get_decl_index().get_decl(decl_id)?;
    match decl.extra {
        LuaDeclExtra::Param { idx, .. } if idx == expected_idx => Some(()),
        LuaDeclExtra::Param { .. } => {
            // The reference index names the declaration position, which is
            // authoritative for ordinary parameters even if the extra index
            // was synthesized before the signature settled.
            Some(())
        }
        _ => None,
    }
}

fn captured_receiver_read_is_closed(
    root: &LuaChunk,
    refs: &crate::FileReference,
    receiver_id: LuaDeclId,
    range: TextRange,
) -> bool {
    let Some(name_expr) = root
        .syntax()
        .covering_element(range)
        .ancestors()
        .find_map(LuaNameExpr::cast)
        .filter(|name| name.get_range() == range)
    else {
        return false;
    };
    if name_expr.get_name_text().is_none() || refs.get_decl_id(&range) != Some(receiver_id) {
        return false;
    }
    let Some(parent) = name_expr.syntax().parent() else {
        return false;
    };
    let Some(index_expr) = LuaIndexExpr::cast(parent.clone()) else {
        return false;
    };
    if index_expr
        .get_prefix_expr()
        .is_none_or(|prefix| prefix.get_range() != range)
    {
        return false;
    }
    let mut top = index_expr.syntax().clone();
    while let Some(parent) = top.parent().filter(|parent| {
        LuaIndexExpr::cast(parent.clone())
            .and_then(|index| index.get_prefix_expr())
            .is_some_and(|prefix| prefix.get_range() == top.text_range())
    }) {
        top = parent;
    }
    let Some(top_index) = LuaIndexExpr::cast(top) else {
        return false;
    };
    let top_range = top_index.syntax().text_range();
    let Some(parent) = top_index.syntax().parent() else {
        return false;
    };
    if LuaAssignStat::cast(parent.clone()).is_some() {
        return true;
    }
    if let Some(call) = glua_parser::LuaCallExpr::cast(parent.clone()) {
        if call
            .get_prefix_expr()
            .is_none_or(|prefix| prefix.get_range() != top_range)
        {
            return true;
        }
        let passes_receiver_as_self = top_index
            .get_index_token()
            .is_some_and(|token| token.is_colon())
            && top_index
                .get_prefix_expr()
                .is_some_and(|prefix| prefix.get_range() == range);
        return !passes_receiver_as_self;
    }
    if let Some(func_stat) = glua_parser::LuaFuncStat::cast(parent.clone()) {
        return func_stat
            .get_func_name()
            .is_none_or(|name| name.syntax().text_range() != top_range);
    }
    true
}

fn closure_uses_accounted(
    db: &DbIndex,
    file_id: FileId,
    root: &LuaChunk,
    refs: &crate::FileReference,
    decl_id: LuaDeclId,
    visiting: &mut FxHashSet<LuaDeclId>,
) -> bool {
    if !visiting.insert(decl_id) {
        return false;
    }
    let result = closure_uses_accounted_inner(db, file_id, root, refs, decl_id, visiting);
    visiting.remove(&decl_id);
    result
}

fn closure_uses_accounted_inner(
    db: &DbIndex,
    file_id: FileId,
    root: &LuaChunk,
    refs: &crate::FileReference,
    decl_id: LuaDeclId,
    visiting: &mut FxHashSet<LuaDeclId>,
) -> bool {
    let Some(decl_refs) = refs.get_decl_references(&decl_id) else {
        return false;
    };
    let decl_range = db
        .get_decl_index()
        .get_decl(&decl_id)
        .map(|decl| decl.get_range());
    let decl = db.get_decl_index().get_decl(&decl_id);
    if decl.is_some_and(|decl| decl_refs.is_written_after_declaration(decl.get_position())) {
        return false;
    }
    let own_closure_range = decl
        .and_then(|decl| decl.get_value_syntax_id())
        .filter(|id| glua_parser::LuaClosureExpr::can_cast(id.get_kind()))
        .map(|id| id.get_range());
    let mut accounted_use = false;
    for cell in decl_refs.cells.iter() {
        if Some(cell.range) == decl_range {
            continue;
        }
        if cell.is_write {
            return false;
        }
        let Some(name_expr) = root
            .syntax()
            .covering_element(cell.range)
            .ancestors()
            .find_map(LuaNameExpr::cast)
            .filter(|name| name.get_range() == cell.range)
        else {
            return false;
        };
        if is_direct_call_prefix(&name_expr) {
            if own_closure_range.is_none_or(|range| !range.contains_range(cell.range)) {
                accounted_use = true;
            }
            continue;
        }
        let Some(alias_decl_id) = local_alias_decl_for_value(file_id, &name_expr) else {
            return false;
        };
        let Some(alias_decl) = db.get_decl_index().get_decl(&alias_decl_id) else {
            return false;
        };
        if !matches!(alias_decl.extra, LuaDeclExtra::Local { .. }) {
            return false;
        }
        if !closure_uses_accounted(db, file_id, root, refs, alias_decl_id, visiting) {
            return false;
        }
        accounted_use = true;
    }
    accounted_use
}

fn is_direct_call_prefix(name_expr: &LuaNameExpr) -> bool {
    let mut node = name_expr.syntax().clone();
    loop {
        let Some(parent) = node.parent() else {
            return false;
        };
        if let Some(paren) = glua_parser::LuaParenExpr::cast(parent.clone())
            && paren
                .get_expr()
                .is_some_and(|inner| inner.syntax() == &node)
        {
            node = parent;
            continue;
        }
        if let Some(call) = glua_parser::LuaCallExpr::cast(parent)
            && call
                .get_prefix_expr()
                .is_some_and(|prefix| prefix.syntax() == &node)
        {
            return true;
        }
        return false;
    }
}

fn local_alias_decl_for_value(file_id: FileId, name_expr: &LuaNameExpr) -> Option<LuaDeclId> {
    let parent = name_expr.syntax().parent()?;
    let local_stat = if let Some(paren) = glua_parser::LuaParenExpr::cast(parent.clone()) {
        paren.syntax().parent().and_then(LuaLocalStat::cast)?
    } else {
        LuaLocalStat::cast(parent)?
    };
    let value_exprs = local_stat.get_value_exprs().collect::<Vec<_>>();
    let value_idx = value_exprs
        .iter()
        .position(|expr| owned_unparen(expr).syntax() == name_expr.syntax())?;
    let local_name = local_stat.get_local_name_list().nth(value_idx)?;
    Some(LuaDeclId::new(file_id, local_name.get_range().start()))
}

fn owned_unparen(expr: &LuaExpr) -> LuaExpr {
    let mut current = expr.clone();
    while let LuaExpr::ParenExpr(paren) = &current {
        let Some(inner) = paren.get_expr() else {
            break;
        };
        current = inner;
    }
    current
}
