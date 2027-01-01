mod definite_local_loop;
mod function_index;
mod infer_array;
pub(crate) use function_index::{code_index_function, index_function_is_open};
pub(crate) use infer_array::{check_index_in_range, check_iter_var_range};

use glua_parser::{
    LuaAstNode, LuaBlock, LuaCallExpr, LuaChunk, LuaClosureExpr, LuaExpr, LuaForStat, LuaIndexExpr,
    LuaIndexKey, LuaIndexMemberExpr, LuaLocalStat, LuaNameExpr, LuaStat, LuaTableExpr,
    NumberResult, PathTrait,
};
use rowan::{TextRange, TextSize};
use rustc_hash::FxHashSet;
use smol_str::SmolStr;
use std::borrow::Cow;
use std::sync::Arc;

use crate::{
    CacheEntry, CallerSite, FileId, GenericTpl, GlobalId, GmodRealm, InFiled, InferGuardRef,
    LuaAliasCallKind, LuaDeclId, LuaInferCache, LuaInstanceType, LuaMemberOwner, LuaOperatorOwner,
    TypeOps,
    compilation::{
        analyzer::{
            dominating_guarded_table_bootstrap_range, for_range_pairs_source_for_var,
            is_guarded_table_definition_site, reads_own_pairs_key,
        },
        get_scripted_class_info_for_file, get_scripted_class_type_decl_id,
    },
    db_index::{
        DbIndex, LuaGenericType, LuaIntersectionType, LuaMember, LuaMemberIndexItem, LuaMemberKey,
        LuaMergedTableType, LuaObjectType, LuaOperatorMetaMethod, LuaTupleType, LuaType,
        LuaTypeDeclId, LuaUnionType, derivation, intern_smol_str,
    },
    enum_variable_is_param, get_keyof_members, get_tpl_ref_extend_type,
    semantic::{
        InferGuard,
        cache::FlowOrigin,
        cached_visible_super_types,
        generic::{TypeSubstitutor, instantiate_type_generic},
        infer::{
            VarRefId, VarRefRootId,
            infer_index::infer_array::infer_array_member,
            infer_name::get_name_expr_var_ref_id,
            narrow::{
                get_type_at_flow::try_get_cross_file_numeric_range_population_type_for_index,
                get_var_ref_type, infer_expr_narrow_type, infer_expr_narrow_type_with_flow_origin,
                var_ref_can_be_narrowed,
            },
        },
        is_doc_tag_table_const,
        member::MatchedSlots,
        member::MemberReadSite,
        member::cached_local_class_table_member_ids,
        member::filled_field_type,
        member::filling_tables,
        member::find_members_with_key,
        member::get_buildin_type_map_type_id,
        member::holds_base_class_table,
        member::infer_owner_raw_member_type_with_realm_cached,
        member::intersect_member_types,
        member::legacy_field_guarantees_present_for_prefix,
        member::legacy_member_guarantees_present_for_owner,
        member::member_key_as_type,
        member::member_key_matches_type,
        member::merge_open_table_types,
        member::resolve_dynamic_field_member,
        member::resolve_inherited_dynamic_field_member,
        member::resolve_installed_dynamic_field_member_as,
        member::resolve_member_item_type,
        member::resolve_member_item_with_realm,
        member::source_survives_table_generation_cutoff,
        type_check::{self, check_type_compact},
    },
};

use super::{
    InferFailReason, InferResult, infer_expr,
    infer_name::{contains_self_infer, infer_global_type_cached},
};

/// The tables a member lookup is walking, the per-call table whose base
struct HoistedIndexAccess {
    syntax_id: glua_parser::LuaSyntaxId,
    index_key: Option<LuaIndexKey>,
    member_key: Option<Result<LuaMemberKey, InferFailReason>>,
    member_key_or_unknown: Option<Result<LuaMemberKey, InferFailReason>>,
    site_realm: Option<crate::GmodRealm>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct TableMemberContext {
    table: InFiled<TextRange>,
    instance_read: Option<Arc<LuaInstanceType>>,
    instance: Option<Arc<LuaInstanceType>>,
    inherited: bool,
}

struct TableMemberAnswer {
    result: InferResult,
    saw_recursive_class: bool,
    entered: std::ops::Range<usize>,
    cut: Vec<InFiled<TextRange>>,
    instance_entered: std::ops::Range<usize>,
    instance_cut: Vec<TableMemberContext>,
    class_checked: Vec<LuaTypeDeclId>,
    class_refused: Vec<LuaTypeDeclId>,
    witnesses: Vec<AnswerWitness>,
}

struct AnswerWitness {
    answer: Arc<TableMemberAnswer>,
    entry_refused: Vec<LuaTypeDeclId>,
}

#[derive(Default)]
struct ConsumingReads {
    tables: Vec<std::ops::Range<usize>>,
    instances: Vec<std::ops::Range<usize>>,
}

#[derive(Default)]
struct ReadNeeds {
    cuts: Vec<InFiled<TextRange>>,
    instance_cuts: Vec<TableMemberContext>,
}

struct ValidatedRead {
    answer: *const TableMemberAnswer,
    refused_on_entry: Vec<LuaTypeDeclId>,
    uncovered_cuts: Vec<InFiled<TextRange>>,
    uncovered_instance_cuts: Vec<TableMemberContext>,
}

struct ActiveTableWalk {
    entered_start: usize,
    stack_base: usize,
    cut: Vec<InFiled<TextRange>>,
    instance_entered_start: usize,
    instance_cut: Vec<TableMemberContext>,
    class_checked: Vec<LuaTypeDeclId>,
    class_refused: Vec<LuaTypeDeclId>,
    witnesses: Vec<AnswerWitness>,
}

#[derive(Default)]
struct TableMemberLookupGuard {
    tables: FxHashSet<InFiled<TextRange>>,
    active: Vec<InFiled<TextRange>>,
    active_positions: rustc_hash::FxHashMap<InFiled<TextRange>, usize>,
    insert_journal: Vec<InFiled<TextRange>>,
    instance_reads: FxHashSet<TableMemberContext>,
    instance_journal: Vec<TableMemberContext>,
    instance_positions: rustc_hash::FxHashMap<TableMemberContext, usize>,
    instance: Option<Arc<LuaInstanceType>>,
    inherited: bool,
    /// What the tables filling each type gave, `FieldNotFound` until they have.
    filled: rustc_hash::FxHashMap<LuaType, InferResult>,
    /// Per-union memo of `infer_inherited_member` results by supertype id,
    /// active while walking a large union of sibling subclasses (e.g. PAC3
    /// part types sharing `pac_part_base`).
    inherited_cache: Option<rustc_hash::FxHashMap<LuaTypeDeclId, InferResult>>,
    hoisted_access: Option<HoistedIndexAccess>,
    /// Set if an inheritance cycle (`RecursiveInfer`) was hit during the
    /// current `infer_inherited_member` call so cycle-dependent results are
    /// never cached across sibling arms.
    saw_cycle: bool,
    table_answers: rustc_hash::FxHashMap<TableMemberContext, Vec<Arc<TableMemberAnswer>>>,
    table_walks: Vec<ActiveTableWalk>,
    consuming_scratch: ConsumingReads,
    validated_scratch: Vec<ValidatedRead>,
    saw_ok: bool,
    #[cfg(test)]
    test_walks: usize,
}

#[cfg(test)]
fn shared_reads_off() -> bool {
    SHARED_READS_OFF.with(std::cell::Cell::get)
}

#[cfg(not(test))]
fn shared_reads_off() -> bool {
    false
}

#[cfg(test)]
thread_local! {
    static TABLE_WALK_COUNTS: std::cell::Cell<(usize, usize, usize)> =
        const { std::cell::Cell::new((0, 0, 0)) };
    pub(super) static SHARED_READS_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static TABLE_COVERAGE_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl TableMemberLookupGuard {
    fn open_table_walk(&mut self) {
        self.table_walks.push(ActiveTableWalk {
            entered_start: self.insert_journal.len(),
            stack_base: self.active.len(),
            cut: Vec::new(),
            instance_entered_start: self.instance_journal.len(),
            instance_cut: Vec::new(),
            class_checked: Vec::new(),
            class_refused: Vec::new(),
            witnesses: Vec::new(),
        });
        #[cfg(test)]
        self.note_walk();
    }

    #[cfg(test)]
    fn note_walk(&mut self) {
        self.test_walks += 1;
        TABLE_WALK_COUNTS.with(|counts| {
            let (most, fired, refused) = counts.get();
            counts.set((most.max(self.test_walks), fired, refused));
        });
    }

    fn insert(&mut self, table: InFiled<TextRange>) -> bool {
        if !self.tables.insert(table.clone()) {
            let position = self.active_positions[&table];
            for walk in &mut self.table_walks {
                if position < walk.stack_base && !walk.cut.contains(&table) {
                    walk.cut.push(table.clone());
                }
            }
            return false;
        }
        self.active_positions
            .insert(table.clone(), self.active.len());
        self.active.push(table.clone());
        self.insert_journal.push(table);
        true
    }

    fn remove(&mut self, table: &InFiled<TextRange>) {
        self.tables.remove(table);
        self.active_positions.remove(table);
        debug_assert_eq!(self.active.last(), Some(table));
        self.active.pop();
    }

    fn insert_instance(&mut self, context: TableMemberContext) -> bool {
        if !self.instance_reads.insert(context.clone()) {
            let position = self.instance_positions[&context];
            for walk in self.table_walks.iter_mut().skip(position + 1) {
                if !walk.instance_cut.contains(&context) {
                    walk.instance_cut.push(context.clone());
                }
            }
            return false;
        }
        self.instance_positions
            .insert(context.clone(), self.table_walks.len() - 1);
        self.instance_journal.push(context);
        true
    }

    fn remove_instance(&mut self, context: &TableMemberContext) {
        self.instance_reads.remove(context);
        self.instance_positions.remove(context);
    }

    fn record_class_check(&mut self, type_id: &LuaTypeDeclId, refused: bool) {
        for walk in &mut self.table_walks {
            if refused {
                if !walk.class_checked.contains(type_id) && !walk.class_refused.contains(type_id) {
                    walk.class_refused.push(type_id.clone());
                }
            } else if !walk.class_checked.contains(type_id) {
                walk.class_checked.push(type_id.clone());
            }
        }
    }

    fn member_context(&self, table: &InFiled<TextRange>) -> TableMemberContext {
        TableMemberContext {
            table: table.clone(),
            instance_read: None,
            instance: self.instance.clone(),
            inherited: self.inherited,
        }
    }

    fn instance_context(&self, inst: &Arc<LuaInstanceType>) -> TableMemberContext {
        TableMemberContext {
            table: inst.get_range().clone(),
            instance_read: Some(Arc::clone(inst)),
            instance: self.instance.clone(),
            inherited: self.inherited,
        }
    }

    fn note_result(&mut self, result: &InferResult) {
        if result.is_ok() && !self.saw_ok {
            self.saw_ok = true;
            self.table_answers.clear();
        }
    }

    fn record_witness(walk: &mut ActiveTableWalk, answer: &Arc<TableMemberAnswer>) {
        let witness = AnswerWitness {
            answer: Arc::clone(answer),
            entry_refused: answer
                .class_refused
                .iter()
                .filter(|type_id| !walk.class_checked.contains(*type_id))
                .cloned()
                .collect(),
        };
        let seen = walk.witnesses.iter().any(|recorded| {
            Arc::ptr_eq(&recorded.answer, answer) && recorded.entry_refused == witness.entry_refused
        });
        if !seen {
            walk.witnesses.push(witness);
        }
    }

    fn walk_covers_direct(&self, walk: &ActiveTableWalk, answer: &TableMemberAnswer) -> bool {
        #[cfg(test)]
        TABLE_COVERAGE_CHECKS.with(|checks| checks.set(checks.get() + 1));
        if answer.saw_recursive_class
            || answer.entered.start < walk.entered_start
            || answer.instance_entered.start < walk.instance_entered_start
        {
            return false;
        }
        for type_id in &answer.class_checked {
            if !walk.class_checked.contains(type_id) {
                return false;
            }
        }
        for type_id in &answer.class_refused {
            if !walk.class_refused.contains(type_id) || walk.class_checked.contains(type_id) {
                return false;
            }
        }
        for cut in &answer.cut {
            if !walk.cut.contains(cut) && !self.insert_journal[walk.entered_start..].contains(cut) {
                return false;
            }
        }
        for cut in &answer.instance_cut {
            if !walk.instance_cut.contains(cut) {
                return false;
            }
        }
        true
    }

    fn walk_covers_answer(&self, walk: &ActiveTableWalk, mut answer: &TableMemberAnswer) -> bool {
        loop {
            if !self.walk_covers_direct(walk, answer) {
                return false;
            }
            match answer.witnesses.as_slice() {
                [] => return true,
                [only] if only.entry_refused.is_empty() => answer = &only.answer,
                [_] => return false,
                fork => {
                    // Answers share immutable predecessors. For this fixed
                    // consuming walk, each predecessor's direct checks depend
                    // on the walk, not on which path reached it. Refusals
                    // belong to edges and must still be checked on every edge.
                    //
                    // Keep the common leaf and linear chain allocation-free.
                    let mut pending: Vec<_> = fork.iter().rev().collect();
                    let mut visited = FxHashSet::default();
                    while let Some(witness) = pending.pop() {
                        if !witness.entry_refused.is_empty() {
                            return false;
                        }
                        let answer = witness.answer.as_ref();
                        if visited.insert(std::ptr::from_ref(answer)) {
                            if !self.walk_covers_direct(walk, answer) {
                                return false;
                            }
                            pending.extend(answer.witnesses.iter().rev());
                        }
                    }
                    return true;
                }
            }
        }
    }

    fn record_witness_unless_covered(&mut self, answer: &Arc<TableMemberAnswer>) {
        let covered = self
            .table_walks
            .last()
            .is_some_and(|walk| self.walk_covers_answer(walk, answer));
        if !covered && let Some(walk) = self.table_walks.last_mut() {
            Self::record_witness(walk, answer);
        }
    }

    fn replay_settled_answer(
        &mut self,
        context: &TableMemberContext,
        infer_guard: &InferGuardRef,
    ) -> Option<InferResult> {
        let answers = self.table_answers.get(context)?;
        if !self.saw_ok
            && let Some(answer) = answers.first()
            && answer.result == Err(InferFailReason::FieldNotFound)
            && answer.class_checked.is_empty()
            && answer.class_refused.is_empty()
            && answer.instance_cut.is_empty()
            && answer.instance_entered.is_empty()
            && !answer.saw_recursive_class
        {
            let answer = Arc::clone(answer);
            self.record_witness_unless_covered(&answer);
            let result = answer.result.clone();
            if answer.saw_recursive_class {
                self.saw_cycle = true;
            }
            return Some(result);
        }
        let mut consuming = std::mem::take(&mut self.consuming_scratch);
        let mut validated = std::mem::take(&mut self.validated_scratch);
        consuming.tables.clear();
        consuming.instances.clear();
        validated.clear();
        let held = answers.iter().find(|answer| {
            consuming.tables.clear();
            consuming.instances.clear();
            validated.clear();
            self.answer_needs(
                answer,
                infer_guard,
                &mut consuming,
                &answer.class_refused,
                &mut validated,
            )
            .is_some()
        });
        self.consuming_scratch = consuming;
        self.validated_scratch = validated;
        let Some(answer) = held else {
            #[cfg(test)]
            TABLE_WALK_COUNTS.with(|counts| {
                let (walks, fired, refused) = counts.get();
                counts.set((walks, fired, refused + 1));
            });
            return None;
        };
        let answer = Arc::clone(answer);
        #[cfg(test)]
        TABLE_WALK_COUNTS.with(|counts| {
            let (walks, fired, refused) = counts.get();
            counts.set((walks, fired + 1, refused));
        });
        self.record_witness_unless_covered(&answer);
        let result = answer.result.clone();
        if answer.saw_recursive_class {
            self.saw_cycle = true;
        }
        Some(result)
    }

    fn entered_during<T: PartialEq>(
        consuming: &[std::ops::Range<usize>],
        journal: &[T],
        cut: &T,
    ) -> bool {
        consuming
            .iter()
            .any(|entered| journal[entered.clone()].contains(cut))
    }

    fn answer_needs(
        &self,
        answer: &Arc<TableMemberAnswer>,
        infer_guard: &InferGuardRef,
        consuming: &mut ConsumingReads,
        refused_on_entry: &[LuaTypeDeclId],
        validated: &mut Vec<ValidatedRead>,
    ) -> Option<ReadNeeds> {
        let tables = &self.tables;
        let journal = &self.insert_journal;
        let instance_reads = &self.instance_reads;
        let instance_journal = &self.instance_journal;
        if !journal[answer.entered.clone()]
            .iter()
            .all(|table| !tables.contains(table))
            || !instance_journal[answer.instance_entered.clone()]
                .iter()
                .all(|read| !instance_reads.contains(read))
            || !answer
                .class_checked
                .iter()
                .all(|type_id| !infer_guard.contains(type_id))
            || !refused_on_entry
                .iter()
                .all(|type_id| infer_guard.contains(type_id))
        {
            return None;
        }
        if let Some(read) = validated.iter().find(|read| {
            std::ptr::eq(read.answer, Arc::as_ptr(answer))
                && read.refused_on_entry == refused_on_entry
        }) {
            let covered =
                read.uncovered_cuts
                    .iter()
                    .all(|cut| Self::entered_during(&consuming.tables, journal, cut))
                    && read.uncovered_instance_cuts.iter().all(|cut| {
                        Self::entered_during(&consuming.instances, instance_journal, cut)
                    });
            return covered.then(|| ReadNeeds {
                cuts: read.uncovered_cuts.clone(),
                instance_cuts: read.uncovered_instance_cuts.clone(),
            });
        }
        let mut needs = ReadNeeds::default();
        for cut in &answer.cut {
            if tables.contains(cut) {
                continue;
            }
            if !Self::entered_during(&consuming.tables, journal, cut) {
                return None;
            }
            needs.cuts.push(cut.clone());
        }
        for cut in &answer.instance_cut {
            if instance_reads.contains(cut) {
                continue;
            }
            if !Self::entered_during(&consuming.instances, instance_journal, cut) {
                return None;
            }
            needs.instance_cuts.push(cut.clone());
        }
        for witness in &answer.witnesses {
            consuming.tables.push(answer.entered.clone());
            consuming.instances.push(answer.instance_entered.clone());
            let needed = self.answer_needs(
                &witness.answer,
                infer_guard,
                consuming,
                &witness.entry_refused,
                validated,
            );
            consuming.tables.pop();
            consuming.instances.pop();
            let needed = needed?;
            for cut in needed.cuts {
                if !journal[answer.entered.clone()].contains(&cut) && !needs.cuts.contains(&cut) {
                    needs.cuts.push(cut);
                }
            }
            for cut in needed.instance_cuts {
                if !instance_journal[answer.instance_entered.clone()].contains(&cut)
                    && !needs.instance_cuts.contains(&cut)
                {
                    needs.instance_cuts.push(cut);
                }
            }
        }
        validated.push(ValidatedRead {
            answer: Arc::as_ptr(answer),
            refused_on_entry: refused_on_entry.to_vec(),
            uncovered_cuts: needs.cuts.clone(),
            uncovered_instance_cuts: needs.instance_cuts.clone(),
        });
        Some(needs)
    }

    fn settle_table_answer(
        &mut self,
        context: TableMemberContext,
        walk: ActiveTableWalk,
        result: InferResult,
        saw_recursive_class: bool,
    ) {
        self.note_result(&result);
        let ActiveTableWalk {
            entered_start,
            cut,
            instance_entered_start,
            instance_cut,
            class_checked,
            mut class_refused,
            witnesses,
            ..
        } = walk;
        class_refused.retain(|type_id| !class_checked.contains(type_id));
        let answer = Arc::new(TableMemberAnswer {
            result,
            saw_recursive_class,
            entered: entered_start..self.insert_journal.len(),
            cut,
            instance_entered: instance_entered_start..self.instance_journal.len(),
            instance_cut,
            class_checked,
            class_refused,
            witnesses,
        });
        let has_deps = answer.saw_recursive_class
            || !answer.cut.is_empty()
            || !answer.instance_cut.is_empty()
            || !answer.class_checked.is_empty()
            || !answer.class_refused.is_empty()
            || !answer.witnesses.is_empty();
        let answers = self.table_answers.entry(context).or_default();
        let existing = answers.iter().find_map(|kept| {
            (kept.result == answer.result
                && kept.cut == answer.cut
                && kept.instance_cut == answer.instance_cut
                && kept.class_checked == answer.class_checked
                && kept.class_refused == answer.class_refused
                && kept.witnesses.len() == answer.witnesses.len()
                && kept
                    .witnesses
                    .iter()
                    .zip(answer.witnesses.iter())
                    .all(|(kept, new)| {
                        Arc::ptr_eq(&kept.answer, &new.answer)
                            && kept.entry_refused == new.entry_refused
                    }))
            .then(|| Arc::clone(kept))
        });
        let settled = match existing {
            Some(kept) => kept,
            None => {
                let kept = Arc::clone(&answer);
                answers.push(answer);
                kept
            }
        };
        if has_deps {
            let covered = self
                .table_walks
                .last()
                .is_some_and(|parent| self.walk_covers_answer(parent, &settled));
            if !covered && let Some(parent) = self.table_walks.last_mut() {
                Self::record_witness(parent, &settled);
            }
        }
    }

    fn resolve_index_key(&self, index_expr: &LuaIndexMemberExpr) -> Option<LuaIndexKey> {
        if let Some(hoisted) = &self.hoisted_access
            && hoisted.syntax_id == index_expr.get_syntax_id()
        {
            return hoisted.index_key.clone();
        }
        index_expr.get_index_key()
    }

    fn resolve_member_key(
        &mut self,
        db: &DbIndex,
        cache: &mut LuaInferCache,
        index_expr: &LuaIndexMemberExpr,
        index_key: &LuaIndexKey,
    ) -> Result<LuaMemberKey, InferFailReason> {
        if let Some(hoisted) = &mut self.hoisted_access
            && hoisted.syntax_id == index_expr.get_syntax_id()
        {
            if let Some(cached) = &hoisted.member_key {
                return cached.clone();
            }
            let result = LuaMemberKey::from_index_key(db, cache, index_key);
            hoisted.member_key = Some(result.clone());
            return result;
        }
        LuaMemberKey::from_index_key(db, cache, index_key)
    }

    fn resolve_member_key_or_unknown(
        &mut self,
        db: &DbIndex,
        cache: &mut LuaInferCache,
        index_expr: &LuaIndexMemberExpr,
        index_key: &LuaIndexKey,
    ) -> Result<LuaMemberKey, InferFailReason> {
        if let Some(hoisted) = &mut self.hoisted_access
            && hoisted.syntax_id == index_expr.get_syntax_id()
        {
            if let Some(cached) = &hoisted.member_key_or_unknown {
                return cached.clone();
            }
            let result = LuaMemberKey::from_index_key_or_unknown(db, cache, index_key);
            hoisted.member_key_or_unknown = Some(result.clone());
            return result;
        }
        LuaMemberKey::from_index_key_or_unknown(db, cache, index_key)
    }

    fn resolve_site_realm(
        &mut self,
        db: &DbIndex,
        index_expr: &LuaIndexMemberExpr,
        site: &CallerSite,
    ) -> crate::GmodRealm {
        if let Some(hoisted) = &mut self.hoisted_access
            && hoisted.syntax_id == index_expr.get_syntax_id()
        {
            return *hoisted.site_realm.get_or_insert_with(|| site.realm(db));
        }
        site.realm(db)
    }

    /// The type the dynamic fields of `table` are read through: the per-call
    /// table when the lookup reads that table's base, so fields written through
    /// the tables other calls made stay out.
    fn dynamic_field_prefix(&self, table: &InFiled<TextRange>) -> LuaType {
        match &self.instance {
            Some(instance) if instance.get_base() == &LuaType::TableConst(table.clone()) => {
                LuaType::Instance(instance.clone())
            }
            _ => LuaType::TableConst(table.clone()),
        }
    }
}

/// A member declared `---@field x self` yields the receiver's own type, so
/// `ent.Entity` resolves to whatever `ent` is (including a narrowed class).
pub(crate) fn substitute_member_self_type(
    db: &DbIndex,
    member_type: LuaType,
    prefix_type: &LuaType,
) -> LuaType {
    if !contains_self_infer(&member_type) {
        return member_type;
    }
    let mut substitutor = TypeSubstitutor::new();
    substitutor.add_self_type(crate::semantic::generic::build_self_type(db, prefix_type));
    instantiate_type_generic(db, &member_type, &substitutor)
}

pub fn infer_index_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexExpr,
    pass_flow: bool,
) -> InferResult {
    // A dynamic-key read that a `t[k] = t[k] or {}` bootstrap dominates is
    // answered by that statement.
    if matches!(index_expr.get_index_key(), Some(LuaIndexKey::Expr(_)))
        && let Some(bootstrap_range) = dominating_guarded_table_bootstrap_range(&index_expr)
    {
        return Ok(LuaType::TableConst(InFiled::new(
            cache.get_file_id(),
            bootstrap_range,
        )));
    }

    if pass_flow
        && let Some(populated_type) =
            try_get_cross_file_numeric_range_population_type_for_index(db, cache, &index_expr)
    {
        return Ok(populated_type);
    }

    let prefix_expr = index_expr.get_prefix_expr().ok_or(InferFailReason::None)?;
    let mut prefix_is_unresolved_param = false;
    let prefix_type = match infer_expr(db, cache, prefix_expr.clone()) {
        Ok(prefix_type) => prefix_type,
        Err(InferFailReason::UnResolveDeclType(decl_id))
            if is_unresolved_param_decl(db, decl_id) =>
        {
            prefix_is_unresolved_param = true;
            LuaType::Unknown
        }
        Err(err) => return Err(err),
    };
    let index_member_expr = LuaIndexMemberExpr::IndexExpr(index_expr.clone());
    let reason =
        match infer_member_by_member_key(db, cache, &prefix_type, index_member_expr.clone()) {
            Ok(member_type) => {
                if pass_flow {
                    return infer_index_result_pass_flow(
                        db,
                        cache,
                        index_expr,
                        member_type,
                        &prefix_type,
                    );
                }
                return Ok(member_type);
            }
            Err(InferFailReason::FieldNotFound) => InferFailReason::FieldNotFound,
            Err(err) => return Err(err),
        };

    match infer_member_by_operator(
        db,
        cache,
        &prefix_type,
        index_member_expr,
        &InferGuard::new(),
    ) {
        Ok(member_type) => {
            if pass_flow {
                return infer_index_result_pass_flow(
                    db,
                    cache,
                    index_expr,
                    member_type,
                    &prefix_type,
                );
            }
            return Ok(member_type);
        }
        Err(InferFailReason::FieldNotFound) => {}
        Err(err) => return Err(err),
    }

    // Keep analysis retries unresolved; diagnostics narrow unknown fields from unknown, not nil.
    if pass_flow && prefix_type.is_unknown() && cache.phase_is_diagnostics() {
        let Some(var_ref_id) = get_index_expr_var_ref_id(db, cache, &index_expr) else {
            return Ok(LuaType::Unknown);
        };
        return match run_fallback_narrow_raw(db, cache, index_expr, &var_ref_id, LuaType::Unknown) {
            Err(InferFailReason::FieldNotFound) => Ok(LuaType::Unknown),
            narrowed => narrowed,
        };
    }

    // Narrowing from a nil origin assumes no writer declares the field, which
    // only holds once none can add it any more.
    if pass_flow
        && index_expr_has_flow_node(db, cache, &index_expr)
        && let Some(var_ref_id) = get_index_expr_var_ref_id(db, cache, &index_expr)
        && var_ref_can_be_narrowed(db, &cache.get_file_id(), &var_ref_id)
        && db.stage_rule_holds(crate::db_index::derivation::StageRule::FloorUnsettled)
    {
        match infer_member_type_fallback_pass_flow(db, cache, index_expr, var_ref_id) {
            // A guard on the path leaves the missing member unknown rather than nil, and a
            // floor must not read it as the nil it proved absent.
            Ok(member_type) if member_type.is_unknown() => {
                if crate::semantic::infer::floors_unsettled(db, cache) {
                    return Ok(member_type);
                }
            }
            Ok(member_type) => return Ok(member_type),
            Err(InferFailReason::FieldNotFound) | Err(InferFailReason::None) => {}
            Err(err) => return Err(err),
        }
    }

    // Analysis reads a fact that has not landed as unknown, and nothing is
    // known about an unknown value's fields, including their absence.
    if prefix_is_unresolved_param
        || (prefix_type.is_unknown() && crate::semantic::infer::floors_unsettled(db, cache))
    {
        return Ok(LuaType::Unknown);
    }

    Err(reason)
}

fn is_unresolved_param_decl(db: &DbIndex, decl_id: LuaDeclId) -> bool {
    db.get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.is_param())
}

fn infer_index_result_pass_flow(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexExpr,
    member_type: LuaType,
    prefix_type: &LuaType,
) -> InferResult {
    let flow_type = infer_member_type_pass_flow(db, cache, &index_expr, member_type.clone())?;
    if flow_type == member_type || flow_type.is_nil() {
        return Ok(flow_type);
    }
    let key = index_expr
        .get_index_key()
        .and_then(|index_key| LuaMemberKey::from_index_key(db, cache, &index_key).ok());
    let position = index_expr.get_position();
    if let Some(key) = key
        && let Some(installed) =
            installed_field_type(db, cache, prefix_type, &key, position, false, false)?
    {
        let legacy_guarantees_present = installed.slot_absent_without_runtime
            && if key.get_name().is_some() {
                legacy_field_guarantees_present_for_prefix(
                    db,
                    cache,
                    prefix_type,
                    &key,
                    position,
                    false,
                    &flow_type,
                )
            } else {
                member_owner_for_prefix(prefix_type).is_some_and(|owner| {
                    legacy_member_guarantees_present_for_owner(
                        db,
                        cache,
                        cache.get_file_id(),
                        &owner,
                        &key,
                        position,
                        None,
                        &flow_type,
                    )
                })
            };
        // The optional arm here models not having written the slot at all.
        // A concrete value proved by the current expression's flow defeats
        // that absence; any nil coming from an actual installed RHS remains.
        let flow_proves_present = installed.slot_absent_without_runtime
            && member_type.is_nullable()
            && match &flow_type {
                LuaType::Ref(id) | LuaType::Def(id) => db
                    .get_type_index()
                    .get_type_decl(id)
                    .is_some_and(|decl| !decl.is_alias()),
                LuaType::Instance(instance) => {
                    matches!(instance.get_base(), LuaType::TableConst(_))
                }
                LuaType::TableConst(_) => true,
                _ => false,
            };
        let installed_type = if legacy_guarantees_present || flow_proves_present {
            installed.base_typ
        } else {
            installed.typ
        };
        // Legacy assignments and installed evidence both contribute values.
        // Seed the walk with the installed alternatives so guards can narrow
        // both sources instead of restoring an excluded value afterwards.
        return infer_member_type_pass_flow_inner(
            db,
            cache,
            &index_expr,
            TypeOps::Union.apply(db, &flow_type, &installed_type),
            FlowOrigin::WithInstalledAlternatives,
        );
    }
    Ok(flow_type)
}

fn infer_member_type_pass_flow(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
    member_type: LuaType,
) -> InferResult {
    infer_member_type_pass_flow_inner(db, cache, index_expr, member_type, FlowOrigin::Real)
}

fn infer_member_type_pass_flow_inner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
    member_type: LuaType,
    origin: FlowOrigin,
) -> InferResult {
    if !index_expr_has_flow_node(db, cache, index_expr) {
        return Ok(member_type);
    }

    let Some(var_ref_id) = get_index_expr_var_ref_id(db, cache, index_expr) else {
        return Ok(member_type.clone());
    };

    // The origin is this expression's member type: a walk of the same path
    // from elsewhere starts from its own.
    let can_narrow = var_ref_can_be_narrowed(db, &cache.get_file_id(), &var_ref_id);
    let previous_flow_cache = if can_narrow {
        cache.key_flow_cache(&var_ref_id, &member_type)
    } else {
        None
    };
    let previous_origin = cache
        .replace_index_ref_origin_type_cache(&var_ref_id, CacheEntry::Cache(member_type.clone()));
    let result = if can_narrow && origin == FlowOrigin::WithInstalledAlternatives {
        crate::semantic::infer::narrow::infer_expr_narrow_type_with_flow_origin(
            db,
            cache,
            LuaExpr::IndexExpr(index_expr.clone()),
            var_ref_id.clone(),
            origin,
        )
    } else if can_narrow {
        infer_expr_narrow_type(
            db,
            cache,
            LuaExpr::IndexExpr(index_expr.clone()),
            var_ref_id.clone(),
        )
    } else {
        get_var_ref_type(db, cache, &var_ref_id)
    };
    cache.restore_index_ref_origin_type_cache(&var_ref_id, previous_origin);
    if can_narrow {
        cache.unkey_flow_cache(&var_ref_id, member_type.clone(), previous_flow_cache);
    }
    match &result {
        Err(InferFailReason::None) => Ok(member_type.clone()),
        _ => result,
    }
}

fn infer_member_type_fallback_pass_flow(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexExpr,
    var_ref_id: VarRefId,
) -> InferResult {
    let Some(flow_id) = db
        .get_flow_index()
        .get_flow_tree(&cache.get_file_id())
        .and_then(|flow_tree| flow_tree.get_flow_id(index_expr.get_syntax_id()))
    else {
        return Err(InferFailReason::FieldNotFound);
    };
    let query_realm = db
        .get_gmod_infer_index()
        .get_realm_at_offset(&cache.get_file_id(), index_expr.get_position());

    if let Some(counterfactual_entry) = cache
        .get_flow_cache_with_origin(
            &var_ref_id,
            flow_id,
            query_realm,
            FlowOrigin::NilCounterfactual,
        )
        .cloned()
    {
        return finalize_fallback_result(cache_entry_to_infer_result(&counterfactual_entry));
    }

    let result = run_fallback_narrow_raw(db, cache, index_expr, &var_ref_id, LuaType::Nil);
    if let Some(entry) = infer_result_to_cache_entry(cache, &result) {
        cache.set_flow_cache_with_origin(
            &var_ref_id,
            flow_id,
            query_realm,
            FlowOrigin::NilCounterfactual,
            entry,
        );
    }

    finalize_fallback_result(result)
}

fn run_fallback_narrow_raw(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexExpr,
    var_ref_id: &VarRefId,
    origin_type: LuaType,
) -> InferResult {
    let previous_origin =
        cache.replace_index_ref_origin_type_cache(var_ref_id, CacheEntry::Cache(origin_type));
    let can_narrow = var_ref_can_be_narrowed(db, &cache.get_file_id(), var_ref_id);
    let result = if can_narrow {
        let previous_flow_cache = cache.take_flow_cache_for_var_ref(var_ref_id);
        let result = infer_expr_narrow_type_with_flow_origin(
            db,
            cache,
            LuaExpr::IndexExpr(index_expr),
            var_ref_id.clone(),
            FlowOrigin::Real,
        );
        cache.restore_flow_cache_for_var_ref(var_ref_id, previous_flow_cache);
        result
    } else {
        get_var_ref_type(db, cache, var_ref_id)
    };
    cache.restore_index_ref_origin_type_cache(var_ref_id, previous_origin);
    result
}

fn cache_entry_to_infer_result(entry: &CacheEntry<Arc<LuaType>>) -> InferResult {
    match entry {
        CacheEntry::Cache(ty) => Ok(ty.as_ref().clone()),
        CacheEntry::Error(reason) => Err(InferFailReason::clone(reason)),
        CacheEntry::Ready => Err(InferFailReason::None),
    }
}

fn infer_result_to_cache_entry(
    cache: &LuaInferCache,
    result: &InferResult,
) -> Option<CacheEntry<Arc<LuaType>>> {
    match result {
        Ok(ty) => Some(CacheEntry::Cache(Arc::new(ty.clone()))),
        Err(InferFailReason::RecursiveInfer) => None,
        Err(reason) => {
            let should_cache = match reason {
                InferFailReason::UnResolveDeclType(_) => {
                    cache.get_config().analysis_phase.is_diagnostics()
                }
                _ => true,
            };

            should_cache.then(|| CacheEntry::error(reason.clone()))
        }
    }
}

fn finalize_fallback_result(result: InferResult) -> InferResult {
    match result {
        Ok(member_type) if !member_type.is_nil() => Ok(member_type),
        Ok(_) | Err(InferFailReason::None) => Err(InferFailReason::FieldNotFound),
        Err(err) => Err(err),
    }
}

fn index_expr_has_flow_node(
    db: &DbIndex,
    cache: &LuaInferCache,
    index_expr: &LuaIndexExpr,
) -> bool {
    db.get_flow_index()
        .get_flow_tree(&cache.get_file_id())
        .is_some_and(|flow_tree| flow_tree.get_flow_id(index_expr.get_syntax_id()).is_some())
}

pub(crate) type AccessPaths = rustc_hash::FxHashMap<
    (crate::FileId, glua_parser::LuaSyntaxId),
    Option<internment::ArcIntern<smol_str::SmolStr>>,
>;

struct KeptAccessPaths {
    paths: AccessPaths,
    snapshot: Option<Arc<AccessPaths>>,
}

thread_local! {
    static ACCESS_PATHS: std::cell::RefCell<Option<KeptAccessPaths>> = const { std::cell::RefCell::new(None) };
}

pub(crate) fn keep_access_paths(paths: AccessPaths) {
    ACCESS_PATHS.with(|kept| {
        *kept.borrow_mut() = Some(KeptAccessPaths {
            paths,
            snapshot: None,
        });
    });
}

pub(crate) fn stop_keeping_access_paths() -> AccessPaths {
    ACCESS_PATHS
        .with(|kept| kept.borrow_mut().take())
        .map(|kept| kept.paths)
        .unwrap_or_default()
}

pub(crate) fn take_access_path_snapshot() -> Option<Arc<AccessPaths>> {
    ACCESS_PATHS.with(|kept| {
        kept.borrow_mut().take().map(|kept| {
            debug_assert!(kept.snapshot.is_none());
            Arc::new(kept.paths)
        })
    })
}

pub(crate) fn restore_access_path_snapshot(
    snapshot: Option<Arc<AccessPaths>>,
    additions: impl IntoIterator<Item = AccessPaths>,
) {
    if let Some(snapshot) = snapshot {
        let mut paths = Arc::try_unwrap(snapshot).expect("finished access-path workers");
        for additions in additions {
            paths.extend(additions);
        }
        keep_access_paths(paths);
    }
}

struct AccessPathScope {
    previous: Option<Option<KeptAccessPaths>>,
}

impl AccessPathScope {
    fn new(snapshot: Option<&Arc<AccessPaths>>) -> Self {
        let scoped = snapshot.map(|snapshot| KeptAccessPaths {
            paths: AccessPaths::default(),
            snapshot: Some(Arc::clone(snapshot)),
        });
        let previous = ACCESS_PATHS.with(|kept| kept.replace(scoped));
        Self {
            previous: Some(previous),
        }
    }

    fn finish(mut self) -> AccessPaths {
        ACCESS_PATHS
            .with(|kept| kept.replace(self.previous.take().flatten()))
            .map(|kept| kept.paths)
            .unwrap_or_default()
    }
}

impl Drop for AccessPathScope {
    fn drop(&mut self) {
        if let Some(previous) = self.previous.take() {
            ACCESS_PATHS.with(|kept| *kept.borrow_mut() = previous);
        }
    }
}

pub(crate) fn with_access_paths<T>(
    snapshot: Option<&Arc<AccessPaths>>,
    compute: impl FnOnce() -> T,
) -> (T, AccessPaths) {
    let scope = AccessPathScope::new(snapshot);
    let value = compute();
    (value, scope.finish())
}

fn interned_access_path(
    file_id: crate::FileId,
    syntax_id: glua_parser::LuaSyntaxId,
    index_expr: &LuaIndexExpr,
) -> Option<internment::ArcIntern<smol_str::SmolStr>> {
    let build = || {
        index_expr
            .get_access_path()
            .map(|path| intern_smol_str(&path))
    };
    ACCESS_PATHS.with(|paths| match paths.borrow_mut().as_mut() {
        Some(kept) => {
            let key = (file_id, syntax_id);
            if let Some(path) = kept.snapshot.as_ref().and_then(|paths| paths.get(&key)) {
                return path.clone();
            }
            kept.paths.entry(key).or_insert_with(build).clone()
        }
        None => build(),
    })
}

pub fn get_index_expr_var_ref_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
) -> Option<VarRefId> {
    let syntax_id = index_expr.get_syntax_id();
    if let Some(var_ref_id) =
        cache.tracked_get(|cache| &mut cache.expr_var_ref_id_cache, &syntax_id)
    {
        return var_ref_id;
    }

    let frame = crate::db_index::derivation::open_frame();
    let var_ref_id = index_expr_var_ref_id_uncached(db, cache, index_expr);
    cache.insert_expr_var_ref(syntax_id, var_ref_id.clone(), frame);
    var_ref_id
}

fn index_expr_var_ref_id_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexExpr,
) -> Option<VarRefId> {
    let syntax_id = index_expr.get_syntax_id();
    // Resolve the prefix first: it is usually cached, while the access path
    // below allocates a string and hits the global interner.
    let mut prefix_expr = index_expr.get_prefix_expr()?;
    while let LuaExpr::IndexExpr(nested) = prefix_expr {
        prefix_expr = nested.get_prefix_expr()?;
    }

    if let LuaExpr::CallExpr(call) = &prefix_expr {
        let VarRefId::IndexRef(root, _) =
            crate::get_var_expr_var_ref_id(db, cache, LuaExpr::CallExpr(call.clone()))?
        else {
            return None;
        };
        let path = super::narrow::getter_access_path(&LuaExpr::IndexExpr(index_expr.clone()))?;
        let path = intern_smol_str(&path);
        return Some(match root {
            VarRefRootId::Decl(decl_id) => decl_rooted_index_ref(db, decl_id, path),
            root => VarRefId::IndexRef(root, path),
        });
    }

    if let LuaExpr::NameExpr(name_expr) = prefix_expr {
        let access_path = interned_access_path(cache.get_file_id(), syntax_id, index_expr)?;
        return match get_name_expr_var_ref_id(db, cache, &name_expr) {
            Some(VarRefId::SelfRef(self_ref_id)) => Some(VarRefId::IndexRef(
                VarRefRootId::SelfRef(self_ref_id),
                access_path,
            )),
            Some(VarRefId::VarRef(decl_id)) => {
                Some(decl_rooted_index_ref(db, decl_id, access_path))
            }
            // Analysis reads nothing off a global no file declares.
            Some(VarRefId::GlobalName(name, position)) if cache.phase_is_diagnostics() => Some(
                VarRefId::IndexRef(VarRefRootId::Global(name, position), access_path),
            ),
            _ => None,
        };
    }

    None
}

/// The narrowing reference for `path` read from the binding `decl_id`, keyed by
/// the binding it aliases, if any.
pub(crate) fn decl_rooted_index_ref(
    db: &DbIndex,
    decl_id: crate::LuaDeclId,
    path: internment::ArcIntern<smol_str::SmolStr>,
) -> VarRefId {
    let root_decl_id = super::narrow::narrowing_root_decl(db, decl_id);
    let path = db
        .get_decl_index()
        .get_decl(&root_decl_id)
        .and_then(|root_decl| super::narrow::respell_path_root(&path, root_decl.get_name()))
        .map(|respelled| intern_smol_str(&respelled))
        .unwrap_or(path);
    VarRefId::IndexRef(VarRefRootId::Decl(root_decl_id), path)
}

pub fn infer_member_by_member_key(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let query = (index_expr.get_syntax_id(), prefix_type.clone());
    let local_context = cache.member_query_local_context();
    let query = match local_context {
        Some((realm, gates)) => {
            let local_query = (query, realm, gates);
            if let Some(value) = cache.member_query_local_cache.get(&local_query) {
                crate::db_index::derivation::taint();
                return value.clone();
            }
            local_query.0
        }
        None => query,
    };
    if cache.member_query_in_progress.contains(&query) {
        return infer_member_query_uncached(db, cache, prefix_type, index_expr);
    }
    cache.watch_reuse();
    if let Some(value) = cache.tracked_get(|cache| &mut cache.member_query_cache, &query) {
        cache.check_reuse(&query, &value, |fresh| {
            Some(infer_member_query_uncached(
                db,
                fresh,
                prefix_type,
                index_expr.clone(),
            ))
        });
        return value;
    }
    let nested_context = if local_context.is_none() {
        cache.member_query_nested_context()
    } else {
        None
    };
    cache.member_query_in_progress.push(query);
    let recursion_cuts = cache.recursion_cuts();
    let frame = crate::db_index::derivation::open_frame();
    let result = infer_member_query_uncached(db, cache, prefix_type, index_expr);
    let query = cache
        .member_query_in_progress
        .pop()
        .expect("member query in progress");
    let provenance = cache.close_frame(frame);
    if matches!(result, Err(InferFailReason::RecursiveInfer)) {
        return result;
    }
    let local_context = local_context
        .or_else(|| nested_context.filter(|_| cache.recursion_cuts() == recursion_cuts));
    if let Some((realm, gates)) = local_context {
        cache
            .member_query_local_cache
            .insert((query.clone(), realm, gates), result.clone());
    }
    if provenance.is_ok() {
        cache
            .member_query_cache
            .insert(query, result.clone(), provenance);
    }
    result
}

fn infer_member_query_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let mut table_member_lookup_guard = TableMemberLookupGuard {
        inherited: index_expr
            .get_prefix_expr()
            .is_some_and(|prefix| holds_base_class_table(db, cache.get_file_id(), &prefix)),
        ..Default::default()
    };
    let member_type = infer_member_by_member_key_with_table_guard(
        db,
        cache,
        prefix_type,
        index_expr,
        &InferGuard::new(),
        &mut table_member_lookup_guard,
    )?;
    Ok(substitute_member_self_type(db, member_type, prefix_type))
}

fn infer_member_by_member_key_with_table_guard(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    match &prefix_type {
        LuaType::Table => infer_plain_table_member(db, cache, index_expr),
        LuaType::Any => Ok(LuaType::Any),
        LuaType::Unknown => Err(InferFailReason::FieldNotFound),
        LuaType::Nil => Ok(LuaType::Never),
        LuaType::TableConst(id) => infer_table_member(
            db,
            cache,
            id.clone(),
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::String
        | LuaType::Io
        | LuaType::StringConst(_)
        | LuaType::DocStringConst(_)
        | LuaType::Language(_) => {
            if db.get_emmyrc().gmod.enabled {
                if let Some(index_key) = index_expr.get_index_key() {
                    let is_numeric = match &index_key {
                        LuaIndexKey::Integer(_) | LuaIndexKey::Idx(_) => true,
                        LuaIndexKey::Expr(expr) => infer_expr(db, cache, expr.clone())
                            .map(|t| t.is_number())
                            .unwrap_or(false),
                        _ => false,
                    };
                    if is_numeric {
                        return Ok(LuaType::String);
                    }
                }
            }
            let decl_id = get_buildin_type_map_type_id(prefix_type).ok_or(InferFailReason::None)?;
            infer_custom_type_member(
                db,
                cache,
                decl_id,
                false,
                index_expr,
                infer_guard,
                table_member_lookup_guard,
            )
        }
        LuaType::Ref(decl_id) => infer_custom_type_member(
            db,
            cache,
            decl_id.clone(),
            true,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::Def(decl_id) => infer_custom_type_member(
            db,
            cache,
            decl_id.clone(),
            false,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::Tuple(tuple_type) => infer_tuple_member(db, cache, tuple_type, index_expr),
        LuaType::Object(object_type) => infer_object_member(db, cache, object_type, index_expr),
        LuaType::Union(union_type) => infer_union_member(
            db,
            cache,
            union_type,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::MergedTable(merged_table) => infer_merged_table_member(
            db,
            cache,
            merged_table,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::MultiLineUnion(multi_union) => {
            let union_type = multi_union.to_union();
            if let LuaType::Union(union_type) = union_type {
                infer_union_member(
                    db,
                    cache,
                    &union_type,
                    index_expr,
                    infer_guard,
                    table_member_lookup_guard,
                )
            } else {
                Err(InferFailReason::FieldNotFound)
            }
        }
        LuaType::Intersection(intersection_type) => infer_intersection_member(
            db,
            cache,
            intersection_type,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::Generic(generic_type) => infer_generic_member(
            db,
            cache,
            generic_type,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::Global => infer_global_field_member(db, cache, index_expr),
        LuaType::Instance(inst) => infer_instance_member(
            db,
            cache,
            inst,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::Namespace(ns) => infer_namespace_member(db, cache, ns, index_expr),
        LuaType::Array(array_type) => infer_array_member(db, cache, array_type, index_expr),
        LuaType::TplRef(tpl) => infer_tpl_ref_member(
            db,
            cache,
            tpl,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        LuaType::ModuleRef(file_id) => {
            let module_info = db.get_module_index().get_module(*file_id);
            if let Some(module_info) = module_info {
                if let Some(export_type) = &module_info.export_type {
                    if export_type.is_module_ref() {
                        return Err(InferFailReason::RecursiveInfer);
                    }

                    return infer_member_by_member_key_with_table_guard(
                        db,
                        cache,
                        export_type,
                        index_expr,
                        infer_guard,
                        table_member_lookup_guard,
                    );
                } else {
                    return Err(InferFailReason::UnResolveModuleExport(*file_id));
                }
            }

            Err(InferFailReason::FieldNotFound)
        }
        LuaType::TableOf(inner) => infer_member_by_member_key_with_table_guard(
            db,
            cache,
            inner,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        ),
        _ => Err(InferFailReason::FieldNotFound),
    }
}

/// The table's own member for `key` visible at `site`, resolved. `None` when
/// no writer is visible.
fn exact_member_type(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    caller_file_id: FileId,
    site: &CallerSite,
    source_min_position: Option<&InFiled<TextSize>>,
) -> Option<InferResult> {
    let item = db.get_member_index().get_member_item(owner, key)?;
    let mut member_ids = item.visible_member_ids_at_site(db, site);
    if let Some(source_min_position) = source_min_position {
        // Definition sites share a global-path bucket; a fresh table cannot
        // inherit members written to an earlier same-file table generation.
        member_ids.retain(|member_id| {
            source_survives_table_generation_cutoff(
                db,
                member_id.file_id,
                member_id.get_position(),
                source_min_position,
            )
        });
    }
    if matches!(key, LuaMemberKey::ExprType(_))
        && !member_ids
            .iter()
            .any(|member_id| member_id.file_id == caller_file_id)
    {
        return None;
    }
    let item = match member_ids.as_slice() {
        [] => return None,
        [member_id] => LuaMemberIndexItem::One(*member_id),
        _ => LuaMemberIndexItem::Many(member_ids.into_boxed_slice()),
    };
    Some(item.resolve_type(db))
}

type ExactMemberMemoKey = (
    InFiled<TextRange>,
    LuaMemberKey,
    FileId,
    Option<InFiled<TextSize>>,
);

fn exact_member_memo_get(
    cache: &mut LuaInferCache,
    key: &ExactMemberMemoKey,
    realm: GmodRealm,
    position: TextSize,
) -> Option<LuaType> {
    let mut full_key = (key.clone(), MemberReadSite::Realm(realm));
    if let Some(cached) = cache.tracked_get(|c| &mut c.exact_table_member_cache, &full_key) {
        return Some(cached);
    }
    full_key.1 = MemberReadSite::At(position);
    cache.tracked_get(|c| &mut c.exact_table_member_cache, &full_key)
}

/// Stores a read that never took the offset for the whole realm, any other
/// for its offset alone.
fn exact_member_memo_insert(
    cache: &mut LuaInferCache,
    key: ExactMemberMemoKey,
    site: &CallerSite,
    realm: GmodRealm,
    position: TextSize,
    member_type: LuaType,
    frame: Option<derivation::OpenFrame>,
) {
    let shared = if site.position_read() {
        MemberReadSite::At(position)
    } else {
        MemberReadSite::Realm(realm)
    };
    cache.tracked_insert(
        |c| &mut c.exact_table_member_cache,
        (key, shared),
        member_type,
        frame,
    );
}

fn infer_table_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    inst: InFiled<TextRange>,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let has_metatable = db.get_metatable_index().get(&inst).is_some();
    let context = has_metatable.then(|| table_member_lookup_guard.member_context(&inst));
    if let Some(context) = context.as_ref() {
        if !table_member_lookup_guard.tables.contains(&inst)
            && !shared_reads_off()
            && let Some(result) =
                table_member_lookup_guard.replay_settled_answer(context, infer_guard)
        {
            table_member_lookup_guard.note_result(&result);
            return result;
        }
    }
    table_member_lookup_guard.open_table_walk();
    if !table_member_lookup_guard.insert(inst.clone()) {
        table_member_lookup_guard.table_walks.pop();
        return Err(InferFailReason::FieldNotFound);
    }

    let prev_saw_cycle = std::mem::replace(&mut table_member_lookup_guard.saw_cycle, false);
    let mut result = infer_table_member_owner(
        db,
        cache,
        inst.clone(),
        index_expr.clone(),
        table_member_lookup_guard,
    );
    if let Ok(own) = &result
        && has_metatable
        && let Some(index_key) = index_expr.get_index_key()
    {
        let defined_later = own_member_defined_later(
            db,
            cache,
            &LuaMemberOwner::Element(inst.clone()),
            &index_expr,
            table_member_lookup_guard,
        );
        if (defined_later || reads_through(db, cache, &index_key, own))
            && let Ok(fallback) = infer_table_metatable_member(
                db,
                cache,
                &inst,
                index_expr,
                &index_key,
                table_member_lookup_guard,
            )
        {
            result = Ok(if defined_later {
                fallback
            } else {
                read_through_to(db, own, &fallback)
            });
        }
    }
    let saw_recursive_class = table_member_lookup_guard.saw_cycle;
    table_member_lookup_guard.saw_cycle = prev_saw_cycle || saw_recursive_class;
    let walk = table_member_lookup_guard
        .table_walks
        .pop()
        .expect("table member walk");
    table_member_lookup_guard.note_result(&result);
    if let Some(context) = context {
        table_member_lookup_guard.settle_table_answer(
            context,
            walk,
            result.clone(),
            saw_recursive_class,
        );
    }
    table_member_lookup_guard.remove(&inst);
    result
}

/// Whether a nullable own member still reads through the metatable: the own
/// value may be absent, so the fallback is part of the answer. A dynamic key
/// never names this member, so it does not read through.
fn reads_through(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    key: &LuaIndexKey,
    own: &LuaType,
) -> bool {
    own.is_nullable() && (own.is_nil() || !LuaMemberKey::index_key_is_dynamic(db, cache, key))
}

fn read_through_to(db: &DbIndex, own: &LuaType, fallback: &LuaType) -> LuaType {
    if fallback.is_nil() {
        return own.clone();
    }
    // A nil own value reaches every possible value of the fallback,
    // including nil. Keep its non-nil alternatives as well as our own.
    let present = TypeOps::Remove.apply(db, own, &LuaType::Nil);
    let result = TypeOps::Union.apply(db, &present, fallback);
    // This is a runtime fallback on nil, not on GLua's truthy NULL. A broad
    // fallback cannot disprove a NULL value that either side actually knows.
    if (result.is_any()
        || matches!(&result, LuaType::Union(union)
            if matches!(union.as_ref(), LuaUnionType::Nullable(ty) if ty.is_any())))
        && (super::narrow::contains_gmod_null_type(db, own)
            || super::narrow::contains_gmod_null_type(db, fallback))
    {
        return LuaType::from_vec_structural(vec![result, super::narrow::gmod_null_type()]);
    }
    result
}

#[cfg(test)]
#[test]
fn exact_access_safety_read_through_does_not_absorb_gmod_null() {
    use crate::{Emmyrc, VirtualWorkspace, semantic::infer::narrow::gmod_null_type};

    let mut ws = VirtualWorkspace::new();
    let mut config = Emmyrc::default();
    config.gmod.enabled = true;
    ws.update_emmyrc(config);
    let db = ws.analysis.compilation.get_db();

    let explicit = LuaType::from_vec_structural(vec![gmod_null_type(), LuaType::Nil]);
    let actual = read_through_to(db, &explicit, &LuaType::Any);
    assert!(super::narrow::contains_gmod_null_type(db, &actual));
    assert_eq!(
        read_through_to(db, &LuaType::Nil, &LuaType::Any),
        LuaType::Any
    );
    assert_eq!(
        read_through_to(db, &LuaType::Nil, &LuaType::Nil),
        LuaType::Nil
    );
}

fn join_installed_field_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    key: &LuaMemberKey,
    access_position: TextSize,
    member_type: LuaType,
) -> InferResult {
    join_installed_field_type_as(
        db,
        cache,
        prefix_type,
        key,
        access_position,
        false,
        member_type,
    )
}

/// Whether the table literal `owner` stands for is the only writer of `key`.
fn written_only_in_literal(db: &DbIndex, owner: &LuaMemberOwner, key: &LuaMemberKey) -> bool {
    db.get_member_index()
        .get_member_item(owner, key)
        .is_some_and(|item| {
            item.get_member_ids()
                .iter()
                .all(|id| glua_parser::LuaTableField::can_cast(id.get_syntax_id().get_kind()))
        })
}

/// Whether the call that `table`, a literal, is written in sets `key` on it.
fn replaced_by_enclosing_call(
    db: &DbIndex,
    table: &InFiled<TextRange>,
    key: &LuaMemberKey,
) -> bool {
    let owner = crate::DynamicFieldOwner::Table(table.clone());
    key.get_name().is_some_and(|name| {
        db.has_installed_binding(&owner, name)
            && db
                .dynamic_field_index_for_field(&owner, name, false)
                .installed_bindings_for_slot(&owner, name)
                .iter()
                .any(|(site, binding)| {
                    !binding.conditional
                        && !binding.deferred
                        && !binding.fallback
                        && site.file_id == table.file_id
                        && site.value.contains_range(table.value)
                })
            && written_only_in_literal(db, &LuaMemberOwner::Element(table.clone()), key)
    })
}

/// `index_expr`'s member on the tables that fill `prefix_type`'s missing fields.
fn infer_filling_table_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    index_expr: &LuaIndexMemberExpr,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    if let Some(result) = table_member_lookup_guard.filled.get(prefix_type) {
        return result.clone();
    }
    let fillings = filling_tables(db, cache, prefix_type, Some(index_expr.get_position()));
    if fillings.is_empty() {
        return Err(InferFailReason::FieldNotFound);
    }
    let outermost = table_member_lookup_guard.filled.is_empty();
    table_member_lookup_guard
        .filled
        .insert(prefix_type.clone(), Err(InferFailReason::FieldNotFound));
    let instance = table_member_lookup_guard.instance.take();
    let inherited = std::mem::take(&mut table_member_lookup_guard.inherited);
    let result =
        filled_field_type(
            db,
            fillings,
            |filling| match infer_member_by_member_key_with_table_guard(
                db,
                cache,
                filling,
                index_expr.clone(),
                &InferGuard::new(),
                table_member_lookup_guard,
            ) {
                Ok(typ) => Ok(Some(typ)),
                Err(InferFailReason::FieldNotFound) => Ok(None),
                Err(reason) => Err(reason),
            },
        )
        .and_then(|filled| filled.ok_or(InferFailReason::FieldNotFound));
    table_member_lookup_guard.instance = instance;
    table_member_lookup_guard.inherited = inherited;
    if outermost {
        table_member_lookup_guard.filled.clear();
    } else {
        table_member_lookup_guard
            .filled
            .insert(prefix_type.clone(), result.clone());
    }
    result
}

/// `own`, the type of the member `key` that `table` holds itself, with what the
/// tables that fill it give where that may be nil.
fn own_or_filled_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    table: &InFiled<TextRange>,
    key: &LuaMemberKey,
    index_expr: &LuaIndexMemberExpr,
    own: LuaType,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> LuaType {
    if !own.is_nullable()
        || !written_only_in_literal(db, &LuaMemberOwner::Element(table.clone()), key)
    {
        return own;
    }
    let prefix_type = table_member_lookup_guard.dynamic_field_prefix(table);
    match infer_filling_table_member(
        db,
        cache,
        &prefix_type,
        index_expr,
        table_member_lookup_guard,
    ) {
        Ok(filled) => read_through_to(db, &own, &filled),
        Err(_) => own,
    }
}

fn join_installed_field_type_as(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    key: &LuaMemberKey,
    access_position: TextSize,
    inherited: bool,
    member_type: LuaType,
) -> InferResult {
    let gmod = &db.get_file_emmyrc(cache.get_file_id()).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return Ok(member_type);
    }
    let Some(installed) = installed_field_type(
        db,
        cache,
        prefix_type,
        key,
        access_position,
        inherited,
        false,
    )?
    else {
        return Ok(member_type);
    };
    if let LuaType::TableConst(table) = prefix_type
        && replaced_by_enclosing_call(db, table, key)
    {
        return Ok(installed.typ);
    }
    let installed_type = if installed.slot_absent_without_runtime
        && legacy_field_guarantees_present_for_prefix(
            db,
            cache,
            prefix_type,
            key,
            access_position,
            inherited,
            &member_type,
        ) {
        installed.base_typ
    } else {
        installed.typ
    };
    if let LuaType::Signature(wrapper) = &installed_type
        && let Some(arity) = forwarded_result_count(db, *wrapper)
    {
        let preserved = |typ: &LuaType| match typ {
            LuaType::Signature(id) => db.get_signature_index().get(id).is_some_and(|sig| {
                sig.overloads().is_empty()
                    && !sig.param_docs.is_empty()
                    && sig.return_docs.len() <= arity
            }),
            LuaType::DocFunction(func) => !matches!(func.get_ret(), LuaType::Variadic(_)),
            _ => false,
        };
        if match &member_type {
            LuaType::Union(arms) => arms.types().all(preserved),
            _ => preserved(&member_type),
        } {
            return Ok(member_type);
        }
    }
    Ok(TypeOps::Union.apply(db, &member_type, &installed_type))
}

fn forwarded_result_count(db: &DbIndex, wrapper: crate::LuaSignatureId) -> Option<usize> {
    use glua_parser::{LuaAssignStat, LuaLocalStat, LuaStat, LuaVarExpr};

    let signature = db.get_signature_index().get(&wrapper)?;
    if !signature.is_vararg
        || signature
            .param_docs
            .values()
            .any(|param| !matches!(param.type_ref, LuaType::Any | LuaType::Unknown))
        || !signature.overloads().is_empty()
    {
        return None;
    }
    let closure = super::infer_name::signature_closure(db, wrapper)?;
    let mut params = closure.get_params_list()?.get_params();
    if !params.next()?.is_dots() || params.next().is_some() {
        return None;
    }
    let assign = closure.get_parent::<LuaAssignStat>()?;
    let (targets, values) = assign.get_var_and_expr_list();
    let ([LuaVarExpr::IndexExpr(target)], [_]) = (targets.as_slice(), values.as_slice()) else {
        return None;
    };
    let capture = LuaLocalStat::cast(assign.syntax().prev_sibling()?)?;
    if capture.get_local_name_list().count() != 1 || capture.get_value_exprs().count() != 1 {
        return None;
    }
    let captured = capture.get_local_name_list().next()?.get_name_token()?;
    let LuaExpr::IndexExpr(source) = capture.get_value_exprs().next()? else {
        return None;
    };
    let slot = |expr: &LuaIndexExpr| {
        let LuaExpr::NameExpr(owner) = expr.get_prefix_expr()? else {
            return None;
        };
        let LuaIndexKey::Expr(LuaExpr::NameExpr(key)) = expr.get_index_key()? else {
            return None;
        };
        Some((owner.get_name_text()?, key.get_name_text()?))
    };
    let (owner, key) = slot(target)?;
    if captured.get_name_text() == owner
        || captured.get_name_text() == key
        || slot(&source)? != (owner, key)
    {
        return None;
    }
    let block = closure.get_block()?;
    let (call, arity) = match block.get_stats().next()? {
        LuaStat::ReturnStat(ret) if ret.get_expr_list().count() == 1 => {
            (ret.get_expr_list().next()?, usize::MAX)
        }
        LuaStat::LocalStat(local) if local.get_value_exprs().count() == 1 => {
            let LuaStat::ReturnStat(ret) = block.get_stats().last()? else {
                return None;
            };
            if block.descendants::<glua_parser::LuaReturnStat>().count() != 1
                || block.descendants::<LuaAssignStat>().next().is_some()
            {
                return None;
            }
            let count = local.get_local_name_list().count();
            if count != ret.get_expr_list().count() {
                return None;
            }
            let file = wrapper.get_file_id();
            for (name, value) in local.get_local_name_list().zip(ret.get_expr_list()) {
                let LuaExpr::NameExpr(value) = value else {
                    return None;
                };
                if db
                    .get_reference_index()
                    .get_var_reference_decl(&file, value.get_range())?
                    != crate::LuaDeclId::new(file, name.get_position())
                {
                    return None;
                }
            }
            (local.get_value_exprs().next()?, count)
        }
        _ => return None,
    };
    let LuaExpr::CallExpr(call) = call else {
        return None;
    };
    let LuaExpr::NameExpr(callee) = call.get_prefix_expr()? else {
        return None;
    };
    let mut args = call.get_args_list()?.get_args();
    if callee.get_name_text()? != captured.get_name_text()
        || !matches!(args.next()?, LuaExpr::LiteralExpr(lit) if matches!(lit.get_literal(), Some(glua_parser::LuaLiteralToken::Dots(_))))
        || args.next().is_some()
    {
        return None;
    }
    Some(arity)
}

struct InstalledFieldTypes {
    typ: LuaType,
    base_typ: LuaType,
    slot_absent_without_runtime: bool,
}

pub(crate) fn member_owner_for_prefix(prefix_type: &LuaType) -> Option<LuaMemberOwner> {
    match prefix_type {
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            Some(LuaMemberOwner::Type(type_id.clone()))
        }
        LuaType::TableConst(range) => Some(LuaMemberOwner::Element(range.clone())),
        LuaType::Instance(instance) => {
            if instance.get_kind() == crate::LuaInstanceKind::Shared {
                member_owner_for_prefix(instance.get_base())
            } else {
                Some(LuaMemberOwner::Element(instance.get_range().clone()))
            }
        }
        _ => None,
    }
}

fn installed_field_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    key: &LuaMemberKey,
    access_position: TextSize,
    inherited: bool,
    synthetic_only: bool,
) -> Result<Option<InstalledFieldTypes>, InferFailReason> {
    let single;
    let expanded;
    let lookup_keys: &[LuaMemberKey] = match key {
        LuaMemberKey::None => return Ok(None),
        LuaMemberKey::Name(name) if crate::installed_string_key_has_sentinel(name.as_str()) => {
            single = LuaMemberKey::name(crate::encode_installed_string_key(name.as_str()));
            std::slice::from_ref(&single)
        }
        LuaMemberKey::Name(_) => std::slice::from_ref(key),
        LuaMemberKey::Integer(value) => {
            single = LuaMemberKey::name(crate::encode_installed_integer_key(*value));
            std::slice::from_ref(&single)
        }
        LuaMemberKey::ExprType(typ) => {
            if matches!(typ.as_ref(), LuaType::Union(arms) if arms.types().all(|arm| matches!(arm, LuaType::IntegerConst(_) | LuaType::DocIntegerConst(_))))
                && let LuaType::TableConst(range) = prefix_type
            {
                let owner = crate::canonical_dynamic_field_owner(
                    db,
                    crate::DynamicFieldOwner::Table(range.clone()),
                );
                if db
                    .dynamic_field_index_for_owner(&owner)
                    .get_fields(&owner)
                    .is_none()
                {
                    return Ok(None);
                }
            }
            let Some(names) = crate::installed_field_names_from_type(typ) else {
                return Ok(None);
            };
            if synthetic_only
                && !names
                    .iter()
                    .all(|name| crate::is_synthetic_installed_field_name(name))
            {
                return Ok(None);
            }
            expanded = names
                .into_iter()
                .map(LuaMemberKey::name)
                .collect::<Vec<_>>();
            &expanded
        }
    };
    let mut installed_types = Vec::new();
    let mut base_types = Vec::new();
    let mut slot_absent_without_runtime = false;
    let mut missing_key = false;
    for lookup_key in lookup_keys {
        let Some(resolution) = resolve_installed_dynamic_field_member_as(
            db,
            cache,
            prefix_type,
            lookup_key,
            Some(access_position),
            inherited,
        )?
        else {
            missing_key = true;
            continue;
        };
        if matches!(
            resolution.typ,
            LuaType::Any | LuaType::Unknown | LuaType::Never
        ) {
            continue;
        }
        slot_absent_without_runtime |= resolution.slot_absent_without_runtime;
        installed_types.push(resolution.typ);
        base_types.push(resolution.base_typ);
    }
    if installed_types.is_empty() {
        return Ok(None);
    }
    if missing_key {
        installed_types.push(LuaType::Nil);
        slot_absent_without_runtime = true;
    }
    Ok(Some(InstalledFieldTypes {
        typ: TypeOps::union_all(db, installed_types),
        base_typ: TypeOps::union_all(db, base_types),
        slot_absent_without_runtime,
    }))
}

fn exact_literal_legacy_member_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    owner: LuaMemberOwner,
    key: &LuaMemberKey,
    access_position: TextSize,
    source_min_position: Option<&InFiled<TextSize>>,
) -> Option<LuaType> {
    db.get_member_index().get_member_item(&owner, key)?;
    infer_owner_raw_member_type_with_realm_cached(
        db,
        cache,
        owner,
        key,
        cache.get_file_id(),
        Some(access_position),
        source_min_position.cloned(),
    )
    .ok()
    .filter(crate::db_index::is_informative_type)
}

fn infer_table_member_owner(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    inst: InFiled<TextRange>,
    index_expr: LuaIndexMemberExpr,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let owner = LuaMemberOwner::Element(inst.clone());
    let member_index = db.get_member_index();
    let owner_is_definition_site = member_index.canonical_owner(owner.clone()) != owner;
    let source_min_position =
        owner_is_definition_site.then(|| InFiled::new(inst.file_id, inst.value.start()));
    let index_key = table_member_lookup_guard
        .resolve_index_key(&index_expr)
        .ok_or(InferFailReason::None)?;
    let key = match table_member_lookup_guard.resolve_member_key_or_unknown(
        db,
        cache,
        &index_expr,
        &index_key,
    ) {
        Ok(key) => key,
        Err(err)
            if is_unknown_dynamic_key_without_table_data(
                db,
                &owner,
                &inst,
                &index_key,
                &err,
                source_min_position.as_ref(),
            ) =>
        {
            if is_dynamic_index_proven_in_range(db, cache, &index_expr, &index_key) {
                // Presence is proven, the element type is not.
                return Ok(LuaType::Unknown);
            }
            return Ok(empty_table_dynamic_access_type(
                db,
                &inst,
                source_min_position.as_ref(),
            ));
        }
        Err(err) => return Err(err),
    };
    if key.get_name().is_none()
        && let Some(installed) = installed_field_type(
            db,
            cache,
            &table_member_lookup_guard.dynamic_field_prefix(&inst),
            &key,
            index_expr.get_position(),
            false,
            true,
        )?
    {
        let position = index_expr.get_position();
        let legacy = exact_literal_legacy_member_type(
            db,
            cache,
            owner.clone(),
            &key,
            position,
            source_min_position.as_ref(),
        );

        let witness = installed.slot_absent_without_runtime
            && legacy.as_ref().is_some_and(|legacy| {
                legacy_member_guarantees_present_for_owner(
                    db,
                    cache,
                    cache.get_file_id(),
                    &owner,
                    &key,
                    position,
                    source_min_position.as_ref(),
                    legacy,
                )
            });
        let installed_type = if witness {
            installed.base_typ
        } else {
            installed.typ
        };
        return Ok(legacy.map_or(installed_type.clone(), |legacy| {
            TypeOps::Union.apply(db, &installed_type, &legacy)
        }));
    }
    if matches!(index_key, LuaIndexKey::Expr(_))
        && member_key_is_unknown_expr(&key)
        && let Some(member_type) = infer_gmod_same_file_expr_key_member_type(
            db,
            cache,
            &owner,
            &key,
            &index_expr,
            cache.get_file_id(),
            index_expr.get_position(),
            source_min_position.as_ref(),
        )?
    {
        let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
        return join_installed_field_type(
            db,
            cache,
            &prefix_type,
            &key,
            index_expr.get_position(),
            member_type,
        );
    }

    // A computed-key write from another file is evidence that the table is a
    // registry, not an answer for this access: the cross-file expression-key
    // handler below is what reads it, and it applies the realm and
    // finite-domain filters that evidence needs. Short-circuiting here would
    // bypass them. Only a same-file write states the value at this branch --
    // which is all this lookup could ever find before one owner per global
    // path brought every file's writes into one bucket.
    let access_position = index_expr.get_position();
    let site = CallerSite::new(cache.get_file_id(), access_position);
    let literal_key = !matches!(key, LuaMemberKey::ExprType(_));
    let mut memo_slot = None;
    if literal_key {
        let site_realm = table_member_lookup_guard.resolve_site_realm(db, &index_expr, &site);
        let memo_key = (
            inst.clone(),
            key.clone(),
            cache.get_file_id(),
            source_min_position.clone(),
        );
        if let Some(member_type) =
            exact_member_memo_get(cache, &memo_key, site_realm, access_position)
        {
            let member_type = own_or_filled_type(
                db,
                cache,
                &inst,
                &key,
                &index_expr,
                member_type,
                table_member_lookup_guard,
            );
            let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
            return join_installed_field_type(
                db,
                cache,
                &prefix_type,
                &key,
                access_position,
                member_type,
            );
        }
        memo_slot = Some((memo_key, site_realm));
    }
    let frame = if literal_key {
        derivation::open_frame()
    } else {
        None
    };
    let exact_type = exact_member_type(
        db,
        &owner,
        &key,
        cache.get_file_id(),
        &site,
        source_min_position.as_ref(),
    );
    if let Some(exact_type) = exact_type {
        let member_type = match exact_type {
            Ok(member_type) => member_type,
            Err(reason) => {
                let _ = cache.close_frame(frame);
                return Err(reason);
            }
        };
        let member_type = if dynamic_numeric_index_key(&key) {
            // When a shaped sequential literal also has computed numeric writes
            // (`t[i] = v`), a read under a computed index reaches either the
            // literal's own elements or the written values, with nil added only
            // when `strict.arrayIndex` is enabled. Non-array tables keep the
            // sparse dynamic-index nullability.
            match resolve_table_const_array_base(
                db,
                cache,
                &owner,
                index_expr.get_position(),
                source_min_position.as_ref(),
            ) {
                Ok(Some(base)) => {
                    let elements = TypeOps::Union.apply(db, &member_type, &base);
                    if db.get_emmyrc().strict.array_index {
                        nullable_if_needed(db, elements)
                    } else {
                        elements
                    }
                }
                Ok(None)
                    if has_definite_numeric_loop_value(
                        db,
                        cache.get_file_id(),
                        &owner,
                        &index_expr,
                        &member_type,
                    ) =>
                {
                    member_type
                }
                Ok(None) => nullable_if_needed(db, member_type),
                Err(reason) => {
                    let _ = cache.close_frame(frame);
                    return Err(reason);
                }
            }
        } else if matches!(&key, LuaMemberKey::ExprType(typ) if matches!(typ.as_ref(), LuaType::String))
            && !constructed_under_the_reads_key(db, cache.get_file_id(), &owner, &key, &index_key)
            && !reads_own_pairs_key(db, cache, &owner, &index_expr)
            && !has_definite_numeric_loop_value(
                db,
                cache.get_file_id(),
                &owner,
                &index_expr,
                &member_type,
            )
        {
            // A write under some string key proves only the keys it wrote.
            nullable_if_needed(db, member_type)
        } else {
            member_type
        };
        // A write through an integer-typed key (`t[i] = v`) may have replaced
        // any element, so an element read by its index sees those values too.
        let member_type = match (&key, crate::db_index::is_informative_type(&member_type)) {
            (LuaMemberKey::Integer(_), true) => match infer_table_dynamic_key_member_type(
                db,
                &owner,
                &key,
                cache.get_file_id(),
                Some(index_expr.get_position()),
                source_min_position.as_ref(),
                true,
            ) {
                Ok(Some(written)) if crate::db_index::is_informative_type(&written) => {
                    let written = TypeOps::Remove.apply(db, &written, &LuaType::Nil);
                    TypeOps::Union.apply(db, &member_type, &written)
                }
                Ok(_) => member_type,
                Err(reason) => {
                    let _ = cache.close_frame(frame);
                    return Err(reason);
                }
            },
            _ => member_type,
        };
        let finite_named_dynamic = is_literal_table_field_access(&index_key)
            && owner_has_finite_named_dynamic_assignment(db, cache.get_file_id(), &owner);
        if let Some((memo_key, site_realm)) = memo_slot
            && !finite_named_dynamic
            && crate::db_index::is_informative_type(&member_type)
        {
            exact_member_memo_insert(
                cache,
                memo_key,
                &site,
                site_realm,
                access_position,
                member_type.clone(),
                frame,
            );
            let member_type = own_or_filled_type(
                db,
                cache,
                &inst,
                &key,
                &index_expr,
                member_type,
                table_member_lookup_guard,
            );
            let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
            return join_installed_field_type(
                db,
                cache,
                &prefix_type,
                &key,
                access_position,
                member_type,
            );
        }
        let _ = cache.close_frame(frame);
        if member_type.is_nil() && written_only_in_literal(db, &owner, &key) {
            let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
            if let Ok(filled) = infer_filling_table_member(
                db,
                cache,
                &prefix_type,
                &index_expr,
                table_member_lookup_guard,
            ) {
                return Ok(filled);
            }
        }
        if finite_named_dynamic
            && let Some(dynamic_field) = resolve_dynamic_field_member(
                db,
                cache,
                &table_member_lookup_guard.dynamic_field_prefix(&inst),
                &key,
                Some(index_expr.get_position()),
            )
            .unwrap_or_default()
            && !dynamic_field.is_fallback
            && (crate::db_index::is_informative_type(&dynamic_field.typ)
                || dynamic_field.installed_present)
        {
            return Ok(dynamic_field.typ);
        }
        if crate::db_index::is_informative_type(&member_type) {
            let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
            return join_installed_field_type(
                db,
                cache,
                &prefix_type,
                &key,
                access_position,
                member_type,
            );
        }

        // A named key written with a value of its own keeps that value; only a
        // cleared slot reads the values the table holds under computed keys.
        if (!literal_key || type_is_nil_placeholder(&member_type))
            && let Some(dynamic_member_type) = infer_table_dynamic_key_member_type(
                db,
                &owner,
                &key,
                cache.get_file_id(),
                Some(index_expr.get_position()),
                source_min_position.as_ref(),
                true,
            )?
            && crate::db_index::is_informative_type(&dynamic_member_type)
        {
            let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
            return join_installed_field_type(
                db,
                cache,
                &prefix_type,
                &key,
                access_position,
                dynamic_member_type,
            );
        }

        let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
        return join_installed_field_type(
            db,
            cache,
            &prefix_type,
            &key,
            access_position,
            member_type,
        );
    }
    let _ = cache.close_frame(frame);

    // Dynamic numeric index (e.g. `t[i]` where `i` is an `integer`) on a shaped
    // sequential literal: no exact `[n]` member matches, so fall back to the
    // unioned array element base. Mirrors the tuple dynamic-index behavior so
    // shaped table-of-table literals keep their per-row element type under a
    // non-constant index.
    if dynamic_numeric_index_key(&key)
        && let Some(base) = resolve_table_const_array_base(
            db,
            cache,
            &owner,
            index_expr.get_position(),
            source_min_position.as_ref(),
        )?
    {
        let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
        return join_installed_field_type(db, cache, &prefix_type, &key, access_position, base);
    }

    if matches!(index_key, LuaIndexKey::Expr(_))
        && let Some(member_type) = infer_gmod_same_file_expr_key_member_type(
            db,
            cache,
            &owner,
            &key,
            &index_expr,
            cache.get_file_id(),
            index_expr.get_position(),
            source_min_position.as_ref(),
        )?
    {
        let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
        return join_installed_field_type(
            db,
            cache,
            &prefix_type,
            &key,
            access_position,
            member_type,
        );
    }

    let gmod = &db.get_file_emmyrc(cache.get_file_id()).gmod;
    if gmod.enabled && gmod.infer_dynamic_fields && is_literal_table_field_access(&index_key) {
        if let Some(dynamic_field) = resolve_dynamic_field_member(
            db,
            cache,
            &table_member_lookup_guard.dynamic_field_prefix(&inst),
            &key,
            Some(index_expr.get_position()),
        )
        .unwrap_or_default()
            && !dynamic_field.is_fallback
            && (crate::db_index::is_informative_type(&dynamic_field.typ)
                || dynamic_field.installed_present)
        {
            return Ok(dynamic_field.typ);
        }

        if table_has_cross_file_matching_expr_key_member(db, &owner, &key, cache.get_file_id()) {
            // Another file fills this table under a computed key, so the value
            // behind a named key is not something the source states -- but that
            // another file writes it is weak evidence the key IS there, never
            // evidence it is absent. Answering `any?` would put a nil on every
            // named read of a registry (`cityrp.item.stored.pot`) that a bare
            // `table` answers as `any` with no nil at all, which is strictly
            // less that we know. Whether a computed key may be missing is
            // decided per access by `table_index_result_may_be_nil`.
            return Ok(LuaType::Any);
        }
    }

    let raw_member_type = infer_owner_raw_member_type_with_realm_cached(
        db,
        cache,
        owner.clone(),
        &key,
        cache.get_file_id(),
        Some(index_expr.get_position()),
        source_min_position.clone(),
    );
    match raw_member_type {
        Ok(typ) => {
            // A named key written with a value of its own keeps that value;
            // only a cleared slot reads the values the table holds under
            // computed keys.
            if !crate::db_index::is_informative_type(&typ)
                && (!literal_key
                    || type_is_nil_placeholder(&typ)
                    || member_index.get_member_item(&owner, &key).is_none())
                && let Some(dynamic_member_type) = infer_table_dynamic_key_member_type(
                    db,
                    &owner,
                    &key,
                    cache.get_file_id(),
                    Some(index_expr.get_position()),
                    source_min_position.as_ref(),
                    true,
                )?
                && crate::db_index::is_informative_type(&dynamic_member_type)
            {
                let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
                return join_installed_field_type(
                    db,
                    cache,
                    &prefix_type,
                    &key,
                    access_position,
                    dynamic_member_type,
                );
            }

            // An uninformative answer is not an answer. Fall back to the same
            // last-resort value evidence the not-found tail uses, so a read of
            // a registry does not lose its nil just because the key-specific
            // lookup resolved to `unknown`.
            if !crate::db_index::is_informative_type(&typ)
                && let Some(member_type) = infer_cross_file_matching_expr_key_member_type(
                    db,
                    &owner,
                    &key,
                    cache.get_file_id(),
                    index_expr.get_position(),
                )?
            {
                let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
                return join_installed_field_type(
                    db,
                    cache,
                    &prefix_type,
                    &key,
                    access_position,
                    nullable_if_needed(db, member_type),
                );
            }

            let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
            join_installed_field_type(db, cache, &prefix_type, &key, access_position, typ)
        }
        Err(InferFailReason::FieldNotFound) => {
            if let Some(dynamic_field) = resolve_dynamic_field_member(
                db,
                cache,
                &table_member_lookup_guard.dynamic_field_prefix(&inst),
                &key,
                Some(index_expr.get_position()),
            )
            .unwrap_or_default()
            {
                if dynamic_field.is_fallback
                    && let Ok(metatable_type) = infer_table_metatable_member(
                        db,
                        cache,
                        &inst,
                        index_expr.clone(),
                        &index_key,
                        table_member_lookup_guard,
                    )
                {
                    return Ok(metatable_type);
                }
                if crate::db_index::is_informative_type(&dynamic_field.typ)
                    || dynamic_field.installed_present
                {
                    return Ok(dynamic_field.typ);
                }

                if let Some(dynamic_member_type) = infer_table_dynamic_key_member_type(
                    db,
                    &owner,
                    &key,
                    cache.get_file_id(),
                    Some(index_expr.get_position()),
                    source_min_position.as_ref(),
                    true,
                )? && crate::db_index::is_informative_type(&dynamic_member_type)
                {
                    return Ok(dynamic_member_type);
                }

                return Ok(dynamic_field.typ);
            }
            let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
            if let Ok(filled) = infer_filling_table_member(
                db,
                cache,
                &prefix_type,
                &index_expr,
                table_member_lookup_guard,
            ) {
                return Ok(filled);
            }
            if let Some(dynamic_member_type) = infer_table_dynamic_key_member_type(
                db,
                &owner,
                &key,
                cache.get_file_id(),
                Some(index_expr.get_position()),
                source_min_position.as_ref(),
                false,
            )? && crate::db_index::is_informative_type(&dynamic_member_type)
            {
                return Ok(dynamic_member_type);
            }

            if let Ok(metatable_type) = infer_table_metatable_member(
                db,
                cache,
                &inst,
                index_expr.clone(),
                &index_key,
                table_member_lookup_guard,
            ) {
                return Ok(metatable_type);
            }

            // Consulted last, after every key-specific source above: a
            // computed write in another file is evidence about the *values* a
            // table holds, never about this key being one of them. So it only
            // answers when nothing better did, and it answers `V?`.
            if let Some(member_type) = infer_cross_file_matching_expr_key_member_type(
                db,
                &owner,
                &key,
                cache.get_file_id(),
                index_expr.get_position(),
            )? {
                return Ok(nullable_if_needed(db, member_type));
            }

            // Ahead of the no-table-data fallback below: a write through the
            // path this element is reached by -- including the wildcard segment
            // a `for _, v in pairs(REG)` write files under -- states the value,
            // and giving up with `any?` while that member exists would be the
            // walk's answer rather than the program's.
            if let Ok(global_path_type) = infer_global_path_member(
                db,
                cache,
                index_expr.clone(),
                Some(key.clone()),
                source_min_position.clone(),
            ) {
                let prefix_type = table_member_lookup_guard.dynamic_field_prefix(&inst);
                return join_installed_field_type(
                    db,
                    cache,
                    &prefix_type,
                    &key,
                    access_position,
                    global_path_type,
                );
            }

            let inserted_by_call =
                is_element_inserted_by_call(db, &owner, &inst, &key, source_min_position.as_ref());
            if inserted_by_call
                || is_dynamic_expr_key_without_table_data(
                    db,
                    &owner,
                    &inst,
                    &key,
                    source_min_position.as_ref(),
                )
            {
                if is_dynamic_index_proven_in_range(db, cache, &index_expr, &index_key) {
                    // Presence is proven, the element type is not.
                    return Ok(LuaType::Unknown);
                }
                // The empty-table hedge is only honest against a sealed
                // member index. Answering `any|nil` while members can still
                // land commits a top-of-band uninformative answer that the
                // member a later file files -- exactly the data this branch
                // calls absent -- can never displace. During the ordered
                // phase this behaves like any other missing member instead:
                // the miss is recorded and the read defers. Unresolve retries
                // it once later members land; the force and diagnostics
                // phases keep the hedge as the final answer.
                if cache.phase_is_ordered() {
                    cache.record_missed_member_read(db, owner, key);
                    return Err(InferFailReason::FieldNotFound);
                }
                if cache.phase_is_force() && !crate::semantic::infer::floors_unsettled(db, cache) {
                    return Err(InferFailReason::FieldNotFound);
                }
                if inserted_by_call {
                    return Ok(LuaType::Unknown);
                }
                return Ok(empty_table_dynamic_access_type(
                    db,
                    &inst,
                    source_min_position.as_ref(),
                ));
            }

            if is_table_const_from_doc_tag(db, &inst) {
                Ok(nullable_any_type())
            } else {
                cache.record_missed_member_read(db, owner, key);
                Err(InferFailReason::FieldNotFound)
            }
        }
        Err(err) => Err(err),
    }
}

fn infer_table_metatable_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    table_range: &InFiled<TextRange>,
    index_expr: LuaIndexMemberExpr,
    index_key: &LuaIndexKey,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let metatable = db
        .get_metatable_index()
        .get(table_range)
        .ok_or(InferFailReason::FieldNotFound)?;

    let meta_owner = crate::semantic::metatable_member_owner(db, metatable);
    let index_member_key = LuaMemberKey::metatable_index();
    // Writers that disagree (one table here, another there) are looked up
    // through each of them, the way the runtime reads whichever one is set.
    match infer_owner_raw_member_type_with_realm_cached(
        db,
        cache,
        meta_owner.clone(),
        &index_member_key,
        cache.get_file_id(),
        Some(index_expr.get_position()),
        None,
    ) {
        Ok(index_type) => {
            let index_type =
                match super::infer_call::classify_metatable_index_candidate(&index_type) {
                    super::infer_call::MetatableIndexCandidate::Supported(index_type) => index_type,
                    super::infer_call::MetatableIndexCandidate::Unsupported => index_type,
                };
            let table_ty = LuaType::TableConst(table_range.clone());
            if let Some(typ) = function_index::infer_function_index_member(
                db,
                Some(&table_ty),
                &index_type,
                index_key,
            ) {
                return Ok(typ);
            }
            if !metatable_index_type_points_to_table(&index_type, table_range)
                && let Ok(typ) = infer_member_by_member_key_with_table_guard(
                    db,
                    cache,
                    &index_type,
                    index_expr.clone(),
                    &InferGuard::new(),
                    table_member_lookup_guard,
                )
            {
                return Ok(typ);
            }
        }
        Err(InferFailReason::FieldNotFound) => {
            cache.record_missed_member_read(db, meta_owner, index_member_key);
        }
        _ => {}
    }

    let operator_ids = db
        .get_operator_index()
        .get_operators(
            &LuaOperatorOwner::Table(metatable.clone()),
            LuaOperatorMetaMethod::Index,
        )
        .ok_or(InferFailReason::FieldNotFound)?;

    for operator_id in operator_ids {
        let operator = db
            .get_operator_index()
            .get_operator(operator_id)
            .ok_or(InferFailReason::None)?;
        let operand = operator.get_operand(db);
        let return_type = operator.get_result(db)?;
        if let Ok(typ) = infer_index_metamethod(db, cache, index_key, &operand, &return_type) {
            return Ok(typ);
        }
    }

    Err(InferFailReason::FieldNotFound)
}

fn metatable_index_type_points_to_table(typ: &LuaType, table_range: &InFiled<TextRange>) -> bool {
    match typ {
        LuaType::TableConst(range) => range == table_range,
        LuaType::Instance(instance) => instance.get_range() == table_range,
        LuaType::Union(union) => union
            .types()
            .any(|typ| metatable_index_type_points_to_table(typ, table_range)),
        LuaType::TypeGuard(inner) => metatable_index_type_points_to_table(inner, table_range),
        _ => false,
    }
}

fn infer_table_dynamic_key_member_type(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    caller_file_id: FileId,
    caller_position: Option<TextSize>,
    source_min_position: Option<&InFiled<TextSize>>,
    allow_unobserved_named_access: bool,
) -> Result<Option<LuaType>, InferFailReason> {
    // Apply a table's dynamic-key value type to named fields only after the
    // caller proves this is not an arbitrary typo, or when the value type is a
    // precise class-like dynamic map where GMod addons commonly omit every
    // possible field declaration (for example `{ [dynamic]: CSoundPatch }`).
    // This uses ordinary table-shape members (`t[key] = value`) rather than the
    // GMod dynamic-field analyzer, so it intentionally remains independent from
    // `gmod.inferDynamicFields`. Only fallback sites that already resolved an
    // exact/raw member opt out of the known-field gate; true missing fields must
    // stay strict to preserve typo diagnostics and avoid poisoning type-checked
    // sinks with arbitrary dynamic value unions.
    if !allow_unobserved_named_access {
        let LuaMemberOwner::Element(inst) = owner else {
            return Ok(None);
        };
        let table_type = LuaType::TableConst(inst.clone());
        if find_members_with_key(db, &table_type, key.clone(), true)
            .is_none_or(|members| members.is_empty())
            && !owner_has_precise_dynamic_value(
                db,
                owner,
                caller_file_id,
                caller_position,
                source_min_position,
            )
        {
            return Ok(None);
        }
    }

    let Some(access_key_type) = member_key_as_type(key) else {
        return Ok(None);
    };
    let Some(members) = db.get_member_index().get_expr_key_members(owner) else {
        return Ok(None);
    };
    let mut slots = MatchedSlots::default();

    let matcher = crate::semantic::member::AccessKeyMatcher::new(&access_key_type);
    for member in members {
        let dynamic_key = member.get_key();
        if dynamic_key == key {
            continue;
        }
        if is_literal_member_key(key)
            && member_is_finite_named_dynamic_assignment(db, caller_file_id, owner, member)
        {
            continue;
        }

        let dynamic_key_matches = matches!(dynamic_key, LuaMemberKey::ExprType(typ) if typ.is_unknown())
            || matcher.matches(db, dynamic_key);
        if !dynamic_key_matches {
            continue;
        }

        let member_item = LuaMemberIndexItem::One(member.get_id());
        slots.add(resolve_member_item_with_realm(
            db,
            &member_item,
            caller_file_id,
            caller_position,
            source_min_position,
        ));
    }

    let result_type = TypeOps::union_all(db, slots.types(db)?);
    Ok(if result_type.is_never() {
        None
    } else if access_key_type.is_number() {
        Some(nullable_if_needed(db, result_type))
    } else {
        Some(result_type)
    })
}

fn owner_has_precise_dynamic_value(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    caller_file_id: FileId,
    caller_position: Option<TextSize>,
    source_min_position: Option<&InFiled<TextSize>>,
) -> bool {
    let Some(members) = db.get_member_index().get_expr_key_members(owner) else {
        return false;
    };

    members.iter().any(|member| {
        let member_item = LuaMemberIndexItem::One(member.get_id());
        resolve_member_item_with_realm(
            db,
            &member_item,
            caller_file_id,
            caller_position,
            source_min_position,
        )
        .is_ok_and(|typ| is_precise_unknown_wildcard_value_type(&typ))
    })
}

/// Whether every write to a slot clears it. A slot no writer of which has a
/// type yet reads as `never`, which clears nothing.
fn type_is_nil_placeholder(typ: &LuaType) -> bool {
    match typ {
        LuaType::Nil => true,
        LuaType::Union(union) => union.types().all(type_is_nil_placeholder),
        LuaType::MultiLineUnion(union) => union
            .get_unions()
            .iter()
            .all(|(typ, _)| type_is_nil_placeholder(typ)),
        _ => false,
    }
}

fn is_literal_table_field_access(index_key: &LuaIndexKey) -> bool {
    matches!(index_key, LuaIndexKey::Name(_) | LuaIndexKey::String(_))
}

fn infer_gmod_same_file_expr_key_member_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    site: &LuaIndexMemberExpr,
    access_file_id: FileId,
    access_position: TextSize,
    source_min_position: Option<&InFiled<TextSize>>,
) -> Result<Option<LuaType>, InferFailReason> {
    let gmod = &db.get_file_emmyrc(access_file_id).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return Ok(None);
    }

    let Some(access_key_type) = crate::semantic::member::member_key_as_type(key) else {
        return Ok(None);
    };
    let Some(members) = db
        .get_member_index()
        .get_members_in_file(owner, access_file_id)
    else {
        return Ok(None);
    };
    let mut slots = MatchedSlots::default();

    let mut matched_covered_numeric_for_write = false;
    let matcher = crate::semantic::member::AccessKeyMatcher::new(&access_key_type);
    for member in members {
        if is_literal_member_key(key)
            && member_is_finite_named_dynamic_assignment(db, access_file_id, owner, member)
        {
            continue;
        }

        let key_match = if member_key_is_unknown_expr(member.get_key()) {
            expr_dynamic_access_matches_unknown_member(&access_key_type)
        } else {
            matcher.matches(db, member.get_key())
        };
        if !key_match {
            continue;
        }

        if numeric_for_write_covers_integer_access(db, cache, member, key, access_position) {
            matched_covered_numeric_for_write = true;
        }

        let member_item = crate::db_index::LuaMemberIndexItem::One(member.get_id());
        slots.add(resolve_member_item_with_realm(
            db,
            &member_item,
            access_file_id,
            Some(access_position),
            source_min_position,
        ));
    }

    let member_types = slots.types(db)?;
    if member_types.is_empty() {
        return Ok(None);
    }
    let result = TypeOps::union_all(db, member_types);
    Ok(
        if matched_covered_numeric_for_write
            || has_definite_numeric_loop_value(db, access_file_id, owner, site, &result)
        {
            Some(result)
        } else {
            Some(nullable_if_needed(db, result))
        },
    )
}

// This proof just avoids the additional absent-key nil. Uncertain or
// non-numeric writer values retain the original result path.
fn has_definite_numeric_loop_value(
    db: &DbIndex,
    file_id: FileId,
    owner: &LuaMemberOwner,
    site: &LuaIndexMemberExpr,
    value: &LuaType,
) -> bool {
    let LuaMemberOwner::Element(literal) = owner else {
        return false;
    };
    matches!(
        value,
        LuaType::Integer
            | LuaType::Number
            | LuaType::IntegerConst(_)
            | LuaType::DocIntegerConst(_)
            | LuaType::FloatConst(_)
    ) && definite_local_loop::private_numeric_loop_covers_read(db, file_id, literal, site)
}

fn numeric_for_write_covers_integer_access(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    member: &crate::db_index::LuaMember,
    access_key: &LuaMemberKey,
    access_position: TextSize,
) -> bool {
    if member.get_range().start() >= access_position {
        return false;
    }

    let LuaMemberKey::Integer(access_index) = access_key else {
        return false;
    };

    let Some(root) = db
        .get_vfs()
        .syntax_tree_around(&member.get_file_id(), member.get_syntax_id().get_range())
    else {
        return false;
    };
    let root = root.get_red_root();
    let Some(node) = member.get_syntax_id().to_node_from_root(&root) else {
        return false;
    };
    let Some(index_expr) = LuaIndexExpr::cast(node) else {
        return false;
    };
    let Some(LuaIndexKey::Expr(key_expr)) = index_expr.get_index_key() else {
        return false;
    };
    let LuaExpr::NameExpr(key_name) = &key_expr else {
        return false;
    };

    let Some(decl_id) = db
        .get_reference_index()
        .get_var_reference_decl(&member.get_file_id(), key_name.get_range())
    else {
        return false;
    };
    let Some(decl) = db.get_decl_index().get_decl(&decl_id) else {
        return false;
    };
    let Some(decl_token) = decl.get_syntax_id().to_token_from_root(&root) else {
        return false;
    };
    let Some(for_stat) = decl_token.parent().and_then(LuaForStat::cast) else {
        return false;
    };
    if !key_expr
        .syntax()
        .ancestors()
        .any(|ancestor| ancestor == for_stat.syntax().clone())
    {
        return false;
    }

    let writer_body = for_stat
        .ancestors::<glua_parser::LuaClosureExpr>()
        .next()
        .map(|closure| closure.get_syntax_id());
    let Some(access_tree) = db
        .get_vfs()
        .syntax_tree_at_statement(&member.get_file_id(), TextRange::empty(access_position))
    else {
        return false;
    };
    let access_root = access_tree.get_red_root();
    let Some(access_token) = access_root.token_at_offset(access_position).right_biased() else {
        return false;
    };
    let access_body = access_token
        .parent_ancestors()
        .find_map(glua_parser::LuaClosureExpr::cast)
        .map(|closure| closure.get_syntax_id());
    if writer_body != access_body {
        return false;
    }

    numeric_for_bounds_cover_index(db, cache, &for_stat, *access_index)
}

fn numeric_for_bounds_cover_index(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    for_stat: &LuaForStat,
    access_index: i64,
) -> bool {
    let iter_exprs = for_stat.get_iter_expr().collect::<Vec<_>>();
    let [start_expr, end_expr] = iter_exprs.as_slice() else {
        let [start_expr, end_expr, step_expr] = iter_exprs.as_slice() else {
            return false;
        };
        let Some(step) = integer_const_expr_value(db, cache, step_expr) else {
            return false;
        };
        return numeric_for_bounds_with_step_cover_index(
            db,
            cache,
            start_expr,
            end_expr,
            step,
            access_index,
        );
    };

    numeric_for_bounds_with_step_cover_index(db, cache, start_expr, end_expr, 1, access_index)
}

fn numeric_for_bounds_with_step_cover_index(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    start_expr: &LuaExpr,
    end_expr: &LuaExpr,
    step: i64,
    access_index: i64,
) -> bool {
    if step == 0 {
        return false;
    }

    let Some(start) = integer_const_expr_value(db, cache, start_expr) else {
        return false;
    };
    let Some(end) = integer_const_expr_value(db, cache, end_expr) else {
        return false;
    };

    if step > 0 {
        access_index >= start && access_index <= end && (access_index - start) % step == 0
    } else {
        let Some(step_magnitude) = step.checked_abs() else {
            return false;
        };
        access_index <= start && access_index >= end && (start - access_index) % step_magnitude == 0
    }
}

fn integer_const_expr_value(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
) -> Option<i64> {
    match infer_expr(db, cache, expr.clone()).ok()? {
        LuaType::IntegerConst(value) | LuaType::DocIntegerConst(value) => Some(value),
        _ => None,
    }
}

/// Gathers the expression-keyed members on `owner` compatible with `key`.
///
/// `ExprType` member slots reflect how far a write's key expression had
/// resolved when it was filed — the same `t[k] = v` write sits under
/// `ExprType(Unknown)` while `k` is unresolved and under `ExprType(String)`
/// once it settles — so a computed-key read has to match on key-type
/// compatibility across every `ExprType` slot rather than looking up the one
/// slot its own key currently maps to.
fn infer_owner_expr_key_member_type(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    access_file_id: FileId,
    access_position: TextSize,
    source_min_position: Option<&InFiled<TextSize>>,
) -> Result<Option<LuaType>, InferFailReason> {
    let Some(access_key_type) = member_key_as_type(key) else {
        return Ok(None);
    };
    let Some(members) = db.get_member_index().get_expr_key_members(owner) else {
        return Ok(None);
    };
    let mut slots = MatchedSlots::default();

    let matcher = crate::semantic::member::AccessKeyMatcher::new(&access_key_type);
    for member in members {
        let member_key = member.get_key();
        let key_match = if member_key_is_unknown_expr(member_key) {
            expr_dynamic_access_matches_unknown_member(&access_key_type)
        } else {
            matcher.matches(db, member_key)
        };
        if !key_match {
            continue;
        }

        let member_item = crate::db_index::LuaMemberIndexItem::One(member.get_id());
        slots.add(resolve_member_item_with_realm(
            db,
            &member_item,
            access_file_id,
            Some(access_position),
            source_min_position,
        ));
    }

    let member_types = slots.types(db)?;
    Ok((!member_types.is_empty()).then(|| TypeOps::union_all(db, member_types)))
}

fn expr_dynamic_access_matches_unknown_member(access_key_type: &LuaType) -> bool {
    match access_key_type {
        LuaType::Any
        | LuaType::Unknown
        | LuaType::String
        | LuaType::StringConst(_)
        | LuaType::DocStringConst(_)
        | LuaType::Number
        | LuaType::Integer
        | LuaType::IntegerConst(_)
        | LuaType::DocIntegerConst(_)
        | LuaType::FloatConst(_) => true,
        LuaType::TypeGuard(inner) => expr_dynamic_access_matches_unknown_member(inner),
        LuaType::Union(union) => union
            .types()
            .any(expr_dynamic_access_matches_unknown_member),
        _ => false,
    }
}

fn nullable_if_needed(db: &DbIndex, typ: LuaType) -> LuaType {
    if typ.is_nullable() {
        typ
    } else {
        TypeOps::Union.apply(db, &typ, &LuaType::Nil)
    }
}

fn infer_cross_file_matching_expr_key_member_type(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    access_file_id: FileId,
    access_position: TextSize,
) -> Result<Option<LuaType>, InferFailReason> {
    let gmod = &db.get_file_emmyrc(access_file_id).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields || !gmod.dynamic_fields_global {
        return Ok(None);
    }

    let Some(access_key_type) = crate::semantic::member::member_key_as_type(key) else {
        return Ok(None);
    };
    let access_realm = db
        .get_gmod_infer_index()
        .get_realm_file_metadata(&access_file_id)
        .map(|metadata| metadata.inferred_realm)
        .unwrap_or(crate::GmodRealm::Unknown);

    let allow_wildcard_expr_literal_match =
        is_literal_member_key(key) && owner_wildcard_covers_literal_key(db, owner);
    let Some(members) = db.get_member_index().get_expr_key_members(owner) else {
        return Ok(None);
    };
    let mut slots = MatchedSlots::default();

    for member in members {
        if member.get_file_id() == access_file_id
            || !is_dynamic_field_fallback_realm_compatible(
                db,
                access_realm,
                member.get_file_id(),
                member.get_id().get_position(),
            )
        {
            continue;
        }
        if is_literal_member_key(key)
            && member_is_finite_named_dynamic_assignment(db, access_file_id, owner, member)
        {
            continue;
        }

        let member_item = crate::db_index::LuaMemberIndexItem::One(member.get_id());
        let read =
            member_item.resolve_type_with_realm_at_offset(db, &access_file_id, access_position);

        let key_match = if is_literal_member_key(key)
            && member_key_is_unknown_expr(member.get_key())
        {
            allow_wildcard_expr_literal_match
                || read
                    .as_ref()
                    .is_ok_and(is_precise_unknown_wildcard_value_type)
                || read.as_ref().is_err_and(|reason| reason.is_need_resolve())
        } else if is_literal_member_key(key) && member_key_is_broad_wildcard_expr(member.get_key())
        {
            allow_wildcard_expr_literal_match
        } else {
            member_key_matches_type(db, &access_key_type, member.get_key())
        };
        if key_match {
            slots.add(read);
        }
    }

    let member_types = slots.types(db)?;
    Ok((!member_types.is_empty()).then(|| TypeOps::union_all(db, member_types)))
}

fn table_has_cross_file_matching_expr_key_member(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    access_file_id: FileId,
) -> bool {
    if !db
        .get_file_emmyrc(access_file_id)
        .gmod
        .dynamic_fields_global
    {
        return false;
    }

    let Some(access_key_type) = crate::semantic::member::member_key_as_type(key) else {
        return false;
    };
    let access_realm = db
        .get_gmod_infer_index()
        .get_realm_file_metadata(&access_file_id)
        .map(|metadata| metadata.inferred_realm)
        .unwrap_or(crate::GmodRealm::Unknown);

    db.get_member_index()
        .get_expr_key_members(owner)
        .is_some_and(|members| {
            members.iter().any(|member| {
                member.get_file_id() != access_file_id
                    && (!is_literal_member_key(key)
                        || !member_is_finite_named_dynamic_assignment(
                            db,
                            access_file_id,
                            owner,
                            member,
                        ))
                    && is_dynamic_field_fallback_realm_compatible(
                        db,
                        access_realm,
                        member.get_file_id(),
                        member.get_id().get_position(),
                    )
                    && member_key_matches_type(db, &access_key_type, member.get_key())
            })
        })
}

fn is_literal_member_key(key: &LuaMemberKey) -> bool {
    matches!(key, LuaMemberKey::Name(_) | LuaMemberKey::Integer(_))
}

fn member_is_finite_named_dynamic_assignment(
    db: &DbIndex,
    access_file_id: FileId,
    owner: &LuaMemberOwner,
    member: &LuaMember,
) -> bool {
    let gmod = &db.get_file_emmyrc(access_file_id).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return false;
    }

    crate::dynamic_field_owner_of(db, owner).is_some_and(|dynamic_owner| {
        db.dynamic_field_index_for_owner(&dynamic_owner)
            .member_has_finite_named_definition(&dynamic_owner, member.get_id())
    })
}

fn owner_has_finite_named_dynamic_assignment(
    db: &DbIndex,
    access_file_id: FileId,
    owner: &LuaMemberOwner,
) -> bool {
    let gmod = &db.get_file_emmyrc(access_file_id).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return false;
    }

    crate::dynamic_field_owner_of(db, owner).is_some_and(|dynamic_owner| {
        db.dynamic_field_index_for_owner(&dynamic_owner)
            .owner_has_finite_named_members(&dynamic_owner)
    })
}

fn member_key_is_broad_wildcard_expr(key: &LuaMemberKey) -> bool {
    matches!(key, LuaMemberKey::ExprType(typ) if is_broad_wildcard_key_type(typ))
}

fn member_key_is_unknown_expr(key: &LuaMemberKey) -> bool {
    matches!(key, LuaMemberKey::ExprType(typ) if typ.is_unknown())
}

fn owner_wildcard_covers_literal_key(db: &DbIndex, owner: &LuaMemberOwner) -> bool {
    let Some(dynamic_owner) = crate::dynamic_field_owner_of(db, owner) else {
        return false;
    };

    let index = db.dynamic_field_index_for_owner(&dynamic_owner);
    index.has_wildcard_definitions(&dynamic_owner)
        && index
            .get_fields(&dynamic_owner)
            .is_some_and(|fields| !fields.is_empty())
        || crate::is_pure_wildcard_registry(db, &dynamic_owner)
}

fn is_precise_unknown_wildcard_value_type(typ: &LuaType) -> bool {
    match typ {
        LuaType::Ref(_) | LuaType::Def(_) | LuaType::Instance(_) => true,
        LuaType::TypeGuard(inner) => is_precise_unknown_wildcard_value_type(inner),
        LuaType::TableOf(inner) => is_precise_unknown_wildcard_value_type(inner),
        LuaType::Union(union) => {
            union.types().next().is_some()
                && union.types().all(is_precise_unknown_wildcard_value_type)
        }
        _ => false,
    }
}

fn is_broad_wildcard_key_type(typ: &LuaType) -> bool {
    match typ {
        LuaType::Any | LuaType::String | LuaType::Number | LuaType::Integer => true,
        LuaType::TypeGuard(inner) => is_broad_wildcard_key_type(inner),
        LuaType::Union(union) => {
            union.types().next().is_some() && union.types().all(is_broad_wildcard_key_type)
        }
        _ => false,
    }
}

fn is_dynamic_field_fallback_realm_compatible(
    db: &DbIndex,
    access_realm: crate::GmodRealm,
    definition_file_id: FileId,
    definition_position: TextSize,
) -> bool {
    let definition_mask = db
        .get_gmod_infer_index()
        .get_state_mask_at_offset(&definition_file_id, definition_position);
    access_realm
        .state_mask()
        .is_compatible_with(definition_mask)
}

fn is_table_const_from_doc_tag(db: &DbIndex, inst: &InFiled<TextRange>) -> bool {
    let Some(root) = db.get_vfs().syntax_tree_around(&inst.file_id, inst.value) else {
        return false;
    };

    is_doc_tag_table_const(&root.get_red_root(), inst.value)
}

fn nullable_any_type() -> LuaType {
    LuaType::Union(LuaUnionType::from_vec(vec![LuaType::Any, LuaType::Nil]).into())
}

fn empty_table_dynamic_access_type(
    db: &DbIndex,
    inst: &InFiled<TextRange>,
    source_min_position: Option<&InFiled<TextSize>>,
) -> LuaType {
    if source_min_position.is_some() && !is_guarded_table_definition_site(db, inst) {
        LuaType::Nil
    } else {
        nullable_any_type()
    }
}

fn is_unknown_dynamic_key_without_table_data(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    inst: &InFiled<TextRange>,
    index_key: &LuaIndexKey,
    err: &InferFailReason,
    source_min_position: Option<&InFiled<TextSize>>,
) -> bool {
    matches!(index_key, LuaIndexKey::Expr(_))
        && table_const_has_no_specific_data(db, owner, inst, source_min_position)
        && matches!(
            err,
            InferFailReason::None
                | InferFailReason::UnResolveDeclType(_)
                | InferFailReason::UnResolveExpr(_)
        )
}

fn is_dynamic_expr_key_without_table_data(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    inst: &InFiled<TextRange>,
    key: &LuaMemberKey,
    source_min_position: Option<&InFiled<TextSize>>,
) -> bool {
    matches!(key, LuaMemberKey::ExprType(_))
        && table_const_has_no_specific_data(db, owner, inst, source_min_position)
}

/// Whether `key` is an element of a local's table literal whose elements come
/// from `table.insert` calls, which leave no writer of their own.
fn is_element_inserted_by_call(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    inst: &InFiled<TextRange>,
    key: &LuaMemberKey,
    source_min_position: Option<&InFiled<TextSize>>,
) -> bool {
    matches!(key, LuaMemberKey::Integer(_))
        && table_const_has_no_specific_data(db, owner, inst, source_min_position)
        && local_of_table_literal(db, inst)
            .and_then(|decl_id| db.get_reference_index().decl_references(&decl_id))
            .is_some_and(|references| {
                references
                    .cells
                    .iter()
                    .any(|cell| is_table_insert_target(db, inst.file_id, cell.range))
            })
}

/// The local whose declaration builds the table literal `table`.
fn local_of_table_literal(db: &DbIndex, table: &InFiled<TextRange>) -> Option<LuaDeclId> {
    let root = db
        .get_vfs()
        .syntax_tree_around(&table.file_id, table.value)?
        .get_red_root();
    let literal = root
        .token_at_offset(table.value.start())
        .right_biased()?
        .parent_ancestors()
        .find_map(LuaTableExpr::cast)
        .filter(|literal| literal.get_range() == table.value)?;
    let local_stat = LuaLocalStat::cast(literal.syntax().parent()?)?;
    let slot = local_stat
        .get_value_exprs()
        .position(|value| value.syntax() == literal.syntax())?;
    let name = local_stat.get_local_name_list().nth(slot)?;
    Some(LuaDeclId::new(table.file_id, name.get_position()))
}

/// Whether the name read at `range` is the table a `table.insert` call fills.
fn is_table_insert_target(db: &DbIndex, file_id: FileId, range: TextRange) -> bool {
    db.get_vfs()
        .syntax_tree_at_statement(&file_id, range)
        .and_then(|tree| {
            let call = tree
                .get_red_root()
                .covering_element(range)
                .ancestors()
                .find_map(LuaCallExpr::cast)?;
            let LuaExpr::IndexExpr(callee) = call.get_prefix_expr()? else {
                return None;
            };
            let LuaExpr::NameExpr(library) = callee.get_prefix_expr()? else {
                return None;
            };
            let target = call.get_args_list()?.get_args().next()?;
            Some(
                target.get_range() == range
                    && callee.get_access_path().as_deref() == Some("table.insert")
                    && crate::compilation::analyzer::is_unshadowed_metatable_name(
                        db, file_id, &library,
                    ),
            )
        })
        .unwrap_or(false)
}

fn is_dynamic_index_proven_in_range(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexMemberExpr,
    index_key: &LuaIndexKey,
) -> bool {
    let LuaIndexKey::Expr(expr) = index_key else {
        return false;
    };

    matches!(expr, LuaExpr::NameExpr(_) | LuaExpr::UnaryExpr(_))
        && check_index_in_range(db, cache, index_expr)
}

/// Whether nothing is known about this table beyond that it is one.
///
/// An expression-keyed member does not count: it says the table is filled
/// under computed keys, which is the opposite of knowing a key. Only a member
/// under a name or an integer states something specific about what the table
/// holds. The distinction used to be free -- a registry's computed write and
/// its `X.k = X.k or {}` bootstrap were two different literals, so the
/// bootstrap's bucket really was empty -- and it has to be made explicitly now
/// that both belong to the one owner the path has.
fn table_const_has_no_specific_data(
    db: &DbIndex,
    owner: &LuaMemberOwner,
    inst: &InFiled<TextRange>,
    source_min_position: Option<&InFiled<TextSize>>,
) -> bool {
    let has_specific_member = db
        .get_member_index()
        .get_members(owner)
        .is_some_and(|members| {
            members.iter().any(|member| {
                is_literal_member_key(member.get_key())
                    && source_min_position.is_none_or(|source_min_position| {
                        source_survives_table_generation_cutoff(
                            db,
                            member.get_file_id(),
                            member.get_id().get_position(),
                            source_min_position,
                        )
                    })
            })
        });
    !has_specific_member && db.get_metatable_index().get(inst).is_none()
}

fn infer_plain_table_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    if let Some(member_type) = infer_gmod_plain_table_dynamic_field(db, cache, &index_expr) {
        return Ok(member_type);
    }

    if let Ok(global_path_type) =
        infer_global_path_member(db, cache, index_expr.clone(), None, None)
    {
        return Ok(global_path_type);
    }

    if matches!(&index_expr, LuaIndexMemberExpr::TableField(_)) {
        return Ok(nullable_any_type());
    }

    let Some(index_key) = index_expr.get_index_key() else {
        return Ok(nullable_any_type());
    };

    if matches!(index_key, LuaIndexKey::Expr(_)) && check_index_in_range(db, cache, &index_expr) {
        // Presence is proven, the element type is not.
        return Ok(LuaType::Unknown);
    }

    Ok(nullable_any_type())
}

fn infer_gmod_plain_table_dynamic_field(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexMemberExpr,
) -> Option<LuaType> {
    let gmod = &db.get_file_emmyrc(cache.get_file_id()).gmod;
    if !gmod.enabled || !gmod.infer_dynamic_fields {
        return None;
    }

    if !is_gmod_gettable_alias_member_access(db, cache, index_expr) {
        return None;
    }

    let (class_name, global_name) = get_scripted_class_info_for_file(db, cache.get_file_id())?;

    let index_key = index_expr.get_index_key()?;
    let member_key = LuaMemberKey::from_index_key(db, cache, &index_key).ok()?;
    let class_type = LuaType::Ref(get_scripted_class_type_decl_id(&global_name, &class_name));
    if let Ok(member_type) = infer_member_by_member_key(db, cache, &class_type, index_expr.clone())
    {
        return Some(member_type);
    }

    resolve_dynamic_field_member(
        db,
        cache,
        &class_type,
        &member_key,
        Some(index_expr.get_position()),
    )
    .unwrap_or_default()
    .map(|resolution| resolution.typ)
}

fn is_gmod_gettable_alias_member_access(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: &LuaIndexMemberExpr,
) -> bool {
    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return false;
    };

    match prefix_expr {
        LuaExpr::NameExpr(name_expr) => local_name_initializer_expr(db, cache, &name_expr)
            .is_some_and(|initializer| is_self_gettable_call(db, cache, &initializer)),
        LuaExpr::CallExpr(call_expr) => is_self_gettable_call_expr(db, cache, &call_expr),
        _ => false,
    }
}

fn local_name_initializer_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    name_expr: &LuaNameExpr,
) -> Option<LuaExpr> {
    let Some(VarRefId::VarRef(decl_id)) = get_name_expr_var_ref_id(db, cache, name_expr) else {
        return None;
    };
    if decl_id.file_id != cache.get_file_id()
        || has_local_write_before_use(db, &cache.get_file_id(), &decl_id, name_expr.get_position())
    {
        return None;
    }
    db.get_decl_index().get_decl(&decl_id)?;
    let token = match name_expr.get_root().token_at_offset(decl_id.position) {
        rowan::TokenAtOffset::Single(token) => token,
        rowan::TokenAtOffset::Between(_, right) => right,
        rowan::TokenAtOffset::None => return None,
    };

    for ancestor in token.parent_ancestors() {
        let Some(local_stat) = LuaLocalStat::cast(ancestor) else {
            continue;
        };

        let name_index = local_stat
            .get_local_name_list()
            .position(|local_name| local_name.get_position() == decl_id.position)?;
        return local_stat.get_value_exprs().nth(name_index);
    }

    None
}

fn has_local_write_before_use(
    db: &DbIndex,
    file_id: &FileId,
    decl_id: &LuaDeclId,
    use_position: rowan::TextSize,
) -> bool {
    db.get_reference_index()
        .get_decl_references(file_id, decl_id)
        .is_some_and(|decl_ref| {
            decl_ref.cells.iter().any(|cell| {
                cell.is_write
                    && cell.range.start() > decl_id.position
                    && cell.range.start() < use_position
            })
        })
}

fn is_self_gettable_call(db: &DbIndex, cache: &mut LuaInferCache, expr: &LuaExpr) -> bool {
    let LuaExpr::CallExpr(call_expr) = expr else {
        return false;
    };

    is_self_gettable_call_expr(db, cache, call_expr)
}

fn is_self_gettable_call_expr(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
) -> bool {
    let Some(prefix_expr) = call_expr.get_prefix_expr() else {
        return false;
    };

    if call_expr.is_colon_call() {
        let LuaExpr::IndexExpr(index_expr) = &prefix_expr else {
            return false;
        };
        return is_entity_gettable_index_expr(db, cache, &prefix_expr)
            && index_expr
                .get_prefix_expr()
                .is_some_and(|self_expr| is_self_expr(&self_expr));
    }

    if !call_expr
        .get_args_list()
        .and_then(|args| args.get_args().next())
        .is_some_and(|arg| is_self_expr(&arg))
    {
        return false;
    }

    match prefix_expr {
        LuaExpr::IndexExpr(_) => is_entity_gettable_index_expr(db, cache, &prefix_expr),
        LuaExpr::NameExpr(name_expr) => local_name_initializer_expr(db, cache, &name_expr)
            .is_some_and(|initializer| is_entity_gettable_index_expr(db, cache, &initializer)),
        _ => false,
    }
}

fn is_entity_gettable_index_expr(db: &DbIndex, cache: &mut LuaInferCache, expr: &LuaExpr) -> bool {
    let LuaExpr::IndexExpr(index_expr) = expr else {
        return false;
    };

    if !matches!(
        index_expr.get_index_key(),
        Some(LuaIndexKey::Name(name)) if name.get_name_text() == "GetTable"
    ) {
        return false;
    }

    let Some(receiver_expr) = index_expr.get_prefix_expr() else {
        return false;
    };
    let Ok(receiver_type) = infer_expr(db, cache, receiver_expr) else {
        return false;
    };

    is_entity_or_derived_type(db, &receiver_type)
}

fn is_entity_or_derived_type(db: &DbIndex, typ: &LuaType) -> bool {
    let entity_id = LuaTypeDeclId::global("Entity");
    match typ {
        LuaType::Ref(type_id) | LuaType::Def(type_id) => {
            type_id == &entity_id || type_check::is_sub_type_of(db, type_id, &entity_id)
        }
        LuaType::Generic(generic) => {
            let type_id = generic.get_base_type_id_ref();
            type_id == &entity_id || type_check::is_sub_type_of(db, type_id, &entity_id)
        }
        LuaType::Instance(instance) => is_entity_or_derived_type(db, instance.get_base()),
        LuaType::TableOf(base) => is_entity_or_derived_type(db, base),
        LuaType::Union(union) => {
            let mut saw_non_nil = false;
            for typ in union.types().filter(|typ| !matches!(typ, LuaType::Nil)) {
                saw_non_nil = true;
                if !is_entity_or_derived_type(db, typ) {
                    return false;
                }
            }
            saw_non_nil
        }
        _ => false,
    }
}

fn is_self_expr(expr: &LuaExpr) -> bool {
    matches!(expr, LuaExpr::NameExpr(name_expr) if name_expr.get_name_text().as_deref() == Some("self"))
}

fn infer_custom_type_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type_id: LuaTypeDeclId,
    direct_ref: bool,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let checked = infer_guard.check(&prefix_type_id);
    table_member_lookup_guard.record_class_check(&prefix_type_id, checked.is_err());
    checked?;
    let index_key = table_member_lookup_guard
        .resolve_index_key(&index_expr)
        .ok_or(InferFailReason::None)?;
    let key = table_member_lookup_guard.resolve_member_key(db, cache, &index_expr, &index_key)?;

    if key.get_name().is_none()
        && let Some(installed) = installed_field_type(
            db,
            cache,
            &LuaType::Ref(prefix_type_id.clone()),
            &key,
            index_expr.get_position(),
            false,
            true,
        )?
    {
        let position = index_expr.get_position();
        let legacy = exact_literal_legacy_member_type(
            db,
            cache,
            LuaMemberOwner::Type(prefix_type_id.clone()),
            &key,
            position,
            None,
        );
        let owner = LuaMemberOwner::Type(prefix_type_id.clone());

        let installed_type = if installed.slot_absent_without_runtime
            && legacy.as_ref().is_some_and(|legacy| {
                legacy_member_guarantees_present_for_owner(
                    db,
                    cache,
                    cache.get_file_id(),
                    &owner,
                    &key,
                    position,
                    None,
                    legacy,
                )
            }) {
            installed.base_typ
        } else {
            installed.typ
        };
        return Ok(legacy.map_or(installed_type.clone(), |legacy| {
            TypeOps::Union.apply(db, &installed_type, &legacy)
        }));
    }
    let type_index = db.get_type_index();
    let type_decl = type_index
        .get_type_decl(&prefix_type_id)
        .ok_or(InferFailReason::None)?;
    if type_decl.is_alias() {
        if let Some(origin_type) = type_decl.get_alias_origin(db, None) {
            return infer_member_by_member_key_with_table_guard(
                db,
                cache,
                &origin_type,
                index_expr.clone(),
                infer_guard,
                table_member_lookup_guard,
            );
        } else {
            return Err(InferFailReason::FieldNotFound);
        }
    }
    if let LuaIndexMemberExpr::IndexExpr(index_expr) = &index_expr
        && enum_variable_is_param(db, cache, index_expr, &LuaType::Ref(prefix_type_id.clone()))
            .is_some()
    {
        return Err(InferFailReason::None);
    }

    let owner = LuaMemberOwner::Type(prefix_type_id.clone());
    let access_position = index_expr.get_position();
    let through_made = table_member_lookup_guard
        .instance
        .as_ref()
        .is_some_and(|instance| {
            fn is_class(typ: &LuaType) -> bool {
                match typ {
                    LuaType::Ref(_) | LuaType::Def(_) => true,
                    LuaType::Instance(inner) => is_class(inner.get_base()),
                    _ => false,
                }
            }
            instance.get_kind() == crate::LuaInstanceKind::Made
                && match instance.get_base() {
                    LuaType::Union(union) => union.types().all(is_class),
                    base => is_class(base),
                }
        });
    let installed_inherited = table_member_lookup_guard.inherited || through_made;
    let prefix_type_for_installed = LuaType::Ref(prefix_type_id.clone());

    // A read through a computed key can land on any dynamically-filed member
    // whose key type is compatible. `ExprType` slots only reflect how far a
    // write's key expression had resolved when it was filed, so the match has
    // to gather across all of them rather than look up the one slot this key
    // maps to right now.
    if matches!(key, LuaMemberKey::ExprType(_))
        && let Some(member_type) = infer_owner_expr_key_member_type(
            db,
            &owner,
            &key,
            cache.get_file_id(),
            access_position,
            None,
        )?
    {
        return join_installed_field_type_as(
            db,
            cache,
            &LuaType::Ref(prefix_type_id.clone()),
            &key,
            access_position,
            installed_inherited,
            member_type,
        );
    }
    if let Some(member_item) = db.get_member_index().get_member_item(&owner, &key) {
        let visible_member_ids = member_item.visible_member_ids_with_realm_at_offset(
            db,
            &cache.get_file_id(),
            access_position,
        );
        if !visible_member_ids.is_empty() {
            let site = CallerSite::new(cache.get_file_id(), access_position);
            if type_decl.is_class()
                && member_item.defined_only_later(db, &site)
                && let Some(inherited) = infer_super_types_member(
                    db,
                    cache,
                    &prefix_type_id,
                    &index_expr,
                    infer_guard,
                    table_member_lookup_guard,
                )?
                && crate::db_index::is_informative_type(&inherited)
            {
                return Ok(inherited);
            }
            let loader_default = match visible_member_ids.as_slice() {
                [member_id] if direct_ref && !table_member_lookup_guard.inherited => {
                    Some(*member_id)
                }
                _ => None,
            };
            let visible_item = match visible_member_ids.as_slice() {
                [member_id] => LuaMemberIndexItem::One(*member_id),
                _ => LuaMemberIndexItem::Many(visible_member_ids.into_boxed_slice()),
            };
            let mut own = resolve_member_item_type(db, cache, &visible_item)?;
            if matches!(
                own,
                LuaType::StringConst(_)
                    | LuaType::DocStringConst(_)
                    | LuaType::IntegerConst(_)
                    | LuaType::FloatConst(_)
                    | LuaType::BooleanConst(_)
            ) && let Some(member_id) = loader_default
                && db
                    .get_member_index()
                    .get_member(&member_id)
                    .is_some_and(crate::LuaMember::is_loader_default)
                && db
                    .get_gmod_infer_index()
                    .loader_prototype_locals(member_id.file_id)
                    .is_some_and(|(class, _)| class == &prefix_type_id)
                && let Some(alternative) = resolve_dynamic_field_member(
                    db,
                    cache,
                    &LuaType::Ref(prefix_type_id.clone()),
                    &key,
                    Some(access_position),
                )?
                && !alternative.typ.is_unknown()
                && !alternative.typ.is_any()
                && alternative.typ != own
            {
                // This literal describes the loaded prototype, not every
                // subsequently initialized instance. Its ordinary dynamic
                // writers remain alternatives. Navigation still sees the
                // exact named source member and its authored contract.
                own = LuaType::from_inferred_vec(vec![own, alternative.typ]);
            }
            return join_installed_field_type_as(
                db,
                cache,
                &prefix_type_for_installed,
                &key,
                access_position,
                installed_inherited,
                own,
            );
        }
        // A realm-incompatible override must not hide a compatible inherited
        // member. Continue through the normal owner hierarchy.
    }
    if let Some(global_owner) = prefix_type_id.global_member_owner(db) {
        if matches!(key, LuaMemberKey::ExprType(_))
            && let Some(member_type) = infer_owner_expr_key_member_type(
                db,
                &global_owner,
                &key,
                cache.get_file_id(),
                access_position,
                None,
            )?
        {
            return join_installed_field_type_as(
                db,
                cache,
                &prefix_type_for_installed,
                &key,
                access_position,
                installed_inherited,
                member_type,
            );
        }
        match resolve_global_path_member(db, cache, &global_owner, &key, access_position, None) {
            Err(InferFailReason::FieldNotFound) => {}
            Ok(member_type) => {
                return join_installed_field_type_as(
                    db,
                    cache,
                    &prefix_type_for_installed,
                    &key,
                    access_position,
                    installed_inherited,
                    member_type,
                );
            }
            Err(err) => return Err(err),
        }
    }
    let local_class_member_ids =
        cached_local_class_table_member_ids(db, cache, &prefix_type_id, &key);
    if !local_class_member_ids.is_empty() {
        let member_item = match local_class_member_ids.as_slice() {
            [member_id] => LuaMemberIndexItem::One(*member_id),
            _ => LuaMemberIndexItem::Many(local_class_member_ids.as_slice().into()),
        };
        let visible_member_ids = member_item.visible_member_ids_with_realm_at_offset(
            db,
            &cache.get_file_id(),
            access_position,
        );
        if !visible_member_ids.is_empty() {
            let visible_item = match visible_member_ids.as_slice() {
                [member_id] => LuaMemberIndexItem::One(*member_id),
                _ => LuaMemberIndexItem::Many(visible_member_ids.into_boxed_slice()),
            };
            let member_type = resolve_member_item_type(db, cache, &visible_item)?;
            return join_installed_field_type_as(
                db,
                cache,
                &prefix_type_for_installed,
                &key,
                access_position,
                installed_inherited,
                member_type,
            );
        }
    }

    // Read through one object a call made of the class, the class passes down
    // the fields written on it, not those other objects' writes put there.
    let resolve_dynamic_field = if installed_inherited {
        resolve_inherited_dynamic_field_member
    } else {
        resolve_dynamic_field_member
    };
    let dynamic_field_result = resolve_dynamic_field(
        db,
        cache,
        &LuaType::Ref(prefix_type_id.clone()),
        &key,
        Some(index_expr.get_position()),
    );

    // An entry that carries `unknown`/`nil` names a field without saying what it
    // holds, and answering with it ends the lookup: this type's own super walk
    // stops, and so does the walk of whichever type asked, before either reaches
    // a super that has a real type. Whether the index holds that entry at the
    // moment of the read is how far the batch has run — it is unsealed on a cold
    // walk and populated on a warm one — so the uninformative entry decides the
    // answer on one build and not the other. Treat it as no entry at all.
    if let Some(dynamic_field) = dynamic_field_result
        .unwrap_or_default()
        .filter(|dynamic_field| !dynamic_field.typ.is_unknown() && !dynamic_field.typ.is_nil())
    {
        if type_decl.is_class()
            && let Some(super_types) =
                cached_visible_super_types(db, cache, &prefix_type_id, index_expr.get_position())
        {
            for super_type in super_types.iter() {
                let result = infer_inherited_member(
                    db,
                    cache,
                    super_type,
                    &index_expr,
                    infer_guard,
                    table_member_lookup_guard,
                );

                match result {
                    Ok(super_member_type) => {
                        if holds_function(&dynamic_field.typ) || holds_function(&super_member_type)
                        {
                            // Assignments, not overloads: their order says
                            // only which writer the batch filed first.
                            return Ok(LuaType::from_inferred_vec(vec![
                                dynamic_field.typ,
                                super_member_type,
                            ]));
                        }

                        return Ok(dynamic_field.typ);
                    }
                    Err(InferFailReason::FieldNotFound) | Err(InferFailReason::None) => {}
                    Err(InferFailReason::RecursiveInfer) => {
                        table_member_lookup_guard.saw_cycle = true;
                    }
                    Err(err) => return Err(err),
                }
            }
        }

        return Ok(dynamic_field.typ);
    }

    if let LuaIndexKey::Expr(expr) = index_key
        && let Some(keys) = get_expr_member_key(db, cache, &expr)
    {
        let mut result_types = Vec::new();
        for key in keys {
            // Handle enum[enum] | class[class]
            if let Some(member_type) = get_expr_key_members(db, &key, &owner) {
                result_types.push(member_type);
                continue;
            }

            if let Some(member_item) = db.get_member_index().get_member_item(&owner, &key)
                && let Ok(member_type) = member_item.resolve_type_with_realm_at_offset(
                    db,
                    &cache.get_file_id(),
                    access_position,
                )
            {
                result_types.push(member_type);
            }
        }
        match &result_types[..] {
            [] => {}
            [first] => {
                return join_installed_field_type_as(
                    db,
                    cache,
                    &prefix_type_for_installed,
                    &key,
                    access_position,
                    installed_inherited,
                    first.clone(),
                );
            }
            _ => {
                return join_installed_field_type_as(
                    db,
                    cache,
                    &prefix_type_for_installed,
                    &key,
                    access_position,
                    installed_inherited,
                    LuaType::from_vec(result_types),
                );
            }
        }
    }

    if type_decl.is_class()
        && let Some(inherited) = infer_super_types_member(
            db,
            cache,
            &prefix_type_id,
            &index_expr,
            infer_guard,
            table_member_lookup_guard,
        )?
    {
        return Ok(inherited);
    }

    infer_filling_table_member(
        db,
        cache,
        &LuaType::Ref(prefix_type_id),
        &index_expr,
        table_member_lookup_guard,
    )
}

/// `index_expr`'s member on the first super type of the class `type_id` that
/// has it.
fn infer_super_types_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    type_id: &LuaTypeDeclId,
    index_expr: &LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> Result<Option<LuaType>, InferFailReason> {
    let Some(super_types) =
        cached_visible_super_types(db, cache, type_id, index_expr.get_position())
    else {
        return Ok(None);
    };
    for super_type in super_types.iter() {
        let result = infer_inherited_member(
            db,
            cache,
            super_type,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        );
        match result {
            Ok(member_type) => return Ok(Some(member_type)),
            Err(InferFailReason::FieldNotFound) | Err(InferFailReason::None) => {}
            Err(InferFailReason::RecursiveInfer) => {
                table_member_lookup_guard.saw_cycle = true;
            }
            Err(err) => return Err(err),
        }
    }
    Ok(None)
}

/// Whether `owner` gets `index_expr`'s member only from methods defined after
/// the read (see [`LuaMemberIndexItem::defined_only_later`]).
fn own_member_defined_later(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    owner: &LuaMemberOwner,
    index_expr: &LuaIndexMemberExpr,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> bool {
    let Some(index_key) = table_member_lookup_guard.resolve_index_key(index_expr) else {
        return false;
    };
    let site = CallerSite::new(cache.get_file_id(), index_expr.get_position());
    table_member_lookup_guard
        .resolve_member_key(db, cache, index_expr, &index_key)
        .is_ok_and(|key| {
            db.get_member_index()
                .get_member_item(owner, &key)
                .is_some_and(|item| item.defined_only_later(db, &site))
        })
}

/// `index_expr`'s member on `super_type` as a subclass inherits it.
fn infer_inherited_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    super_type: &LuaType,
    index_expr: &LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let cache_key = if table_member_lookup_guard.inherited_cache.is_some()
        && table_member_lookup_guard.instance.is_none()
        && table_member_lookup_guard.tables.is_empty()
    {
        match super_type {
            LuaType::Ref(id) | LuaType::Def(id) => Some(id.clone()),
            _ => None,
        }
    } else {
        None
    };
    if let Some(ref key) = cache_key
        && let Some(cached) = table_member_lookup_guard
            .inherited_cache
            .as_ref()
            .and_then(|map| map.get(key))
    {
        return cached.clone();
    }
    let reached_from_subclass = std::mem::replace(&mut table_member_lookup_guard.inherited, true);
    let prev_saw_cycle = std::mem::replace(&mut table_member_lookup_guard.saw_cycle, false);
    let result = infer_member_by_member_key_with_table_guard(
        db,
        cache,
        super_type,
        index_expr.clone(),
        &infer_guard.fork(),
        table_member_lookup_guard,
    );
    let hit_cycle = table_member_lookup_guard.saw_cycle
        || matches!(result, Err(InferFailReason::RecursiveInfer));
    table_member_lookup_guard.saw_cycle = prev_saw_cycle || hit_cycle;
    table_member_lookup_guard.inherited = reached_from_subclass;
    if !hit_cycle
        && let Some(key) = cache_key
        && let Some(map) = table_member_lookup_guard.inherited_cache.as_mut()
    {
        map.insert(key, result.clone());
    }
    result
}

/// Whether `typ` is a method: a function type, or a union of them. A dynamic
/// method is merged with the method it overrides whether one writer or
/// several assigned it.
fn holds_function(typ: &LuaType) -> bool {
    match typ {
        LuaType::Union(union) => union.types().all(LuaType::is_function),
        typ => typ.is_function(),
    }
}

pub(crate) fn resolve_decl_backed_global_path_member_type(
    db: &DbIndex,
    member_item: &crate::db_index::LuaMemberIndexItem,
    caller_file_id: &crate::FileId,
    key: LuaMemberKey,
    caller_position: Option<TextSize>,
) -> Option<LuaType> {
    let visible_member_ids = match caller_position {
        Some(position) => {
            member_item.visible_member_ids_with_realm_at_offset(db, caller_file_id, position)
        }
        None => member_item.visible_member_ids_with_realm(db, caller_file_id),
    };
    let mut member_types = Vec::with_capacity(visible_member_ids.len());

    for member_id in visible_member_ids {
        let decl_id = crate::LuaDeclId::new(member_id.file_id, member_id.get_position());
        let decl = db.get_decl_index().get_decl(&decl_id)?;
        if !decl.is_module_scoped() || decl.get_name() != key.get_name()? {
            continue;
        }

        let decl_type = crate::semantic::infer::infer_name::infer_global_type(
            db,
            Some(member_id.file_id),
            Some(member_id.get_position()),
            decl.get_name(),
        )
        .or_else(|_| {
            db.get_type_index()
                .get_type_cache(&decl_id.into())
                .map(|cache| cache.as_type().clone())
                .ok_or(InferFailReason::None)
        })
        .unwrap_or(LuaType::Unknown);
        member_types.push(decl_type);
    }

    let result = TypeOps::union_all(db, member_types);
    (!result.is_never()).then_some(result)
}

fn get_expr_key_members(
    db: &DbIndex,
    key: &LuaMemberKey,
    owner: &LuaMemberOwner,
) -> Option<LuaType> {
    let LuaMemberKey::ExprType(typ) = key else {
        return None;
    };
    let LuaType::Ref(index_id) = typ.as_ref() else {
        return None;
    };
    let index_type_decl = db.get_type_index().get_type_decl(index_id)?;
    let mut result = Vec::new();

    let origin_type = if index_type_decl.is_alias() {
        index_type_decl.get_alias_origin(db, None)?
    } else {
        LuaType::Ref(index_id.clone())
    };

    if let Some(member_keys) = get_all_member_key(db, &origin_type) {
        for key in member_keys {
            if let Some(member_item) = db.get_member_index().get_member_item(owner, &key)
                && let Ok(member_type) = member_item.resolve_type(db)
            {
                result.push(member_type);
            }
        }
    }

    match result.len() {
        0 => None,
        1 => Some(result[0].clone()),
        _ => Some(LuaType::from_vec(result)),
    }
}

fn get_all_member_key(db: &DbIndex, origin_type: &LuaType) -> Option<Vec<LuaMemberKey>> {
    let mut result = Vec::new();
    let mut stack = vec![origin_type.clone()];
    let mut visited = FxHashSet::default();

    while let Some(current_type) = stack.pop() {
        if visited.contains(&current_type) {
            continue;
        }
        visited.insert(current_type.clone());
        match current_type {
            LuaType::MultiLineUnion(types) => {
                for (typ, _) in types.get_unions() {
                    match typ {
                        LuaType::DocStringConst(s) | LuaType::StringConst(s) => {
                            result.push((*s).to_string().into());
                        }
                        LuaType::DocIntegerConst(i) | LuaType::IntegerConst(i) => {
                            result.push((*i).into());
                        }
                        LuaType::Ref(_) => {
                            stack.push(typ.clone());
                        }
                        _ => {}
                    }
                }
            }
            LuaType::Union(union_type) => {
                for typ in union_type.types() {
                    if let LuaType::Ref(_) = typ {
                        stack.push(typ.clone());
                    }
                }
            }
            LuaType::Ref(id) => {
                if let Some(type_decl) = db.get_type_index().get_type_decl(&id)
                    && type_decl.is_enum()
                {
                    let owner = LuaMemberOwner::Type(id.clone());
                    if let Some(members) = db.get_member_index().get_members(&owner) {
                        let is_enum_key = type_decl.is_enum_key();
                        for member in members {
                            if is_enum_key {
                                result.push(member.get_key().clone());
                            } else if let Some(typ) = db
                                .get_type_index()
                                .get_type_cache(&member.get_id().into())
                                .map(|it| it.as_type())
                            {
                                match typ {
                                    LuaType::DocStringConst(s) | LuaType::StringConst(s) => {
                                        result.push((*s).to_string().into());
                                    }
                                    LuaType::DocIntegerConst(i) | LuaType::IntegerConst(i) => {
                                        result.push((*i).into());
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    Some(result)
}

fn infer_tuple_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    tuple_type: &LuaTupleType,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let index_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let key = LuaMemberKey::from_index_key(db, cache, &index_key)?;
    match &key {
        LuaMemberKey::Integer(i) => {
            let index = if *i > 0 { *i - 1 } else { 0 };
            return match tuple_type.get_type(index as usize) {
                Some(typ) => Ok(typ.clone()),
                None => Err(InferFailReason::FieldNotFound),
            };
        }
        LuaMemberKey::ExprType(expr_type) => match expr_type.as_ref() {
            LuaType::IntegerConst(i) => {
                let index = if *i > 0 { *i - 1 } else { 0 };
                return match tuple_type.get_type(index as usize) {
                    Some(typ) => Ok(typ.clone()),
                    None => Err(InferFailReason::FieldNotFound),
                };
            }
            LuaType::Integer | LuaType::Number => {
                let mut result = TypeOps::union_all(db, tuple_type.get_types().to_vec());
                if tuple_type.get_types().is_empty() {
                    // Nothing contributed: pin the escape value, not the seed.
                    // `result` still flows through the `Nil` union below.
                    result = LuaType::Unknown;
                }

                let index_prefix_expr = match index_expr {
                    LuaIndexMemberExpr::TableField(_) => {
                        return Ok(result);
                    }
                    _ => index_expr.get_prefix_expr().ok_or(InferFailReason::None)?,
                };
                let maybe_iter_var = match &index_key {
                    LuaIndexKey::Expr(expr) => expr,
                    _ => return Ok(result),
                };
                if check_iter_var_range(db, cache, &maybe_iter_var, index_prefix_expr)
                    .unwrap_or(false)
                {
                    return Ok(result);
                }

                result = TypeOps::Union.apply(db, &result, &LuaType::Nil);
                return Ok(result);
            }
            _ => {}
        },
        _ => {}
    }

    Err(InferFailReason::FieldNotFound)
}

fn infer_object_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    object_type: &LuaObjectType,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let index_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let member_key = LuaMemberKey::from_index_key(db, cache, &index_key)?;
    if let Some(member_type) = object_type.get_field(&member_key) {
        return Ok(member_type.clone());
    }

    // todo
    let index_accesses = object_type.get_index_access();
    for (key, value) in index_accesses {
        let result = infer_index_metamethod(db, cache, &index_key, key, value);
        match result {
            Ok(typ) => {
                return Ok(typ);
            }
            Err(InferFailReason::FieldNotFound) => {}
            Err(err) => {
                return Err(err);
            }
        }
    }

    Err(InferFailReason::FieldNotFound)
}

fn infer_index_metamethod(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_key: &LuaIndexKey,
    key_type: &LuaType,
    value_type: &LuaType,
) -> InferResult {
    let access_key_type = index_key_access_type(db, cache, index_key)?;

    if check_type_compact(db, key_type, &access_key_type).is_ok() {
        return Ok(value_type.clone());
    }

    Err(InferFailReason::FieldNotFound)
}

fn index_key_access_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_key: &LuaIndexKey,
) -> InferResult {
    match index_key {
        LuaIndexKey::Name(name) => Ok(LuaType::StringConst(intern_smol_str(name.get_name_text()))),
        LuaIndexKey::String(s) => Ok(LuaType::StringConst(intern_smol_str(&s.get_value()))),
        LuaIndexKey::Integer(i) => {
            if let NumberResult::Int(index_value) = i.get_number_value() {
                Ok(LuaType::IntegerConst(index_value))
            } else {
                Err(InferFailReason::FieldNotFound)
            }
        }
        LuaIndexKey::Idx(i) => Ok(LuaType::IntegerConst(*i as i64)),
        LuaIndexKey::Expr(expr) => infer_expr(db, cache, expr.clone()),
    }
}

fn infer_union_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    union_type: &LuaUnionType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let installed_inherited_cache =
        if union_type.len() >= 4 && table_member_lookup_guard.inherited_cache.is_none() {
            table_member_lookup_guard.inherited_cache = Some(rustc_hash::FxHashMap::default());
            true
        } else {
            false
        };
    let prev_hoisted = if union_type.len() >= 2
        && table_member_lookup_guard
            .hoisted_access
            .as_ref()
            .is_none_or(|h| h.syntax_id != index_expr.get_syntax_id())
    {
        Some(
            table_member_lookup_guard
                .hoisted_access
                .replace(HoistedIndexAccess {
                    syntax_id: index_expr.get_syntax_id(),
                    index_key: index_expr.get_index_key(),
                    member_key: None,
                    member_key_or_unknown: None,
                    site_realm: None,
                }),
        )
    } else {
        None
    };
    let mut member_types = Vec::new();
    let mut meet_string = false;
    let mut missing_arm = false;
    let mut last_resolve_reason = None;
    for sub_type in union_type.types() {
        // Nothing is known about an unknown arm's fields, including whether
        // this one is missing.
        if sub_type.is_unknown() {
            member_types.push(LuaType::Unknown);
            continue;
        }
        if sub_type.is_string() {
            if meet_string {
                continue;
            }
            meet_string = true;
        }
        let result = if let LuaType::TableConst(inst) = sub_type {
            infer_table_member(
                db,
                cache,
                inst.clone(),
                index_expr.clone(),
                infer_guard,
                table_member_lookup_guard,
            )
        } else {
            infer_member_by_member_key_with_table_guard(
                db,
                cache,
                sub_type,
                index_expr.clone(),
                &infer_guard.fork(),
                table_member_lookup_guard,
            )
        };
        match result {
            Ok(typ) if !typ.is_never() => member_types.push(typ),
            Ok(_) => {}
            Err(InferFailReason::FieldNotFound | InferFailReason::None) => missing_arm = true,
            Err(reason) if reason.is_need_resolve() => last_resolve_reason = Some(reason),
            Err(reason) => {
                if let Some(prev) = prev_hoisted {
                    table_member_lookup_guard.hoisted_access = prev;
                }
                if installed_inherited_cache {
                    table_member_lookup_guard.inherited_cache = None;
                }
                return Err(reason);
            }
        }
    }
    if let Some(prev) = prev_hoisted {
        table_member_lookup_guard.hoisted_access = prev;
    }
    if installed_inherited_cache {
        table_member_lookup_guard.inherited_cache = None;
    }

    finish_union_member_inference(member_types, missing_arm, last_resolve_reason)
}

fn finish_union_member_inference(
    mut member_types: Vec<LuaType>,
    missing_arm: bool,
    last_resolve_reason: Option<InferFailReason>,
) -> InferResult {
    if member_types.is_empty() {
        return Err(last_resolve_reason.unwrap_or(InferFailReason::FieldNotFound));
    }
    if missing_arm {
        member_types.push(LuaType::Nil);
    }
    Ok(normalize_uninformative_member_union(LuaType::from_vec(
        member_types,
    )))
}

fn infer_merged_table_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    merged_table: &LuaMergedTableType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let mut member_types = Vec::new();
    let mut last_resolve_reason = InferFailReason::FieldNotFound;

    for component in merged_table.get_types() {
        match infer_member_by_member_key_with_table_guard(
            db,
            cache,
            component,
            index_expr.clone(),
            &infer_guard.fork(),
            table_member_lookup_guard,
        ) {
            Ok(typ) if !typ.is_never() => member_types.push(typ),
            Ok(_) => {}
            Err(InferFailReason::FieldNotFound | InferFailReason::None) => {}
            Err(reason) if reason.is_need_resolve() => last_resolve_reason = reason,
            Err(reason) => return Err(reason),
        }
    }

    if member_types.is_empty() {
        if let Ok(global_path_type) =
            infer_global_path_member(db, cache, index_expr.clone(), None, None)
        {
            return Ok(global_path_type);
        }
        return Err(last_resolve_reason);
    }

    // Components that are one slot (two literals of one global path) answer
    // identically; merging that answer with itself would fold a union of
    // rival tables into one table.
    member_types.dedup();
    if let [member_type] = member_types.as_slice() {
        return Ok(member_type.clone());
    }
    Ok(merge_open_table_types(db, member_types))
}

fn infer_intersection_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    intersection_type: &LuaIntersectionType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let mut result: Option<LuaType> = None;
    for member in intersection_type.get_types() {
        match infer_member_by_member_key_with_table_guard(
            db,
            cache,
            member,
            index_expr.clone(),
            &infer_guard.fork(),
            table_member_lookup_guard,
        ) {
            Ok(ty) => {
                result = Some(match result {
                    Some(prev) => intersect_member_types(db, prev, ty),
                    None => ty,
                });

                if matches!(result, Some(LuaType::Never)) {
                    break;
                }
            }
            Err(InferFailReason::FieldNotFound) => continue,
            Err(reason) => return Err(reason),
        }
    }

    result.ok_or(InferFailReason::FieldNotFound)
}

fn infer_generic_members_from_super_generics(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    type_decl_id: &LuaTypeDeclId,
    substitutor: &TypeSubstitutor,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> Option<LuaType> {
    let type_index = db.get_type_index();

    let type_decl = type_index.get_type_decl(type_decl_id)?;
    if !type_decl.is_class() {
        return None;
    };

    let type_decl_id = type_decl.get_id();
    if let Some(super_types) =
        cached_visible_super_types(db, cache, &type_decl_id, index_expr.get_position())
    {
        super_types.iter().find_map(|super_type| {
            let super_type = instantiate_type_generic(db, super_type, substitutor);
            match infer_member_by_member_key_with_table_guard(
                db,
                cache,
                &super_type,
                index_expr.clone(),
                &infer_guard.fork(),
                table_member_lookup_guard,
            ) {
                Ok(member_type) => Some(member_type),
                Err(InferFailReason::RecursiveInfer) => {
                    table_member_lookup_guard.saw_cycle = true;
                    None
                }
                Err(_) => None,
            }
        })
    } else {
        None
    }
}

fn infer_generic_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    generic_type: &LuaGenericType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let base_type = generic_type.get_base_type();

    let generic_params = generic_type.get_params();
    let substitutor = TypeSubstitutor::from_type_array(generic_params.clone());

    if let LuaType::Ref(base_type_decl_id) = &base_type {
        let type_index = db.get_type_index();
        if let Some(type_decl) = type_index.get_type_decl(base_type_decl_id)
            && type_decl.is_alias()
            && let Some(origin_type) = type_decl.get_alias_origin(db, Some(&substitutor))
        {
            return infer_member_by_member_key_with_table_guard(
                db,
                cache,
                &origin_type,
                index_expr,
                &infer_guard.fork(),
                table_member_lookup_guard,
            );
        }

        let result = infer_generic_members_from_super_generics(
            db,
            cache,
            base_type_decl_id,
            &substitutor,
            index_expr.clone(),
            infer_guard,
            table_member_lookup_guard,
        );
        if let Some(result) = result {
            return Ok(result);
        }
    }

    let member_type = infer_member_by_member_key_with_table_guard(
        db,
        cache,
        &base_type,
        index_expr,
        infer_guard,
        table_member_lookup_guard,
    )?;

    Ok(instantiate_type_generic(db, &member_type, &substitutor))
}

fn infer_instance_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    inst: &Arc<LuaInstanceType>,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let shared = shared_instance(inst) && !shared_reads_off();
    let context = table_member_lookup_guard.instance_context(inst);
    if shared
        && let Some(result) = table_member_lookup_guard.replay_settled_answer(&context, infer_guard)
    {
        table_member_lookup_guard.note_result(&result);
        return result;
    }
    if !shared {
        let result = infer_instance_member_walk(
            db,
            cache,
            inst,
            index_expr,
            infer_guard,
            table_member_lookup_guard,
        );
        table_member_lookup_guard.note_result(&result);
        return result;
    }
    table_member_lookup_guard.open_table_walk();
    if !table_member_lookup_guard.insert_instance(context.clone()) {
        table_member_lookup_guard.table_walks.pop();
        return Err(InferFailReason::FieldNotFound);
    }
    let prev_saw_cycle = std::mem::replace(&mut table_member_lookup_guard.saw_cycle, false);
    let result = infer_instance_member_walk(
        db,
        cache,
        inst,
        index_expr,
        infer_guard,
        table_member_lookup_guard,
    );
    let saw_recursive_class = table_member_lookup_guard.saw_cycle;
    table_member_lookup_guard.saw_cycle = prev_saw_cycle || saw_recursive_class;
    let walk = table_member_lookup_guard
        .table_walks
        .pop()
        .expect("instance member walk");
    table_member_lookup_guard.remove_instance(&context);
    table_member_lookup_guard.note_result(&result);
    table_member_lookup_guard.settle_table_answer(
        context,
        walk,
        result.clone(),
        saw_recursive_class,
    );
    result
}

fn shared_instance(inst: &LuaInstanceType) -> bool {
    matches!(inst.get_base(), LuaType::Union(_) | LuaType::Instance(_))
}

/// A metatable provides metamethods, never member reads: when an instance's
/// base is the very table bound as the instance's own metatable, the base is
/// not a member source for it — own members come from the instance's range
/// and inherited members resolve through the binding. The one exception is
/// the self-referential class idiom (`mt.__index = mt`), where the metatable's
/// declared fields are reachable through `__index` and stay member answers.
pub(crate) fn instance_base_is_own_metatable(db: &DbIndex, inst: &LuaInstanceType) -> bool {
    let LuaType::TableConst(table) = inst.get_base() else {
        return false;
    };
    let Some(metatable) = db.get_metatable_index().get(inst.get_range()) else {
        return false;
    };
    if metatable != table || metatable == inst.get_range() {
        return false;
    }
    !metatable_index_points_to_self(db, &metatable)
}

/// Whether any writer binds the metatable's `__index` to the metatable
/// itself, so its fields answer reads through the `__index` chain.
fn metatable_index_points_to_self(db: &DbIndex, metatable: &InFiled<TextRange>) -> bool {
    let Some(item) = db.get_member_index().get_member_item(
        &LuaMemberOwner::Element(metatable.clone()),
        &LuaMemberKey::metatable_index(),
    ) else {
        return false;
    };
    let points_to_self = |id: crate::db_index::LuaMemberId| {
        db.get_type_index().get_type_cache(&id.into()).is_some_and(
            |cache| matches!(cache.as_type(), LuaType::TableConst(index) if index == metatable),
        )
    };
    match item {
        LuaMemberIndexItem::One(id) => points_to_self(*id),
        LuaMemberIndexItem::Many(ids) => ids.iter().copied().any(points_to_self),
    }
}

fn infer_instance_member_walk(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    inst: &LuaInstanceType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let range = inst.get_range();
    let origin_type = inst.get_base();
    let previous_instance = (inst.get_kind() != crate::LuaInstanceKind::Shared).then(|| {
        table_member_lookup_guard
            .instance
            .replace(Arc::new(inst.clone()))
    });
    if inst.get_kind() != crate::LuaInstanceKind::Shared
        && let Some(field_param_ty) = infer_constructor_field_param(db, cache, inst, &index_expr)
    {
        let own_result = if table_member_lookup_guard.insert(range.clone()) {
            let res = infer_table_member_owner(
                db,
                cache,
                range.clone(),
                index_expr.clone(),
                table_member_lookup_guard,
            );
            table_member_lookup_guard.remove(range);
            res
        } else {
            Err(InferFailReason::FieldNotFound)
        };
        let own_type = match own_result {
            Ok(own_ty) => Ok(TypeOps::Union.apply(db, &own_ty, &field_param_ty)),
            Err(InferFailReason::FieldNotFound) => Ok(field_param_ty),
            Err(err) => Err(err),
        };
        // The call's argument describes an own value, not a guarantee of
        // presence. A nil slot still reads through the instance's prototype.
        let result = match own_type {
            Ok(own) if own.is_nullable() && !instance_base_is_own_metatable(db, inst) => {
                // The inner instance holds the shared constructor literal.
                // Skip that literal's generic initializer: the outer own
                // value is already specialized to this call's argument.
                let fallback_source = match origin_type {
                    LuaType::Instance(inner)
                        if inner.get_kind() == crate::LuaInstanceKind::Shared =>
                    {
                        inner.get_base()
                    }
                    other => other,
                };
                match infer_member_by_member_key_with_table_guard(
                    db,
                    cache,
                    fallback_source,
                    index_expr,
                    infer_guard,
                    table_member_lookup_guard,
                ) {
                    Ok(fallback) => Ok(read_through_to(db, &own, &fallback)),
                    Err(InferFailReason::FieldNotFound) => Ok(own),
                    Err(err) => Err(err),
                }
            }
            other => other,
        };
        if let Some(previous) = previous_instance {
            table_member_lookup_guard.instance = previous;
        }
        return result;
    }
    let base_result = if instance_base_is_own_metatable(db, inst) {
        Err(InferFailReason::FieldNotFound)
    } else {
        infer_member_by_member_key_with_table_guard(
            db,
            cache,
            origin_type,
            index_expr.clone(),
            infer_guard,
            table_member_lookup_guard,
        )
    };
    if let Some(previous) = previous_instance {
        table_member_lookup_guard.instance = previous;
    }
    match base_result {
        Ok(typ)
            if crate::db_index::is_informative_type(&typ)
                && own_member_defined_later(
                    db,
                    cache,
                    &LuaMemberOwner::Element(range.clone()),
                    &index_expr,
                    table_member_lookup_guard,
                ) =>
        {
            return Ok(typ);
        }
        Ok(typ) => {
            let own_result = if table_member_lookup_guard.insert(range.clone()) {
                let res = infer_table_member_owner(
                    db,
                    cache,
                    range.clone(),
                    index_expr.clone(),
                    table_member_lookup_guard,
                );
                table_member_lookup_guard.remove(range);
                res
            } else {
                Err(InferFailReason::FieldNotFound)
            };
            match own_result {
                Ok(table_type)
                    if index_expr
                        .get_index_key()
                        .is_some_and(|key| reads_through(db, cache, &key, &table_type)) =>
                {
                    return Ok(read_through_to(db, &table_type, &typ));
                }
                Ok(table_type) => {
                    return Ok(match TypeOps::Intersect.apply(db, &typ, &table_type) {
                        LuaType::Never if table_type.is_nullable() => {
                            let present = TypeOps::Remove.apply(db, &table_type, &LuaType::Nil);
                            TypeOps::Union.apply(db, &present, &typ)
                        }
                        LuaType::Never => table_type,
                        intersected => intersected,
                    });
                }
                Err(InferFailReason::FieldNotFound) => return Ok(typ),
                Err(err) => return Err(err),
            }
        }
        Err(InferFailReason::FieldNotFound) => {}
        Err(err) => return Err(err),
    }

    if inst.get_kind() == crate::LuaInstanceKind::Made
        && matches!(origin_type, LuaType::Ref(_) | LuaType::Def(_))
        && let Some(index_key) = index_expr.get_index_key()
        && let Ok(key) = table_member_lookup_guard.resolve_member_key_or_unknown(
            db,
            cache,
            &index_expr,
            &index_key,
        )
        && let Some(field) = resolve_dynamic_field_member(
            db,
            cache,
            &LuaType::TableConst(range.clone()),
            &key,
            Some(index_expr.get_position()),
        )?
        && !field.is_fallback
        && crate::db_index::is_informative_type(&field.typ)
    {
        return Ok(field.typ);
    }

    infer_table_member(
        db,
        cache,
        range.clone(),
        index_expr.clone(),
        infer_guard,
        table_member_lookup_guard,
    )
}

fn infer_constructor_field_param(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    inst: &LuaInstanceType,
    index_expr: &LuaIndexMemberExpr,
) -> Option<LuaType> {
    thread_local! {
        static ACTIVE_CALLS: std::cell::RefCell<rustc_hash::FxHashSet<(crate::FileId, rowan::TextRange)>> =
            std::cell::RefCell::default();
    }

    let table_range = match inst.get_base() {
        LuaType::TableConst(table) => table,
        LuaType::Instance(inner) => inner.get_range(),
        _ => return None,
    };
    let sig_id = db
        .get_signature_index()
        .get_table_constructor(table_range.file_id, table_range.value)?;
    let alias = db
        .get_signature_index()
        .get(&sig_id)?
        .instance_return_alias()?;
    let index_key = index_expr.get_index_key()?;
    let member_key = match index_key {
        LuaIndexKey::Name(name) => LuaMemberKey::name(name.get_name_text()),
        LuaIndexKey::String(s) => LuaMemberKey::name(s.get_value()),
        LuaIndexKey::Integer(i) => match i.get_number_value() {
            glua_parser::NumberResult::Int(v) => LuaMemberKey::Integer(v),
            _ => return None,
        },
        _ => return None,
    };
    let param_idx = alias
        .field_params
        .iter()
        .find_map(|(k, idx)| (k == &member_key).then_some(*idx))?;

    let call_range = inst.get_range();
    let guard_key = (call_range.file_id, call_range.value);
    if !ACTIVE_CALLS.with(|active| active.borrow_mut().insert(guard_key)) {
        return None;
    }

    let result = (|| {
        let call_expr = db
            .get_vfs()
            .syntax_tree_around(&call_range.file_id, call_range.value)?
            .get_red_root()
            .token_at_offset(call_range.value.start())
            .right_biased()?
            .parent_ancestors()
            .find_map(glua_parser::LuaCallExpr::cast)
            .filter(|c| c.get_range() == call_range.value)?;

        let mut foreign_cache;
        let call_cache = if call_range.file_id == cache.get_file_id() {
            cache
        } else {
            foreign_cache = LuaInferCache::new(call_range.file_id, cache.get_config().clone());
            &mut foreign_cache
        };
        let arg = if call_expr.is_colon_call() {
            match param_idx.checked_sub(1) {
                Some(idx) => call_expr.get_args_list()?.get_args().nth(idx),
                None => match call_expr.get_prefix_expr()? {
                    LuaExpr::IndexExpr(idx_expr) => idx_expr.get_prefix_expr(),
                    _ => return None,
                },
            }
        } else if let Some(prefix) = call_expr.get_prefix_expr()
            && matches!(
                infer_expr(db, call_cache, prefix.clone()).ok()?,
                LuaType::TableConst(_) | LuaType::Instance(_)
            )
        {
            match param_idx.checked_sub(1) {
                Some(idx) => call_expr.get_args_list()?.get_args().nth(idx),
                None => Some(prefix),
            }
        } else {
            call_expr.get_args_list()?.get_args().nth(param_idx)
        };

        let Some(arg) = arg else {
            let last = call_expr.get_args_list()?.get_args().last();
            return (!last
                .is_some_and(|l| crate::compilation::analyzer::expr_expands_to_fill_slots(&l)))
            .then_some(LuaType::Nil);
        };

        let inferred = infer_expr(db, call_cache, arg).ok()?;
        Some(match inferred {
            LuaType::Variadic(v) => v.get_type(0).cloned().unwrap_or(LuaType::Nil),
            other => other,
        })
    })();

    ACTIVE_CALLS.with(|active| active.borrow_mut().remove(&guard_key));
    result
}

#[derive(Default)]
struct OperatorLookupContext {
    custom_type_cache: Option<rustc_hash::FxHashMap<LuaTypeDeclId, InferResult>>,
    structure_cache: Option<rustc_hash::FxHashMap<LuaType, InferResult>>,
    saw_cycle: bool,
    table_key_cache: Option<Result<(LuaType, Option<LuaMemberKey>), InferFailReason>>,
}

pub fn infer_member_by_operator(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
) -> InferResult {
    let mut ctx = OperatorLookupContext::default();
    infer_member_by_operator_with_ctx(db, cache, prefix_type, index_expr, infer_guard, &mut ctx)
}

fn infer_member_by_operator_with_ctx(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type: &LuaType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    let shareable = infer_guard.total_depth() == 0;
    let nested_structure = match prefix_type {
        LuaType::Union(union) => union.types().any(is_nested_structure),
        LuaType::Instance(inst) => is_nested_structure(inst.get_base()),
        _ => false,
    };
    if shareable && nested_structure && ctx.structure_cache.is_none() {
        ctx.structure_cache = Some(rustc_hash::FxHashMap::default());
    }
    if shareable
        && let Some(cached) = ctx
            .structure_cache
            .as_ref()
            .and_then(|cache| cache.get(prefix_type))
    {
        return cached.clone();
    }
    let member_type = match &prefix_type {
        LuaType::Table => Ok(LuaType::Unknown),
        LuaType::TableConst(in_filed) => {
            infer_member_by_index_table(db, cache, in_filed, index_expr, ctx)
        }
        LuaType::Ref(decl_id) => {
            infer_member_by_index_custom_type(db, cache, decl_id, index_expr, infer_guard, ctx)
        }
        LuaType::Def(decl_id) => {
            infer_member_by_index_custom_type(db, cache, decl_id, index_expr, infer_guard, ctx)
        }
        LuaType::Array(array_type) => {
            infer_member_by_index_array(db, cache, array_type.get_base(), index_expr)
        }
        LuaType::Object(object) => infer_member_by_index_object(db, cache, object, index_expr),
        LuaType::MergedTable(merged_table) => infer_member_by_index_merged_table(
            db,
            cache,
            merged_table,
            index_expr,
            infer_guard,
            ctx,
        ),
        LuaType::Union(union) => {
            infer_member_by_index_union(db, cache, union, index_expr, infer_guard, ctx)
        }
        LuaType::Intersection(intersection) => infer_member_by_index_intersection(
            db,
            cache,
            intersection,
            index_expr,
            infer_guard,
            ctx,
        ),
        LuaType::Generic(generic) => {
            infer_member_by_index_generic(db, cache, generic, index_expr, infer_guard, ctx)
        }
        LuaType::TableGeneric(table_generic) => {
            infer_member_by_index_table_generic(db, cache, table_generic, index_expr)
        }
        LuaType::Instance(inst) => {
            if instance_base_is_own_metatable(db, inst) {
                Err(InferFailReason::FieldNotFound)
            } else {
                let base = inst.get_base();
                infer_member_by_operator_with_ctx(db, cache, base, index_expr, infer_guard, ctx)
            }
        }
        LuaType::ModuleRef(file_id) => {
            let module_info = db.get_module_index().get_module(*file_id);
            if let Some(module_info) = module_info {
                if let Some(export_type) = &module_info.export_type {
                    return infer_member_by_operator_with_ctx(
                        db,
                        cache,
                        export_type,
                        index_expr,
                        infer_guard,
                        ctx,
                    );
                } else {
                    return Err(InferFailReason::UnResolveModuleExport(*file_id));
                }
            }

            Err(InferFailReason::FieldNotFound)
        }
        _ => Err(InferFailReason::FieldNotFound),
    };
    let member_type =
        member_type.map(|member_type| substitute_member_self_type(db, member_type, prefix_type));
    if shareable
        && matches!(prefix_type, LuaType::Union(_) | LuaType::Instance(_))
        && let Some(cache) = ctx.structure_cache.as_mut()
    {
        cache.insert(prefix_type.clone(), member_type.clone());
    }
    member_type
}

fn is_nested_structure(typ: &LuaType) -> bool {
    match typ {
        LuaType::Union(union) => union
            .types()
            .any(|member| matches!(member, LuaType::Union(_) | LuaType::Instance(_))),
        LuaType::Instance(inst) => {
            matches!(inst.get_base(), LuaType::Union(_) | LuaType::Instance(_))
        }
        _ => false,
    }
}

fn infer_member_by_index_merged_table(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    merged_table: &LuaMergedTableType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    let mut member_types = Vec::new();
    let mut last_resolve_reason = InferFailReason::FieldNotFound;

    for component in merged_table.get_types() {
        match infer_member_by_operator_with_ctx(
            db,
            cache,
            component,
            index_expr.clone(),
            &infer_guard.fork(),
            ctx,
        ) {
            Ok(typ) if !typ.is_never() => member_types.push(typ),
            Ok(_) => {}
            Err(InferFailReason::FieldNotFound | InferFailReason::None) => {}
            Err(reason) if reason.is_need_resolve() => last_resolve_reason = reason,
            Err(reason) => return Err(reason),
        }
    }

    if member_types.is_empty() {
        if let Ok(global_path_type) =
            infer_global_path_member(db, cache, index_expr.clone(), None, None)
        {
            return Ok(global_path_type);
        }
        return Err(last_resolve_reason);
    }

    Ok(merge_open_table_types(db, member_types))
}

fn infer_global_path_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexMemberExpr,
    resolved_key: Option<LuaMemberKey>,
    source_min_position: Option<InFiled<TextSize>>,
) -> InferResult {
    let Some(prefix_expr) = index_expr.get_prefix_expr() else {
        return Err(InferFailReason::FieldNotFound);
    };
    let Some(prefix_path) = global_expr_access_path(db, cache.get_file_id(), &prefix_expr) else {
        return Err(InferFailReason::FieldNotFound);
    };

    let member_key = if let Some(resolved_key) = resolved_key {
        resolved_key
    } else {
        let index_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
        LuaMemberKey::from_index_key(db, cache, &index_key)?
    };

    let owner = LuaMemberOwner::GlobalPath(GlobalId::new(&prefix_path));
    let file_id = cache.get_file_id();
    let position = index_expr.get_position();
    let exact = resolve_global_path_member(
        db,
        cache,
        &owner,
        &member_key,
        position,
        source_min_position.as_ref(),
    );
    if matches!(exact, Err(InferFailReason::FieldNotFound))
        && matches!(member_key, LuaMemberKey::ExprType(_))
        && let Some(typ) = infer_owner_expr_key_member_type(
            db,
            &owner,
            &member_key,
            file_id,
            position,
            source_min_position.as_ref(),
        )?
    {
        return Ok(nullable_if_needed(db, typ));
    }
    exact
}

fn resolve_global_path_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    owner: &LuaMemberOwner,
    member_key: &LuaMemberKey,
    access_position: TextSize,
    source_min_position: Option<&InFiled<TextSize>>,
) -> InferResult {
    let file_id = cache.get_file_id();
    let Some(member_item) = db.get_member_index().get_member_item(owner, member_key) else {
        return Err(InferFailReason::FieldNotFound);
    };

    let mut visible_member_ids =
        member_item.visible_member_ids_with_realm_at_offset(db, &file_id, access_position);
    if let Some(source_min_position) = source_min_position {
        visible_member_ids.retain(|member_id| {
            source_survives_table_generation_cutoff(
                db,
                member_id.file_id,
                member_id.get_position(),
                source_min_position,
            )
        });
    }
    let visible_item = match visible_member_ids.as_slice() {
        [] => return Err(InferFailReason::FieldNotFound),
        [member_id] => LuaMemberIndexItem::One(*member_id),
        _ => LuaMemberIndexItem::Many(visible_member_ids.into_boxed_slice()),
    };
    let resolved = resolve_member_item_type(db, cache, &visible_item);
    if resolved.as_ref().is_ok_and(|typ| !typ.is_table()) {
        return resolved;
    }
    resolve_decl_backed_global_path_member_type(
        db,
        &visible_item,
        &file_id,
        member_key.clone(),
        Some(access_position),
    )
    .map_or(resolved, Ok)
}

pub(crate) fn global_expr_access_path(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
) -> Option<String> {
    global_rooted_access_path(db, file_id, expr)
        .or_else(|| pairs_iter_value_registry_path(db, file_id, expr))
}

fn global_rooted_access_path(db: &DbIndex, file_id: FileId, expr: &LuaExpr) -> Option<String> {
    if !expr_root_is_global(db, file_id, expr) {
        return None;
    }

    match expr {
        LuaExpr::NameExpr(name_expr) => name_expr.get_owner_access_path().map(Into::into),
        LuaExpr::IndexExpr(index_expr) => index_expr.get_owner_access_path().map(Into::into),
        _ => None,
    }
}

/// The registry path a `for _, v in pairs(REG)` value variable stands for.
///
/// Such a variable names *some* value of `REG`, never a particular one, which
/// is what the wildcard segment `REG.[]` means -- the bucket a `REG[k].field`
/// write already files under. Resolving it from the syntax keeps the answer
/// independent of how far inference had run, which a prefix-type lookup cannot
/// promise.
///
/// The source must be a name or index path rooted in a global.
/// `get_owner_access_path` walks through calls, so `pairs(player.GetAll())`
/// would otherwise file `Player` members onto `player.GetAll.[]`.
pub(crate) fn pairs_iter_value_registry_path(
    db: &DbIndex,
    file_id: FileId,
    expr: &LuaExpr,
) -> Option<String> {
    let LuaExpr::NameExpr(name_expr) = expr else {
        return None;
    };
    let source = for_range_pairs_source_for_var(db, file_id, name_expr, 1)?;
    if !matches!(
        source.source_expr,
        LuaExpr::NameExpr(_) | LuaExpr::IndexExpr(_)
    ) {
        return None;
    }
    let path = global_rooted_access_path(db, file_id, &source.source_expr)?;
    Some(format!("{path}.[]"))
}

fn expr_root_is_global(db: &DbIndex, file_id: FileId, expr: &LuaExpr) -> bool {
    let Some(root_name) = expr_root_name(expr) else {
        return false;
    };

    let Some(decl_id) = db
        .get_reference_index()
        .get_var_reference_decl(&file_id, root_name.get_range())
    else {
        return true;
    };

    db.get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.is_global() || decl.is_module_scoped())
}

fn expr_root_name(expr: &LuaExpr) -> Option<LuaNameExpr> {
    match expr {
        LuaExpr::NameExpr(name_expr) => Some(name_expr.clone()),
        LuaExpr::IndexExpr(index_expr) => {
            let prefix_expr = index_expr.get_prefix_expr()?;
            expr_root_name(&prefix_expr)
        }
        _ => None,
    }
}

fn infer_member_by_index_table(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    table_range: &InFiled<TextRange>,
    index_expr: LuaIndexMemberExpr,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    let metatable = db.get_metatable_index().get(table_range);
    match metatable {
        Some(metatable) => {
            let meta_owner = LuaOperatorOwner::Table(metatable.clone());
            let operator_ids = db
                .get_operator_index()
                .get_operators(&meta_owner, LuaOperatorMetaMethod::Index)
                .ok_or(InferFailReason::FieldNotFound)?;

            let index_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;

            for operator_id in operator_ids {
                let operator = db
                    .get_operator_index()
                    .get_operator(operator_id)
                    .ok_or(InferFailReason::None)?;
                let operand = operator.get_operand(db);
                let return_type = operator.get_result(db)?;
                if let Ok(typ) =
                    infer_index_metamethod(db, cache, &index_key, &operand, &return_type)
                {
                    return Ok(typ);
                }
            }
        }
        None => {
            let (key_type, access_key) = match ctx.table_key_cache.as_ref() {
                Some(Ok((key_type, access_key))) => (key_type, access_key),
                Some(Err(err)) => return Err(err.clone()),
                None => {
                    let computed =
                        (|| -> Result<(LuaType, Option<LuaMemberKey>), InferFailReason> {
                            let index_key =
                                index_expr.get_index_key().ok_or(InferFailReason::None)?;
                            let key_type = index_key_access_type(db, cache, &index_key)?;
                            let access_key =
                                LuaMemberKey::from_index_key_or_unknown(db, cache, &index_key).ok();
                            Ok((key_type, access_key))
                        })();
                    let slot = ctx.table_key_cache.insert(computed);
                    match slot {
                        Ok((key_type, access_key)) => (&*key_type, &*access_key),
                        Err(err) => return Err(err.clone()),
                    }
                }
            };
            let owner = LuaMemberOwner::Element(table_range.clone());
            let member_index = db.get_member_index();
            let source_min_position = (member_index.canonical_owner(owner.clone()) != owner)
                .then(|| InFiled::new(table_range.file_id, table_range.value.start()));
            let members = match access_key {
                Some(key @ (LuaMemberKey::Name(_) | LuaMemberKey::Integer(_))) => member_index
                    .get_members_with_key(&owner, key)
                    .map(|mut candidates| {
                        candidates.extend(
                            member_index
                                .get_expr_key_members(&owner)
                                .unwrap_or_default(),
                        );
                        candidates
                    }),
                _ => member_index.get_members(&owner),
            };
            if let Some(mut members) = members {
                if members.len() > 1 {
                    members.sort_by(|a, b| a.get_key().cmp(b.get_key()));
                }
                let mut slots = MatchedSlots::default();
                let mut matched_inferred_index_key = false;
                let matcher = crate::semantic::member::AccessKeyMatcher::new(key_type);
                for member in members {
                    if !matcher.matches(db, member.get_key()) {
                        continue;
                    }
                    let Some(item) = member_index.get_member_item(&owner, member.get_key()) else {
                        continue;
                    };
                    let read = resolve_member_item_with_realm(
                        db,
                        item,
                        cache.get_file_id(),
                        Some(index_expr.get_position()),
                        source_min_position.as_ref(),
                    );
                    matched_inferred_index_key |=
                        read.is_ok() && is_inferred_index_member_key(member.get_key());
                    slots.add(read);
                }

                let member_types = slots.types(db)?;
                if !member_types.is_empty() {
                    let mut result_type = TypeOps::union_all(db, member_types);
                    if table_index_result_may_be_nil(
                        db,
                        cache.get_file_id(),
                        key_type,
                        matched_inferred_index_key,
                    ) {
                        result_type = TypeOps::Union.apply(db, &result_type, &LuaType::Nil);
                    }

                    return Ok(result_type);
                }
            }
        }
    }

    Err(InferFailReason::FieldNotFound)
}

fn table_index_result_may_be_nil(
    db: &DbIndex,
    file_id: FileId,
    key_type: &LuaType,
    matched_inferred_index_key: bool,
) -> bool {
    matches!(
        key_type,
        LuaType::String | LuaType::Number | LuaType::Integer
    ) || (db.get_file_emmyrc(file_id).strict.array_index
        && matched_inferred_index_key
        && is_numeric_access_key_type(key_type))
}

fn is_numeric_access_key_type(key_type: &LuaType) -> bool {
    matches!(
        key_type,
        LuaType::Integer | LuaType::Number | LuaType::IntegerConst(_) | LuaType::DocIntegerConst(_)
    )
}

fn is_inferred_index_member_key(key: &LuaMemberKey) -> bool {
    matches!(key, LuaMemberKey::ExprType(_))
}

/// Whether every write of `key` on `owner` is a table constructor field keyed
/// by the same local the read uses, with no reassignment that can precede
/// either access: the table holds that key from the start.
fn constructed_under_the_reads_key(
    db: &DbIndex,
    file_id: FileId,
    owner: &LuaMemberOwner,
    key: &LuaMemberKey,
    index_key: &LuaIndexKey,
) -> bool {
    let LuaIndexKey::Expr(LuaExpr::NameExpr(read_key)) = index_key else {
        return false;
    };
    let Some(file_refs) = db.get_reference_index().get_local_reference(&file_id) else {
        return false;
    };
    let Some(decl_id) = file_refs.get_decl_id(&read_key.get_range()) else {
        return false;
    };
    let Some(refs) = file_refs.get_decl_references(&decl_id) else {
        return false;
    };
    let straight_line = if refs.is_written_after_declaration(decl_id.position) {
        let Some(read_stat) = read_key.ancestors::<LuaStat>().next() else {
            return false;
        };
        let Some(block) = read_stat.syntax().parent().and_then(LuaBlock::cast) else {
            return false;
        };
        let read = read_stat.get_range();
        let writes = || {
            refs.cells
                .iter()
                .filter(|cell| cell.is_write && cell.range.start() != decl_id.position)
        };
        // Lexically later writes are not generally later executions. Only
        // relax the immutable rule for plain siblings in one invocation
        // block, with the binding declared in that block and no jumps.
        if writes().any(|cell| cell.range.start() < read.end())
            || !block.syntax().parent().is_some_and(|parent| {
                LuaChunk::can_cast(parent.kind().into())
                    || LuaClosureExpr::can_cast(parent.kind().into())
            })
        {
            return false;
        }
        // We inspect other statements in this file only for the mutable-key
        // case. Record text so an introduced jump cannot keep the old proof.
        if db.get_vfs().get_syntax_tree(&file_id).is_none()
            || block
                .syntax()
                .descendants()
                .filter_map(LuaStat::cast)
                .any(|stat| matches!(stat, LuaStat::GotoStat(_) | LuaStat::LabelStat(_)))
            || !block.get_stats().any(|stat| {
                matches!(stat, LuaStat::LocalStat(local)
                    if local.get_range().end() <= read.start()
                        && local.get_range().contains(decl_id.position))
            })
            || writes().any(|cell| {
                !block.get_stats().any(|stat| {
                    matches!(stat, LuaStat::AssignStat(assign)
                    if assign.get_range().start() >= read.end()
                        && assign.get_var_and_expr_list().0.iter().any(|var|
                            matches!(var, glua_parser::LuaVarExpr::NameExpr(name)
                                if name.get_range() == cell.range)))
                })
            })
        {
            return false;
        }
        Some((block.get_range(), read.start()))
    } else {
        None
    };
    let Some(item) = db.get_member_index().get_member_item(owner, key) else {
        return false;
    };
    item.member_ids_slice().iter().all(|member_id| {
        if member_id.file_id != file_id {
            return false;
        }
        let Some(root) = db
            .get_vfs()
            .syntax_tree_around(&member_id.file_id, member_id.get_syntax_id().get_range())
        else {
            return false;
        };
        member_id
            .get_syntax_id()
            .to_node_from_root(&root.get_red_root())
            .and_then(glua_parser::LuaTableField::cast)
            .and_then(|field| {
                if let Some((block, read_start)) = straight_line {
                    let stat = field.ancestors::<LuaStat>().next()?;
                    if stat.get_range().end() > read_start
                        || stat.syntax().parent().and_then(LuaBlock::cast)?.get_range() != block
                    {
                        return None;
                    }
                }
                match field.get_field_key()? {
                    LuaIndexKey::Expr(LuaExpr::NameExpr(name)) => {
                        file_refs.get_decl_id(&name.get_range())
                    }
                    _ => None,
                }
            })
            == Some(decl_id)
    })
}

/// Whether a member key is a non-constant numeric index (`integer`/`number`),
/// as opposed to a constant `[n]`. Used to decide when to fall back to a
/// `TableConst`'s unioned array element base.
fn dynamic_numeric_index_key(key: &LuaMemberKey) -> bool {
    matches!(
        key,
        LuaMemberKey::ExprType(typ) if matches!(typ.as_ref(), LuaType::Integer | LuaType::Number)
    )
}

/// Resolve the array element base of a shaped sequential `TableConst` by
/// unioning the *resolved* types of its integer-keyed members.
///
/// Unlike [`crate::table_const_array_base`] (which reads the type cache and may
/// see `Unknown` mid-analysis), this resolves each member via
/// `resolve_type_with_realm_at_offset` so dynamic indexing (`t[i]`) stays
/// precise even when the member's cache is not yet populated — e.g. when the
/// table is reached through a `MergedTable`/`Union` component.
///
/// Returns:
/// - `Ok(None)` when there are no integer members (caller falls back).
/// - `Err(reason)` when a member is not yet resolvable, so the inference engine
///   reschedules instead of silently degrading to `Unknown`.
fn resolve_table_const_array_base(
    db: &DbIndex,
    cache: &LuaInferCache,
    owner: &LuaMemberOwner,
    position: TextSize,
    source_min_position: Option<&InFiled<TextSize>>,
) -> Result<Option<LuaType>, InferFailReason> {
    // Only true shaped sequential table literals should receive array-like
    // treatment. Mixed/object literals with integer-keyed members must not
    // fall back to an array element union.
    if let LuaMemberOwner::Element(range) = owner {
        if !crate::is_table_const_shaped_array(db, range) {
            return Ok(None);
        }
    }

    let Some(members) = db.get_member_index().get_members(owner) else {
        return Ok(None);
    };
    let mut widened_types = Vec::new();
    for member in members {
        if !matches!(member.get_key(), LuaMemberKey::Integer(_)) {
            continue;
        }
        let member_type = match db
            .get_member_index()
            .get_member_item(owner, member.get_key())
        {
            Some(item) => match resolve_member_item_with_realm(
                db,
                item,
                cache.get_file_id(),
                Some(position),
                source_min_position,
            ) {
                Ok(member_type) => member_type,
                Err(InferFailReason::FieldNotFound) => continue,
                Err(reason) => return Err(reason),
            },
            None => LuaType::Unknown,
        };
        let widened = match &member_type {
            LuaType::IntegerConst(int) => LuaType::DocIntegerConst(*int),
            LuaType::FloatConst(_) => LuaType::Number,
            LuaType::StringConst(s) => LuaType::DocStringConst(s.clone()),
            _ => member_type,
        };
        widened_types.push(widened);
    }

    Ok((!widened_types.is_empty()).then(|| TypeOps::union_all(db, widened_types)))
}

fn infer_member_by_index_custom_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type_id: &LuaTypeDeclId,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    if let Some(cached) = ctx
        .custom_type_cache
        .as_ref()
        .and_then(|map| map.get(prefix_type_id))
    {
        return cached.clone();
    }
    let prev_saw_cycle = std::mem::replace(&mut ctx.saw_cycle, false);
    let result = infer_member_by_index_custom_type_uncached(
        db,
        cache,
        prefix_type_id,
        index_expr,
        infer_guard,
        ctx,
    );
    let hit_cycle = ctx.saw_cycle || matches!(result, Err(InferFailReason::RecursiveInfer));
    ctx.saw_cycle = prev_saw_cycle || hit_cycle;
    if !hit_cycle && let Some(map) = ctx.custom_type_cache.as_mut() {
        map.insert(prefix_type_id.clone(), result.clone());
    }
    result
}

fn infer_member_by_index_custom_type_uncached(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    prefix_type_id: &LuaTypeDeclId,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    infer_guard.check(prefix_type_id)?;
    let type_index = db.get_type_index();
    let type_decl = type_index
        .get_type_decl(prefix_type_id)
        .ok_or(InferFailReason::None)?;
    if type_decl.is_alias() {
        if let Some(origin_type) = type_decl.get_alias_origin(db, None) {
            return infer_member_by_operator_with_ctx(
                db,
                cache,
                &origin_type,
                index_expr,
                infer_guard,
                ctx,
            );
        }
        return Err(InferFailReason::None);
    }

    let index_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    if let Some(index_operator_ids) = db
        .get_operator_index()
        .get_operators(&prefix_type_id.clone().into(), LuaOperatorMetaMethod::Index)
    {
        for operator_id in index_operator_ids {
            let operator = db
                .get_operator_index()
                .get_operator(operator_id)
                .ok_or(InferFailReason::None)?;
            let operand = operator.get_operand(db);
            let return_type = operator.get_result(db)?;
            let typ = infer_index_metamethod(db, cache, &index_key, &operand, &return_type);
            if let Ok(typ) = typ {
                return Ok(typ);
            }
        }
    }

    if type_decl.is_class()
        && let Some(super_types) =
            cached_visible_super_types(db, cache, prefix_type_id, index_expr.get_position())
    {
        for super_type in super_types.iter() {
            let result = infer_member_by_operator_with_ctx(
                db,
                cache,
                super_type,
                index_expr.clone(),
                &infer_guard.fork(),
                ctx,
            );
            match result {
                Ok(member_type) => {
                    return Ok(member_type);
                }
                Err(InferFailReason::FieldNotFound)
                | Err(InferFailReason::None)
                | Err(InferFailReason::RecursiveInfer) => {}
                Err(err) => return Err(err),
            }
        }
    }

    let prefix_ref = LuaType::Ref(prefix_type_id.clone());
    if let Some(index_function) = code_index_function(db, &prefix_ref)
        && let Some(typ) = function_index::infer_function_index_member(
            db,
            Some(&prefix_ref),
            &index_function,
            &index_key,
        )
    {
        return Ok(typ);
    }

    Err(InferFailReason::FieldNotFound)
}

fn infer_member_by_index_array(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    base: &LuaType,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let member_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let expression_type = if db.get_file_emmyrc(cache.get_file_id()).strict.array_index {
        TypeOps::Union.apply(db, base, &LuaType::Nil)
    } else {
        base.clone()
    };
    if member_key.is_integer() {
        return Ok(expression_type);
    } else if member_key.is_expr() {
        let expr = member_key.get_expr().ok_or(InferFailReason::None)?;
        let expr_type = infer_expr(db, cache, expr.clone())?;
        if check_type_compact(db, &LuaType::Number, &expr_type).is_ok() {
            return Ok(expression_type);
        }
    }

    Err(InferFailReason::FieldNotFound)
}

fn infer_member_by_index_object(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    object: &LuaObjectType,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let member_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let access_member_type = object.get_index_access();
    if member_key.is_expr() {
        let expr = member_key.get_expr().ok_or(InferFailReason::None)?;
        let expr_type = infer_expr(db, cache, expr.clone())?;
        for (key, field) in access_member_type {
            if type_check::check_type_compact(db, key, &expr_type).is_ok() {
                return Ok(field.clone());
            }
        }
    }

    Err(InferFailReason::FieldNotFound)
}

fn can_resolve_member_by_operator(typ: &LuaType) -> bool {
    matches!(
        typ,
        LuaType::Table
            | LuaType::TableConst(_)
            | LuaType::Ref(_)
            | LuaType::Def(_)
            | LuaType::Array(_)
            | LuaType::Object(_)
            | LuaType::MergedTable(_)
            | LuaType::Union(_)
            | LuaType::Intersection(_)
            | LuaType::Generic(_)
            | LuaType::TableGeneric(_)
            | LuaType::Instance(_)
            | LuaType::ModuleRef(_)
    )
}

fn infer_member_by_index_union(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    union: &LuaUnionType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    let installed_custom_cache = if union.len() >= 4 && ctx.custom_type_cache.is_none() {
        ctx.custom_type_cache = Some(rustc_hash::FxHashMap::default());
        true
    } else {
        false
    };
    let mut member_types = Vec::new();
    let mut saw_match = false;
    for member in union.types() {
        if !can_resolve_member_by_operator(member) {
            continue;
        }
        let result = infer_member_by_operator_with_ctx(
            db,
            cache,
            member,
            index_expr.clone(),
            &infer_guard.fork(),
            ctx,
        );
        match result {
            Ok(typ) => {
                saw_match = true;
                member_types.push(typ);
            }
            Err(InferFailReason::FieldNotFound) => {}
            Err(err) => {
                if installed_custom_cache {
                    ctx.custom_type_cache = None;
                }
                return Err(err);
            }
        }
    }
    if installed_custom_cache {
        ctx.custom_type_cache = None;
    }

    if !saw_match {
        return Err(InferFailReason::FieldNotFound);
    }

    Ok(normalize_uninformative_member_union(TypeOps::union_all(
        db,
        member_types,
    )))
}

fn normalize_uninformative_member_union(typ: LuaType) -> LuaType {
    let LuaType::Union(union) = &typ else {
        return typ;
    };
    let mut has_any = false;
    let mut has_nil = false;
    for member in union.types() {
        match member {
            LuaType::Any => has_any = true,
            LuaType::Nil => has_nil = true,
            LuaType::Unknown => {}
            _ => return typ,
        }
    }
    if !has_any {
        return typ;
    }
    if has_nil {
        nullable_any_type()
    } else {
        LuaType::Any
    }
}

fn infer_member_by_index_intersection(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    intersection: &LuaIntersectionType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    let mut result: Option<LuaType> = None;
    for member in intersection.get_types() {
        match infer_member_by_operator_with_ctx(
            db,
            cache,
            member,
            index_expr.clone(),
            &infer_guard.fork(),
            ctx,
        ) {
            Ok(ty) => {
                result = Some(match result {
                    Some(prev) => intersect_member_types(db, prev, ty),
                    None => ty,
                });

                if matches!(result, Some(LuaType::Never)) {
                    break;
                }
            }
            Err(InferFailReason::FieldNotFound) => continue,
            Err(reason) => return Err(reason),
        }
    }

    result.ok_or(InferFailReason::FieldNotFound)
}

fn infer_member_by_index_generic(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    generic: &LuaGenericType,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    ctx: &mut OperatorLookupContext,
) -> InferResult {
    let base_type = generic.get_base_type();
    let type_decl_id = if let LuaType::Ref(id) = base_type {
        id
    } else {
        return Err(InferFailReason::None);
    };
    let generic_params = generic.get_params();
    let substitutor = TypeSubstitutor::from_type_array(generic_params.clone());
    let type_index = db.get_type_index();
    let type_decl = type_index
        .get_type_decl(&type_decl_id)
        .ok_or(InferFailReason::None)?;
    if type_decl.is_alias() {
        if let Some(origin_type) = type_decl.get_alias_origin(db, Some(&substitutor)) {
            return infer_member_by_operator_with_ctx(
                db,
                cache,
                &instantiate_type_generic(db, &origin_type, &substitutor),
                index_expr.clone(),
                &infer_guard.fork(),
                ctx,
            );
        }
        return Err(InferFailReason::None);
    }

    let member_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let operator_index = db.get_operator_index();
    if let Some(index_operator_ids) =
        operator_index.get_operators(&type_decl_id.clone().into(), LuaOperatorMetaMethod::Index)
    {
        for index_operator_id in index_operator_ids {
            let index_operator = operator_index
                .get_operator(index_operator_id)
                .ok_or(InferFailReason::None)?;
            let operand = index_operator.get_operand(db);
            let instianted_operand = instantiate_type_generic(db, &operand, &substitutor);
            let return_type =
                instantiate_type_generic(db, &index_operator.get_result(db)?, &substitutor);

            let result =
                infer_index_metamethod(db, cache, &member_key, &instianted_operand, &return_type);

            match result {
                Ok(member_type) => {
                    if !member_type.is_nil() {
                        return Ok(member_type);
                    }
                }
                Err(InferFailReason::FieldNotFound) => {}
                Err(err) => return Err(err),
            }
        }
    }

    if let Some(supers) =
        cached_visible_super_types(db, cache, &type_decl_id, index_expr.get_position())
    {
        for super_type in supers.iter() {
            let result = infer_member_by_operator_with_ctx(
                db,
                cache,
                &instantiate_type_generic(db, super_type, &substitutor),
                index_expr.clone(),
                &infer_guard.fork(),
                ctx,
            );
            match result {
                Ok(member_type) => {
                    return Ok(member_type);
                }
                Err(InferFailReason::FieldNotFound)
                | Err(InferFailReason::None)
                | Err(InferFailReason::RecursiveInfer) => {}
                Err(err) => return Err(err),
            }
        }
    }

    Err(InferFailReason::FieldNotFound)
}

fn infer_member_by_index_table_generic(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    table_params: &[LuaType],
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    if table_params.len() != 2 {
        return Err(InferFailReason::None);
    }

    let index_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let key_type = &table_params[0];
    let value_type = &table_params[1];
    infer_index_metamethod(db, cache, &index_key, key_type, value_type)
}

fn infer_global_field_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let member_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let name = match &member_key {
        LuaIndexKey::Name(name) => Cow::Borrowed(name.get_name_text()),
        LuaIndexKey::String(string) => Cow::Owned(string.get_value()),
        _ => return Err(InferFailReason::None),
    };
    infer_global_type_cached(db, cache, Some(index_expr.get_position()), &name)
}

fn infer_namespace_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    ns: &str,
    index_expr: LuaIndexMemberExpr,
) -> InferResult {
    let index_key = index_expr.get_index_key().ok_or(InferFailReason::None)?;
    let member_key = LuaMemberKey::from_index_key(db, cache, &index_key)?;

    if let Some(member_item) = db
        .get_member_index()
        .get_member_item(&LuaMemberOwner::GlobalPath(GlobalId::new(ns)), &member_key)
    {
        let resolved = member_item.resolve_type_with_realm(db, &cache.get_file_id());
        if resolved.is_ok() {
            return resolved;
        }

        if let Some(module_decl_type) = resolve_decl_backed_global_path_member_type(
            db,
            member_item,
            &cache.get_file_id(),
            member_key.clone(),
            None,
        ) {
            return Ok(module_decl_type);
        }

        return resolved;
    }

    let (name, segment) = match member_key {
        LuaMemberKey::Name(name) => (name.to_string(), glua_parser::path_segment(&name)),
        LuaMemberKey::Integer(i) => (i.to_string(), SmolStr::new(i.to_string())),
        _ => return Err(InferFailReason::None),
    };

    let type_id = LuaTypeDeclId::global(&format!("{ns}.{name}"));
    if db.get_type_index().get_type_decl(&type_id).is_some() {
        return Ok(LuaType::Def(type_id));
    }

    Ok(LuaType::Namespace(
        SmolStr::new(format!("{ns}.{segment}")).into(),
    ))
}

fn get_expr_member_key(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    expr: &LuaExpr,
) -> Option<Vec<LuaMemberKey>> {
    let expr_type = infer_expr(db, cache, expr.clone()).ok()?;
    let mut visited = FxHashSet::default();
    let mut stack = Vec::new();
    match expr_type {
        LuaType::StringConst(name) | LuaType::DocStringConst(name) => {
            return Some(vec![LuaMemberKey::Name(name)]);
        }
        LuaType::IntegerConst(i) | LuaType::DocIntegerConst(i) => {
            return Some(vec![LuaMemberKey::Integer(i)]);
        }
        LuaType::TableConst(_) | LuaType::Tuple(_) => {
            return Some(vec![LuaMemberKey::ExprType(Box::new(expr_type))]);
        }
        LuaType::Call(alias_call) => {
            if alias_call.get_call_kind() != LuaAliasCallKind::KeyOf {
                return Some(Vec::new());
            }
            let operands = alias_call.get_operands();
            if operands.len() != 1 {
                return Some(Vec::new());
            }
            let Some(members) = get_keyof_members(db, &operands[0]) else {
                return Some(Vec::new());
            };
            let mut keys: Vec<_> = members.into_iter().map(|member| member.key).collect();
            keys.sort();
            keys.dedup();
            return Some(keys);
        }
        LuaType::Union(ref union_typ) => {
            let mut single_key: Option<LuaMemberKey> = None;
            let mut needs_walk = false;
            for t in union_typ.types() {
                match t {
                    LuaType::StringConst(name) | LuaType::DocStringConst(name) => {
                        let key = LuaMemberKey::Name(name.clone());
                        if let Some(ref existing) = single_key {
                            if existing != &key {
                                needs_walk = true;
                                break;
                            }
                        } else {
                            single_key = Some(key);
                        }
                    }
                    LuaType::IntegerConst(i) | LuaType::DocIntegerConst(i) => {
                        let key = LuaMemberKey::Integer(*i);
                        if let Some(ref existing) = single_key {
                            if existing != &key {
                                needs_walk = true;
                                break;
                            }
                        } else {
                            single_key = Some(key);
                        }
                    }
                    LuaType::Call(_)
                    | LuaType::MultiLineUnion(_)
                    | LuaType::Union(_)
                    | LuaType::TableConst(_)
                    | LuaType::Tuple(_)
                    | LuaType::Ref(_) => {
                        needs_walk = true;
                        break;
                    }
                    _ => {}
                }
            }
            if !needs_walk {
                return Some(match single_key {
                    Some(key) => vec![key],
                    None => Vec::new(),
                });
            }
            stack.push(expr_type);
        }
        LuaType::MultiLineUnion(_) => {
            stack.push(expr_type);
        }
        LuaType::Ref(id) => {
            let Some(type_decl) = db.get_type_index().get_type_decl(&id) else {
                return Some(Vec::new());
            };
            if type_decl.is_alias() {
                if let Some(origin_type) = type_decl.get_alias_origin(db, None) {
                    if origin_type == LuaType::Ref(id.clone()) {
                        return Some(Vec::new());
                    }
                    visited.insert(LuaType::Ref(id));
                    stack.push(origin_type);
                } else {
                    return Some(vec![LuaMemberKey::ExprType(Box::new(LuaType::Ref(id)))]);
                }
            } else if type_decl.is_enum() {
                return Some(vec![LuaMemberKey::ExprType(Box::new(LuaType::Ref(id)))]);
            } else {
                return Some(Vec::new());
            }
        }
        _ => return Some(Vec::new()),
    }

    let mut keys: FxHashSet<LuaMemberKey> = FxHashSet::default();
    while let Some(current_type) = stack.pop() {
        if !visited.insert(current_type.clone()) {
            continue;
        }
        match &current_type {
            LuaType::StringConst(name) | LuaType::DocStringConst(name) => {
                keys.insert(LuaMemberKey::Name(name.clone()));
            }
            LuaType::IntegerConst(i) | LuaType::DocIntegerConst(i) => {
                keys.insert(LuaMemberKey::Integer(*i));
            }
            LuaType::Call(alias_call) => {
                if alias_call.get_call_kind() == LuaAliasCallKind::KeyOf {
                    let operands = alias_call.get_operands();
                    if operands.len() == 1 {
                        if let Some(members) = get_keyof_members(db, &operands[0]) {
                            keys.extend(members.into_iter().map(|member| member.key));
                        }
                    }
                }
            }
            LuaType::MultiLineUnion(multi_union) => {
                for (typ, _) in multi_union.get_unions() {
                    if !visited.contains(typ) {
                        stack.push(typ.clone());
                    }
                }
            }
            LuaType::Union(union_typ) => {
                for t in union_typ.types() {
                    if !visited.contains(t) {
                        stack.push(t.clone());
                    }
                }
            }
            LuaType::TableConst(_) | LuaType::Tuple(_) => {
                keys.insert(LuaMemberKey::ExprType(Box::new(current_type.clone())));
            }
            LuaType::Ref(id) => {
                if let Some(type_decl) = db.get_type_index().get_type_decl(id) {
                    if type_decl.is_alias() {
                        if let Some(origin_type) = type_decl.get_alias_origin(db, None) {
                            if !visited.contains(&origin_type) {
                                stack.push(origin_type);
                            }
                            continue;
                        }
                    }
                    if type_decl.is_enum() || type_decl.is_alias() {
                        keys.insert(LuaMemberKey::ExprType(Box::new(current_type.clone())));
                    }
                }
            }
            _ => {}
        }
    }

    let mut keys: Vec<_> = keys.into_iter().collect();
    keys.sort();
    Some(keys)
}

fn infer_tpl_ref_member(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    generic: &GenericTpl,
    index_expr: LuaIndexMemberExpr,
    infer_guard: &InferGuardRef,
    table_member_lookup_guard: &mut TableMemberLookupGuard,
) -> InferResult {
    let extend_type = get_tpl_ref_extend_type(
        db,
        cache,
        &LuaType::TplRef(generic.clone().into()),
        index_expr
            .get_index_expr()
            .ok_or(InferFailReason::None)?
            .get_prefix_expr()
            .ok_or(InferFailReason::None)?,
        0,
    )
    .ok_or(InferFailReason::None)?;
    infer_member_by_member_key_with_table_guard(
        db,
        cache,
        &extend_type,
        index_expr.clone(),
        infer_guard,
        table_member_lookup_guard,
    )
}

#[cfg(test)]
mod union_member_tests {
    use glua_parser::{LuaAstNode, LuaExpr, LuaIndexExpr};
    use rowan::TextSize;

    use super::{finish_union_member_inference, normalize_uninformative_member_union};
    use crate::{Emmyrc, FileId, InferFailReason, LuaDeclId, LuaType, VirtualWorkspace};

    #[test]
    fn inferred_member_union_collapses_only_uninformative_arms() {
        let nullable_any =
            LuaType::from_vec_structural(vec![LuaType::Nil, LuaType::Unknown, LuaType::Any]);
        assert_eq!(
            normalize_uninformative_member_union(nullable_any),
            LuaType::from_vec(vec![LuaType::Any, LuaType::Nil])
        );

        let any = LuaType::from_vec_structural(vec![LuaType::Unknown, LuaType::Any]);
        assert_eq!(normalize_uninformative_member_union(any), LuaType::Any);

        let informative = LuaType::from_vec_structural(vec![LuaType::String, LuaType::Any]);
        assert_eq!(
            normalize_uninformative_member_union(informative.clone()),
            informative
        );

        assert_eq!(
            finish_union_member_inference(vec![LuaType::Unknown, LuaType::Any], true, None,),
            Ok(LuaType::from_vec(vec![LuaType::Any, LuaType::Nil]))
        );
    }

    #[test]
    fn successful_union_arm_does_not_materialize_deferred_failure_as_nil() {
        let result = finish_union_member_inference(
            vec![LuaType::String],
            false,
            Some(InferFailReason::UnResolveDeclType(LuaDeclId::new(
                FileId::new(1),
                TextSize::new(1),
            ))),
        );

        assert_eq!(result, Ok(LuaType::String));
    }

    #[test]
    fn unresolved_union_without_success_preserves_deferred_failure() {
        let reason =
            InferFailReason::UnResolveDeclType(LuaDeclId::new(FileId::new(1), TextSize::new(1)));

        assert_eq!(
            finish_union_member_inference(Vec::new(), false, Some(reason.clone())),
            Err(reason)
        );
    }

    #[test]
    fn an_unfinished_member_write_can_read_the_inherited_value() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "lua/autorun/client/counter.lua",
            r#"
            ---@class BaseCounter
            ---@field Remaining integer
            local BaseCounter = {}

            ---@class Counter: BaseCounter
            Counter = {}

            Counter.Remaining = Counter.Remaining - 1
            local remaining = Counter.Remaining
            "#,
        );

        assert_eq!(ws.local_ty(file_id, "remaining"), LuaType::Integer);
    }

    #[test]
    fn realm_incompatible_override_falls_back_to_inherited_member() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def_file(
            "annotations/player.lua",
            r#"
            ---@meta
            ---@class Entity
            local Entity = {}

            ---@class Player: Entity
            local Player = {}

            ---@return boolean
            function Player:KeyDown() end

            ---@class DerivedPlayer: Player
            local DerivedPlayer = {}

            ---@realm server
            ---@return string
            function DerivedPlayer:KeyDown() end
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/client/player_input.lua",
            r#"
            ---@type DerivedPlayer
            local player = nil
            local inherited_key_down = player:KeyDown()
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let key_down = semantic_model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .find(|expr| expr.syntax().text() == "player:KeyDown")
            .expect("expected KeyDown expression");
        let key_down_type = semantic_model
            .infer_expr(LuaExpr::IndexExpr(key_down))
            .expect("expected inherited KeyDown type");
        let LuaType::Signature(signature_id) = key_down_type else {
            panic!("expected inherited KeyDown signature, got {key_down_type:?}");
        };
        assert_eq!(
            ws.get_db_mut()
                .get_signature_index()
                .get(&signature_id)
                .expect("expected KeyDown signature")
                .get_return_type(),
            LuaType::Boolean
        );
    }
}

#[cfg(test)]
mod member_query_memo_tests {
    use super::*;
    use crate::CacheOptions;
    use crate::db_index::derivation::{self, DerivationId, DerivationKind, KeyTable};
    use crate::db_index::{LuaIndex, WorkspaceId};
    use glua_parser::{LuaParser, ParserConfig};

    fn expression() -> LuaIndexMemberExpr {
        LuaParser::parse("local value = object.field", ParserConfig::default())
            .get_chunk_node()
            .descendants::<LuaIndexExpr>()
            .next()
            .map(LuaIndexMemberExpr::IndexExpr)
            .unwrap()
    }

    fn begin() {
        let _recording = derivation::begin(DerivationId::workspace(DerivationKind::GmodLoad));
    }

    #[test]
    fn member_query_memo_replays_absence_and_invalidates_on_export_edit_delete_reopen() {
        let mut db = DbIndex::new();
        let mut cache = LuaInferCache::new(FileId::new(1), CacheOptions::default());
        let module = FileId::new(2);
        let prefix = LuaType::ModuleRef(module);
        let expr = expression();
        derivation::lend_keys(KeyTable::default());
        begin();
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            Err(InferFailReason::FieldNotFound)
        );
        assert!(
            cache
                .member_query_cache
                .provenance(&(expr.get_syntax_id(), prefix.clone()))
                .is_some()
        );
        derivation::end();
        cache.clear();
        begin();
        let frame = derivation::open_frame().unwrap();
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            Err(InferFailReason::FieldNotFound)
        );
        let _replay = cache.close_frame(Some(frame)).unwrap();
        let reads = derivation::end().into_recorded().1;
        assert_eq!(reads.len(), 1);
        begin();
        db.get_module_index_mut().add_module_by_module_path(
            module,
            "memo".into(),
            WorkspaceId { id: 0 },
        );
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            Err(InferFailReason::UnResolveModuleExport(module))
        );
        db.get_module_index_mut()
            .set_export(module, LuaType::Any, None)
            .unwrap();
        db.get_module_index_mut().note_module_write(module);
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            Ok(LuaType::Any)
        );
        db.get_module_index_mut()
            .set_export(module, LuaType::Nil, None)
            .unwrap();
        db.get_module_index_mut().note_module_write(module);
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            Ok(LuaType::Never)
        );
        db.get_module_index_mut().remove(module);
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            Err(InferFailReason::FieldNotFound)
        );
        db.get_module_index_mut().add_module_by_module_path(
            module,
            "memo".into(),
            WorkspaceId { id: 0 },
        );
        db.get_module_index_mut()
            .set_export(module, LuaType::Any, None)
            .unwrap();
        db.get_module_index_mut().note_module_write(module);
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr),
            Ok(LuaType::Any)
        );
        derivation::end();
        derivation::take_keys();
    }

    #[test]
    fn member_query_memo_separates_prefixes_and_does_not_retain_recursive_errors() {
        let mut db = DbIndex::new();
        let mut cache = LuaInferCache::new(FileId::new(1), CacheOptions::default());
        let expr = expression();
        let module = FileId::new(2);
        db.get_module_index_mut().add_module_by_module_path(
            module,
            "memo".into(),
            WorkspaceId { id: 0 },
        );
        db.get_module_index_mut()
            .set_export(module, LuaType::ModuleRef(module), None)
            .unwrap();
        derivation::lend_keys(KeyTable::default());
        begin();
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &LuaType::Any, expr.clone()),
            Ok(LuaType::Any)
        );
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &LuaType::Nil, expr.clone()),
            Ok(LuaType::Never)
        );
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &LuaType::ModuleRef(module), expr.clone()),
            Err(InferFailReason::RecursiveInfer)
        );
        assert!(
            cache
                .member_query_cache
                .peek(&(expr.get_syntax_id(), LuaType::ModuleRef(module)))
                .is_none()
        );
        assert!(cache.member_query_in_progress.is_empty());
        derivation::end();
        derivation::take_keys();
    }

    #[test]
    fn member_query_memo_preserves_call_site_realm_override_fallback() {
        let mut ws = crate::VirtualWorkspace::new();
        ws.def_file(
            "annotations/memo.lua",
            r#"
            ---@meta
            ---@class MemoBase
            local MemoBase = {}
            ---@return boolean
            function MemoBase:field() end
            ---@class MemoDerived: MemoBase
            local MemoDerived = {}
            ---@realm server
            ---@return string
            function MemoDerived:field() end
        "#,
        );
        let file = ws.def_file("lua/autorun/client/memo.lua", "local value = object.field");
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let expr: LuaIndexMemberExpr = model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .next()
            .map(LuaIndexMemberExpr::IndexExpr)
            .unwrap();
        let db = model.get_db();
        let mut cache = LuaInferCache::new(file, CacheOptions::default());
        let prefix = LuaType::Ref(LuaTypeDeclId::global("MemoDerived"));
        derivation::lend_keys(KeyTable::default());
        begin();
        for (realm, expected) in [
            (crate::GmodRealm::Client, LuaType::Boolean),
            (crate::GmodRealm::Server, LuaType::Boolean),
            (crate::GmodRealm::Client, LuaType::Boolean),
        ] {
            let previous = cache.set_query_realm(Some(realm));
            let result = infer_member_by_member_key(db, &mut cache, &prefix, expr.clone()).unwrap();
            let LuaType::Signature(id) = result else {
                panic!("expected member signature: {result:?}")
            };
            assert_eq!(
                db.get_signature_index().get(&id).unwrap().get_return_type(),
                expected
            );
            cache.restore_query_realm(previous);
        }
        derivation::end();
        derivation::take_keys();
    }

    #[test]
    fn member_query_diagnostic_local_reuse_is_confined_to_fresh_root_and_evaluation() {
        let db = DbIndex::new();
        let file = FileId::new(1);
        let options = CacheOptions {
            analysis_phase: crate::LuaAnalysisPhase::Diagnostics,
            ..CacheOptions::default()
        };
        let mut cache = LuaInferCache::new(file, options);
        let expr = expression();
        let syntax = expr.get_syntax_id();
        let prefix = LuaType::ModuleRef(FileId::new(2));
        let graph = std::sync::Arc::new(derivation::ReaderGraph::default());
        let _recording = derivation::begin(DerivationId::diagnostics(file));
        let view = derivation::view_graph(graph.clone());
        let expected = Err(InferFailReason::FieldNotFound);
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            expected
        );
        assert_eq!(cache.member_query_local_cache.len(), 1);
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
            expected
        );
        cache
            .expr_in_progress
            .insert(syntax, derivation::scope_mark());
        assert!(cache.member_query_local_context().is_none());
        cache.expr_in_progress.clear();
        let previous = cache.set_query_realm(Some(crate::GmodRealm::Server));
        let (realm, gates) = cache.member_query_local_context().unwrap();
        assert!(!cache.member_query_local_cache.contains_key(&(
            (syntax, prefix.clone()),
            realm,
            gates
        )));
        cache.restore_query_realm(previous);
        drop(view);
        let reads = derivation::end().into_diagnostic_reads(&graph, Default::default(), |_| 1);
        assert_eq!(reads.keys(&graph).count(), 1);
        let _recording = derivation::begin(DerivationId::diagnostics(file));
        let view = derivation::view_graph(graph.clone());
        assert!(cache.member_query_local_context().is_some());
        assert!(cache.member_query_local_cache.is_empty());
        assert_eq!(
            infer_member_by_member_key(&db, &mut cache, &prefix, expr),
            expected
        );
        drop(view);
        let reads = derivation::end().into_diagnostic_reads(&graph, Default::default(), |_| 1);
        assert_eq!(reads.keys(&graph).count(), 1);
    }

    #[test]
    fn member_query_inside_an_expression_answers_the_next_root_query() {
        let db = DbIndex::new();
        let file = FileId::new(1);
        let options = CacheOptions {
            analysis_phase: crate::LuaAnalysisPhase::Diagnostics,
            ..Default::default()
        };
        let mut cache = LuaInferCache::new(file, options);
        let expr = expression();
        let syntax = expr.get_syntax_id();
        let prefix = LuaType::ModuleRef(FileId::new(2));
        let graph = std::sync::Arc::new(derivation::ReaderGraph::default());
        let _recording = derivation::begin(DerivationId::diagnostics(file));
        let view = derivation::view_graph(graph);
        cache
            .expr_in_progress
            .insert(syntax, derivation::scope_mark());
        let nested = infer_member_by_member_key(&db, &mut cache, &prefix, expr);
        cache.expr_in_progress.clear();
        let (realm, gates) = cache.member_query_local_context().unwrap();
        assert_eq!(
            cache
                .member_query_local_cache
                .get(&((syntax, prefix.clone()), realm, gates)),
            Some(&nested)
        );
        drop(view);
        derivation::end();
    }

    #[test]
    fn member_query_nested_diagnostic_memo_holds_only_within_its_evaluation() {
        let db = DbIndex::new();
        let file = FileId::new(1);
        let options = CacheOptions {
            analysis_phase: crate::LuaAnalysisPhase::Diagnostics,
            ..Default::default()
        };
        let mut cache = LuaInferCache::new(file, options);
        let expr = expression();
        let syntax = expr.get_syntax_id();
        let prefix = LuaType::ModuleRef(FileId::new(2));
        let graph = std::sync::Arc::new(derivation::ReaderGraph::default());
        let expected = Err(InferFailReason::FieldNotFound);
        for _ in 0..2 {
            let _recording = derivation::begin(DerivationId::diagnostics(file));
            let view = derivation::view_graph(graph.clone());
            cache
                .expr_in_progress
                .insert(syntax, derivation::scope_mark());
            assert!(cache.member_query_local_context().is_none());
            assert_eq!(
                infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
                expected
            );
            assert!(
                cache
                    .member_query_cache
                    .provenance(&(syntax, prefix.clone()))
                    .is_some()
            );
            assert_eq!(
                infer_member_by_member_key(&db, &mut cache, &prefix, expr.clone()),
                expected
            );
            cache.expr_in_progress.clear();
            drop(view);
            let reads = derivation::end().into_diagnostic_reads(&graph, Default::default(), |_| 1);
            assert_eq!(reads.keys(&graph).count(), 1);
        }
    }
}

#[cfg(test)]
mod access_path_tests {
    use glua_parser::{LuaAstNode, LuaIndexExpr, LuaParser, ParserConfig};

    use super::*;

    fn index(text: &str) -> LuaIndexExpr {
        LuaParser::parse(text, ParserConfig::default())
            .get_chunk_node()
            .descendants::<LuaIndexExpr>()
            .next()
            .expect("index expression")
    }

    fn path(file_id: crate::FileId, index: &LuaIndexExpr) -> String {
        interned_access_path(file_id, index.get_syntax_id(), index)
            .expect("access path")
            .as_ref()
            .to_string()
    }

    #[test]
    fn access_path_snapshot_reuses_foreign_and_negative_entries_and_returns_only_additions() {
        let first = crate::FileId::new(1);
        let second = crate::FileId::new(2);
        let third = crate::FileId::new(3);
        let a = index("local x = a.x");
        let b = index("local x = b.y");
        assert_eq!(a.get_syntax_id(), b.get_syntax_id());
        keep_access_paths(AccessPaths::default());
        assert_eq!(path(first, &a), "a.x");
        ACCESS_PATHS.with(|kept| {
            kept.borrow_mut()
                .as_mut()
                .expect("cache")
                .paths
                .insert((second, b.get_syntax_id()), None);
        });
        let snapshot = take_access_path_snapshot().expect("snapshot");
        let ((), additions) = with_access_paths(Some(&snapshot), || {
            assert_eq!(path(first, &a), "a.x");
            assert_eq!(interned_access_path(second, b.get_syntax_id(), &b), None);
            assert_eq!(path(third, &b), "b.y");
        });
        assert_eq!(additions.len(), 1);
        assert!(additions.contains_key(&(third, b.get_syntax_id())));
        assert_eq!(Arc::strong_count(&snapshot), 1);
        restore_access_path_snapshot(Some(snapshot), [additions]);
        let kept = stop_keeping_access_paths();
        assert_eq!(kept.len(), 3);
        assert_eq!(kept[&(second, b.get_syntax_id())], None);
        let changed = index("local x = a.y");
        keep_access_paths(AccessPaths::default());
        assert_eq!(path(first, &changed), "a.y");
        stop_keeping_access_paths();
    }

    #[test]
    fn access_path_scope_restores_in_place_caller_and_preserves_disabled_cache() {
        let file_id = crate::FileId::new(1);
        let a = index("local x = a.x");
        let b = index("local x = b.y");
        keep_access_paths(AccessPaths::default());
        assert_eq!(path(file_id, &a), "a.x");
        let snapshot = Arc::new(AccessPaths::default());
        let (_, additions) = with_access_paths(Some(&snapshot), || path(file_id, &b));
        assert_eq!(additions.len(), 1);
        assert_eq!(path(file_id, &a), "a.x");
        let (computed, additions) = with_access_paths(None, || path(file_id, &b));
        assert_eq!(computed, "b.y");
        assert!(additions.is_empty());
        assert_eq!(path(file_id, &a), "a.x");
        stop_keeping_access_paths();
        assert!(take_access_path_snapshot().is_none());
        let (_, additions) = with_access_paths(None, || path(file_id, &b));
        restore_access_path_snapshot(None, [additions]);
        ACCESS_PATHS.with(|kept| assert!(kept.borrow().is_none()));
    }

    #[test]
    fn access_path_worker_unwind_restores_caller_and_releases_snapshot() {
        let file_id = crate::FileId::new(1);
        let a = index("local x = a.x");
        keep_access_paths(AccessPaths::default());
        assert_eq!(path(file_id, &a), "a.x");
        let snapshot = Arc::new(AccessPaths::default());
        let result = std::panic::catch_unwind(|| {
            with_access_paths(Some(&snapshot), || panic!("worker unwound"));
        });
        assert!(result.is_err());
        assert_eq!(Arc::strong_count(&snapshot), 1);
        assert_eq!(stop_keeping_access_paths().len(), 1);
        let result = std::panic::catch_unwind(|| {
            with_access_paths(Some(&snapshot), || panic!("worker unwound"));
        });
        assert!(result.is_err());
        ACCESS_PATHS.with(|kept| assert!(kept.borrow().is_none()));
        assert_eq!(Arc::strong_count(&snapshot), 1);
    }
}

#[cfg(test)]
mod numeric_population_origin_tests {
    use super::*;
    use crate::{Emmyrc, VirtualWorkspace};

    fn workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        config.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(config);
        ws
    }

    fn observation(ws: &VirtualWorkspace, file: FileId) -> (String, bool, bool) {
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let read = model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .filter(|index| index.syntax().text() == "COLORS[ROLE]")
            .last()
            .unwrap();
        let raw_nullable = match infer_index_expr(
            model.get_db(),
            &mut model.get_cache().borrow_mut(),
            read.clone(),
            false,
        ) {
            Ok(raw) => raw.is_nullable(),
            Err(InferFailReason::FieldNotFound) => true,
            Err(error) => panic!("unexpected raw population lookup failure: {error:?}"),
        };
        let flow = match model.infer_expr(LuaExpr::IndexExpr(read)) {
            Ok(flow) => flow,
            Err(InferFailReason::FieldNotFound) => LuaType::Nil,
            Err(error) => panic!("unexpected population flow lookup failure: {error:?}"),
        };
        (
            ws.humanize_type(flow.clone()),
            raw_nullable,
            flow.is_nullable(),
        )
    }

    #[test]
    fn helper_numeric_writes_supply_values_while_calls_prove_presence() {
        let source = |effect: &str, before: &str, after: &str| {
            format!(
                r#"
            ---@class Color
            ---@field r integer
            local Color = {{}}
            local ROLE = 1
            local COLORS = {{}}
            ---@return Color
            local function MakeColor() {effect} return {{r = 0}} end
            local function Fill(list)
                for index = 0, 2 do list[index] = MakeColor() end
            end
            local function Unknown() end
            {before}
            local color = COLORS[ROLE]
            color.r = 255
            {after}
        "#
            )
        };
        let path = "lua/autorun/server/sv_numeric_population_origin.lua";
        let mut warm = workspace();
        for (effect, before, after, nullable) in [
            ("", "Fill(COLORS)", "", false),
            ("", "", "Fill(COLORS)", true),
            ("", "Fill(COLORS); ROLE = 99", "", true),
            ("", "Fill(COLORS); COLORS[ROLE] = nil", "", true),
            ("ROLE = 99", "Fill(COLORS)", "", true),
            ("COLORS[ROLE] = nil", "Fill(COLORS)", "", true),
            ("", "Fill(COLORS); Unknown()", "", true),
            ("", "Fill(COLORS)", "", false),
        ] {
            let text = source(effect, before, after);
            let file = warm.def_file(path, &text);
            let actual = observation(&warm, file);
            let mut cold = workspace();
            let cold_file = cold.def_file(path, &text);
            assert_eq!(
                actual,
                observation(&cold, cold_file),
                "{effect}, {before}, {after}"
            );
            assert!(
                actual.1,
                "raw writer evidence must remain nullable: {actual:?}"
            );
            assert_eq!(
                actual.2, nullable,
                "{effect}, {before}, {after}: {actual:?}"
            );
        }
        let uri = warm.virtual_url_generator.new_uri(path);
        warm.analysis.remove_file_by_uri(&uri);
        let text = source("", "", "Fill(COLORS)");
        let reopened = warm.def_file(path, &text);
        let mut cold = workspace();
        let cold_file = cold.def_file(path, &text);
        assert_eq!(observation(&warm, reopened), observation(&cold, cold_file));
        assert!(observation(&warm, reopened).2);
    }

    #[test]
    fn literal_members_and_declared_array_contracts_keep_their_presence() {
        for setup in [
            "local COLORS = {{r = 0}}",
            "local COLORS = {}; COLORS[1] = {r = 0}",
            "---@type table<integer, Color>\nlocal COLORS",
        ] {
            let mut ws = workspace();
            let file = ws.def_file(
                "lua/autorun/server/sv_numeric_presence_control.lua",
                &format!(
                    r#"
                ---@class Color
                ---@field r integer
                local Color = {{}}
                {setup}
                local color = COLORS[1]
                color.r = 255
            "#
                ),
            );
            let typ = ws.local_ty(file, "color");
            assert!(
                !typ.is_nullable() && !typ.is_nil() && !typ.is_unknown(),
                "{setup}: {typ:?}"
            );
        }
    }
}

#[cfg(test)]
mod table_member_lookup_tests {
    use super::*;
    use crate::VirtualWorkspace;
    use glua_parser::{LuaAstNode, LuaIndexExpr};

    fn table(id: u32) -> InFiled<TextRange> {
        let offset = TextSize::new(id);
        InFiled::new(FileId::new(0), TextRange::new(offset, offset))
    }

    fn member_read(ws: &VirtualWorkspace, file: FileId, text: &str) -> InferResult {
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let texts = model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .map(|index| index.syntax().text().to_string())
            .collect::<Vec<_>>();
        let read = model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .find(|index| index.syntax().text() == text)
            .unwrap_or_else(|| panic!("no index expression {text:?} in {texts:?}"));
        infer_index_expr(
            model.get_db(),
            &mut model.get_cache().borrow_mut(),
            read,
            false,
        )
    }

    fn def(ws: &mut VirtualWorkspace, source: &str) -> FileId {
        ws.def_file("lua/autorun/client/table_member_lookup.lua", source)
    }

    fn layered_fixture_source(layers: usize, cyclic: bool) -> String {
        let mut lines = vec![
            "---@class MetaRequired".to_string(),
            "---@field foo string".to_string(),
            String::new(),
            "---@param value MetaRequired".to_string(),
            "local function consume(value) end".to_string(),
            String::new(),
            "local fallback0 = {}".to_string(),
        ];
        if !cyclic {
            lines.push(r#"setmetatable(fallback0, { __index = { foo = "yes" } })"#.to_string());
        }
        for level in 1..=layers {
            lines.push(format!("local left{level}, right{level} = {{}}, {{}}"));
            lines.push(format!(
                "setmetatable(left{level}, {{ __index = fallback{} }})",
                level - 1
            ));
            lines.push(format!(
                "setmetatable(right{level}, {{ __index = fallback{} }})",
                level - 1
            ));
            lines.push(format!(
                "local fallback{level} = math.random() > 0.5 and left{level} or right{level}"
            ));
        }
        if cyclic {
            lines.push(format!(
                "setmetatable(fallback0, {{ __index = fallback{layers} }})"
            ));
        }
        lines.push("local value = {}".to_string());
        lines.push(format!(
            "setmetatable(value, {{ __index = fallback{layers} }})"
        ));
        lines.push("local probe = value.foo".to_string());
        lines.push("consume(value)".to_string());
        lines.join("\n")
    }

    fn layered_fixture_answers(
        layers: usize,
        cyclic: bool,
        shared_reads: bool,
    ) -> (Vec<String>, LuaType, usize) {
        SHARED_READS_OFF.with(|off| off.set(!shared_reads));
        TABLE_WALK_COUNTS.with(|counts| counts.set((0, 0, 0)));
        let mut ws = VirtualWorkspace::new();
        let file = def(&mut ws, &layered_fixture_source(layers, cyclic));
        let diagnostics = ws
            .analysis
            .diagnose_file(file, tokio_util::sync::CancellationToken::new())
            .unwrap_or_default();
        let walks = TABLE_WALK_COUNTS.with(|counts| counts.get().0);
        SHARED_READS_OFF.with(|off| off.set(false));
        let mut messages: Vec<String> = diagnostics
            .iter()
            .map(|diagnostic| format!("{:?}: {}", diagnostic.code, diagnostic.message))
            .collect();
        messages.sort();
        let ty = ws.local_ty(file, "probe");
        (messages, ty, walks)
    }

    fn coverage_answer(predecessors: &[Arc<TableMemberAnswer>]) -> Arc<TableMemberAnswer> {
        Arc::new(TableMemberAnswer {
            result: Err(InferFailReason::FieldNotFound),
            saw_recursive_class: false,
            entered: 0..0,
            cut: Vec::new(),
            instance_entered: 0..0,
            instance_cut: Vec::new(),
            class_checked: Vec::new(),
            class_refused: Vec::new(),
            witnesses: predecessors
                .iter()
                .map(|answer| AnswerWitness {
                    answer: Arc::clone(answer),
                    entry_refused: Vec::new(),
                })
                .collect(),
        })
    }

    #[test]
    fn shared_absent_coverage_visits_answers_not_paths() {
        let mut guard = TableMemberLookupGuard::default();
        guard.open_table_walk();
        let walk = guard.table_walks.last().unwrap();
        for layers in [2, 6, 12, 24, 96] {
            let mut nodes = vec![coverage_answer(&[])];
            nodes.push(coverage_answer(&nodes));
            for i in 2..=layers {
                nodes.push(coverage_answer(&nodes[i - 2..i]));
            }
            let outer = coverage_answer(&nodes);
            TABLE_COVERAGE_CHECKS.with(|checks| checks.set(0));
            assert!(guard.walk_covers_answer(walk, &outer));
            assert_eq!(
                TABLE_COVERAGE_CHECKS.with(|checks| checks.get()),
                nodes.len() + 1
            );
        }
    }

    #[test]
    fn shared_coverage_preserves_edge_refusals_and_walk_boundaries() {
        let class = LuaTypeDeclId::global("CoverageWitnessClass");
        let mut leaf = coverage_answer(&[]);
        let leaf_data = Arc::get_mut(&mut leaf).unwrap();
        leaf_data.cut = vec![table(10)];
        leaf_data.class_checked = vec![class.clone()];
        let clean = coverage_answer(&[Arc::clone(&leaf)]);
        let mut refused = coverage_answer(&[Arc::clone(&leaf)]);
        Arc::get_mut(&mut refused).unwrap().witnesses[0].entry_refused = vec![class.clone()];
        let allowed = coverage_answer(&[Arc::clone(&clean), Arc::clone(&leaf)]);
        let wrong_edge = coverage_answer(&[clean, refused]);
        let mut guard = TableMemberLookupGuard::default();
        guard.open_table_walk();
        assert!(guard.insert(table(10)));
        guard.record_class_check(&class, false);
        let covered = guard.table_walks.pop().unwrap();
        assert!(guard.walk_covers_answer(&covered, &allowed));
        assert!(!guard.walk_covers_answer(&covered, &wrong_edge));
        // The same answers and keys are insufficient in a new walk, whose
        // journal window and class coverage start later.
        guard.open_table_walk();
        let later = guard.table_walks.pop().unwrap();
        assert!(!guard.walk_covers_answer(&later, &allowed));
        let mut cycle = coverage_answer(&[leaf]);
        Arc::get_mut(&mut cycle).unwrap().saw_recursive_class = true;
        assert!(!guard.walk_covers_answer(&covered, &cycle));
    }

    #[test]
    fn layered_fixture_reads_scale_with_tables_not_paths() {
        for cyclic in [false, true] {
            let mut previous: Option<(usize, usize)> = None;
            for layers in [2, 6, 12, 24] {
                let (diagnostics, ty, walks) = layered_fixture_answers(layers, cyclic, true);
                eprintln!(
                    "cyclic {cyclic}, layers {layers}: walks {walks}, {} diagnostics, probe {ty:?}",
                    diagnostics.len()
                );
                let per_level = if cyclic { 300 } else { 8 };
                assert!(
                    walks <= per_level * (layers + 2),
                    "cyclic {cyclic}, layers {layers}: {walks} table walks in one lookup"
                );
                if let Some((from_layers, from_walks)) = previous {
                    let added = layers - from_layers;
                    assert!(
                        walks <= from_walks + per_level * added,
                        "cyclic {cyclic}: walks grew by more than the {added} added levels: {from_walks} to {walks}"
                    );
                }
                previous = Some((layers, walks));
                if cyclic {
                    assert_eq!(ty, LuaType::Nil);
                } else {
                    assert_eq!(
                        ty,
                        LuaType::StringConst(smol_str::SmolStr::new("yes").into())
                    );
                }
            }
        }
    }

    fn probe_answers(source: &str, shared_reads: bool) -> (Vec<String>, LuaType) {
        SHARED_READS_OFF.with(|off| off.set(!shared_reads));
        TABLE_WALK_COUNTS.with(|counts| counts.set((0, 0, 0)));
        let mut ws = VirtualWorkspace::new();
        let file = def(&mut ws, source);
        let diagnostics = ws
            .analysis
            .diagnose_file(file, tokio_util::sync::CancellationToken::new())
            .unwrap_or_default();
        SHARED_READS_OFF.with(|off| off.set(false));
        let mut messages: Vec<String> = diagnostics
            .iter()
            .map(|diagnostic| format!("{:?}: {}", diagnostic.code, diagnostic.message))
            .collect();
        messages.sort();
        (messages, ws.local_ty(file, "probe"))
    }

    #[test]
    fn shared_reads_answer_like_walks_on_cut_and_read_through_shapes() {
        let shapes = [
            r#"
local shared = { foo = 1 }
local a, b = {}, {}
setmetatable(b, { __index = a })
setmetatable(a, { __index = math.random() > 0.5 and shared or b })
local root = {}
setmetatable(root, { __index = math.random() > 0.5 and a or b })
local probe = root.foo
"#,
            r#"
---@return integer?
local function maybe() end
local middle = setmetatable({ foo = maybe() }, { __index = { bar = 1 } })
local value = {}
setmetatable(value, { __index = middle })
local probe = value.foo
"#,
            r#"
local mt = { __index = function(_, k) return 1 end }
local l, r = setmetatable({}, mt), setmetatable({}, mt)
local u = math.random() > 0.5 and l or r
local v = setmetatable({}, { __index = u })
local probe = v.foo
"#,
            r#"
local one, other = { foo = "one" }, { bar = "two" }
local pick = math.random() > 0.5 and one or other
local layer = {}
setmetatable(layer, { __index = pick })
local deep = {}
setmetatable(deep, { __index = math.random() > 0.5 and layer or one })
local probe = deep.foo
local other_probe = deep.bar
"#,
        ];
        for (index, source) in shapes.iter().enumerate() {
            let walked = probe_answers(source, false);
            let shared = probe_answers(source, true);
            assert_eq!(walked.0, shared.0, "shape {index}: diagnostics differ");
            assert_eq!(walked.1, shared.1, "shape {index}: probe differs");
            eprintln!(
                "shape {index}: probe {:?}, {} diagnostics",
                shared.1,
                shared.0.len()
            );
        }
    }

    #[test]
    fn layered_fixture_shared_reads_answer_like_walks() {
        for cyclic in [false, true] {
            for layers in [1, 2, 3, 4] {
                let walked = layered_fixture_answers(layers, cyclic, false);
                let shared = layered_fixture_answers(layers, cyclic, true);
                assert_eq!(
                    walked.0, shared.0,
                    "cyclic {cyclic}, layers {layers}: diagnostics differ"
                );
                assert_eq!(
                    walked.1, shared.1,
                    "cyclic {cyclic}, layers {layers}: probe differs"
                );
                if layers >= 3 {
                    // Bare resolved index types (empty backing literals) read
                    // structurally in both modes, so neither replay nor walks
                    // dominate; shared must simply never do more walks.
                    assert!(
                        shared.2 <= walked.2,
                        "cyclic {cyclic}, layers {layers}: {} walks shared, {} walked",
                        shared.2,
                        walked.2
                    );
                }
                eprintln!(
                    "cyclic {cyclic}, layers {layers}: {} shared, {} walked",
                    shared.2, walked.2
                );
            }
        }
    }

    #[test]
    fn own_member_shadows_metatable_fallback() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local own_src = { foo = 1 }
            local value = setmetatable({ foo = 1 }, { __index = { foo = {} } })
            local probe1 = value.foo
            local probe2 = own_src.foo
            "#,
        );
        let result = member_read(&ws, file, "value.foo");
        assert_eq!(result, member_read(&ws, file, "own_src.foo"));
        assert!(result.is_ok_and(|typ| !typ.is_nullable()));
    }

    #[test]
    fn shared_fallback_tail_answers_every_union_arm() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local shared = { foo = 1 }
            local left, right = {}, {}
            setmetatable(left, { __index = shared })
            setmetatable(right, { __index = shared })
            local branch = math.random() > 0.5 and left or right
            local value = {}
            setmetatable(value, { __index = branch })
            local probe1 = value.foo
            local probe2 = shared.foo
            "#,
        );
        let result = member_read(&ws, file, "value.foo");
        assert_eq!(result, member_read(&ws, file, "shared.foo"));
        assert!(result.is_ok_and(|typ| !typ.is_nullable()));
    }

    #[test]
    fn cycle_cut_keeps_the_union_missing_arm_nil() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local shared = { foo = 1 }
            local a, b = {}, {}
            setmetatable(b, { __index = a })
            setmetatable(a, { __index = math.random() > 0.5 and shared or b })
            local probe1 = a.foo
            local probe2 = b.foo
            local probe3 = shared.foo
            "#,
        );
        let shared = member_read(&ws, file, "shared.foo").unwrap();
        let nilable = Ok(LuaType::from_vec(vec![shared, LuaType::Nil]));
        assert_eq!(member_read(&ws, file, "a.foo"), nilable);
        assert_eq!(member_read(&ws, file, "b.foo"), nilable);
    }

    #[test]
    fn self_pointing_union_index_answers_missing() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local shared = { foo = 1 }
            local a = {}
            setmetatable(a, { __index = math.random() > 0.5 and shared or a })
            local probe1 = a.foo
            local probe2 = shared.foo
            "#,
        );
        assert_eq!(
            member_read(&ws, file, "a.foo"),
            Err(InferFailReason::FieldNotFound)
        );
    }

    #[test]
    fn cyclic_diamond_keeps_present_and_missing_arms() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local value = {}
            local left = {}
            local right = { foo = 1 }
            setmetatable(left, { __index = value })
            setmetatable(right, { __index = left })
            setmetatable(value, { __index = math.random() > 0.5 and left or right })
            local probe1 = value.foo
            local probe2 = right.foo
            "#,
        );
        let right_foo = member_read(&ws, file, "right.foo").unwrap();
        assert_eq!(
            member_read(&ws, file, "value.foo"),
            Ok(LuaType::from_vec(vec![right_foo, LuaType::Nil]))
        );
    }

    #[test]
    fn acyclic_ladder_inherits_the_shared_member_without_nil() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local leaf = { foo = 1 }
            local fallback0 = {}
            setmetatable(fallback0, { __index = leaf })
            local left1, right1 = {}, {}
            setmetatable(left1, { __index = fallback0 })
            setmetatable(right1, { __index = fallback0 })
            local fallback1 = math.random() > 0.5 and left1 or right1
            local left2, right2 = {}, {}
            setmetatable(left2, { __index = fallback1 })
            setmetatable(right2, { __index = fallback1 })
            local fallback2 = math.random() > 0.5 and left2 or right2
            local left3, right3 = {}, {}
            setmetatable(left3, { __index = fallback2 })
            setmetatable(right3, { __index = fallback2 })
            local fallback3 = math.random() > 0.5 and left3 or right3
            local value = {}
            setmetatable(value, { __index = fallback3 })
            local probe1 = value.foo
            local probe2 = leaf.foo
            "#,
        );
        let result = member_read(&ws, file, "value.foo");
        assert_eq!(result, member_read(&ws, file, "leaf.foo"));
        assert!(result.is_ok_and(|typ| !typ.is_nullable()));
    }

    #[test]
    fn cyclic_ladder_where_every_arm_misses_stays_missing() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local fallback0 = {}
            local left1, right1 = {}, {}
            setmetatable(left1, { __index = fallback0 })
            setmetatable(right1, { __index = fallback0 })
            local fallback1 = math.random() > 0.5 and left1 or right1
            local left2, right2 = {}, {}
            setmetatable(left2, { __index = fallback1 })
            setmetatable(right2, { __index = fallback1 })
            local fallback2 = math.random() > 0.5 and left2 or right2
            local left3, right3 = {}, {}
            setmetatable(left3, { __index = fallback2 })
            setmetatable(right3, { __index = fallback2 })
            local fallback3 = math.random() > 0.5 and left3 or right3
            setmetatable(fallback0, { __index = fallback3 })
            local value = {}
            setmetatable(value, { __index = fallback3 })
            local probe1 = value.foo
            "#,
        );
        assert_eq!(
            member_read(&ws, file, "value.foo"),
            Err(InferFailReason::FieldNotFound)
        );
    }

    #[test]
    fn operator_structure_cache_replays_the_repeated_arm() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local x, y = {}, {}
            setmetatable(x, { __index = y })
            setmetatable(y, { __index = x })
            local u = math.random() > 0.5 and x or y
            local a = setmetatable({ a_own = 1 }, { __index = u })
            local b = setmetatable({ b_own = 1 }, { __index = u })
            local top = math.random() > 0.5 and a or b
            local probe = top.foo
            local control = u.foo
            "#,
        );
        let repeated = member_read(&ws, file, "top.foo");
        assert_eq!(repeated, member_read(&ws, file, "u.foo"));
        assert_eq!(repeated, Err(InferFailReason::FieldNotFound));
    }

    #[test]
    fn instance_index_read_resolves_the_own_member() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local fallback = setmetatable({ foo = 1 }, { __index = { bar = 1 } })
            local value = {}
            setmetatable(value, { __index = fallback })
            local probe1 = value.foo
            local probe2 = fallback.foo
            "#,
        );
        let result = member_read(&ws, file, "value.foo");
        assert_eq!(result, member_read(&ws, file, "fallback.foo"));
        assert!(result.is_ok_and(|typ| !typ.is_nullable()));
    }

    #[test]
    fn nullable_own_keeps_its_nil_when_the_fallback_misses() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            ---@return integer?
            local function maybe() end
            local middle = setmetatable({ foo = maybe() }, { __index = { bar = 1 } })
            local value = {}
            setmetatable(value, { __index = middle })
            ---@type integer?
            local expected
            local probe1 = value.foo
            "#,
        );
        let result = member_read(&ws, file, "value.foo");
        assert_eq!(result, Ok(ws.local_ty(file, "expected")));
        assert!(result.is_ok_and(|typ| typ.is_nullable()));
    }

    #[test]
    fn different_ancestor_contexts_answer_independently() {
        let mut ws = VirtualWorkspace::new();
        let file = def(
            &mut ws,
            r#"
            local shared = { foo = 1 }
            local a, b = {}, {}
            setmetatable(b, { __index = a })
            setmetatable(a, { __index = math.random() > 0.5 and shared or b })
            local root = {}
            setmetatable(root, { __index = math.random() > 0.5 and a or b })
            local probe = root.foo
            local probe2 = shared.foo
            "#,
        );
        let shared = member_read(&ws, file, "shared.foo").unwrap();
        assert_eq!(
            member_read(&ws, file, "root.foo"),
            Ok(LuaType::from_vec(vec![shared, LuaType::Nil]))
        );
    }

    #[test]
    fn settled_answer_holds_where_the_path_still_agrees() {
        let mut guard = TableMemberLookupGuard::default();
        let infer_guard = InferGuard::new();
        assert!(guard.insert(table(0)));
        guard.open_table_walk();
        assert!(guard.insert(table(1)));
        assert!(!guard.insert(table(1)));
        assert!(!guard.insert(table(0)));
        let walk = guard.table_walks.pop().unwrap();
        let context = guard.member_context(&table(1));
        guard.settle_table_answer(context.clone(), walk, Ok(LuaType::Integer), false);

        fn set_path(guard: &mut TableMemberLookupGuard, ids: &[u32]) {
            while let Some(table) = guard.active.last().cloned() {
                guard.remove(&table);
            }
            for id in ids {
                guard.insert(table(*id));
            }
        }

        set_path(&mut guard, &[0]);
        assert!(
            guard
                .replay_settled_answer(&context, &infer_guard)
                .is_some()
        );
        set_path(&mut guard, &[1]);
        assert!(
            guard
                .replay_settled_answer(&context, &infer_guard)
                .is_none()
        );
        set_path(&mut guard, &[]);
        assert!(
            guard
                .replay_settled_answer(&context, &infer_guard)
                .is_none()
        );
    }

    #[test]
    fn a_walk_cuts_only_the_ancestors_above_it() {
        let mut guard = TableMemberLookupGuard::default();
        assert!(guard.insert(table(0)));
        guard.open_table_walk();
        assert!(guard.insert(table(1)));
        assert!(!guard.insert(table(1)));
        assert!(!guard.insert(table(0)));
        let walk = guard.table_walks.pop().unwrap();
        assert_eq!(walk.entered_start, 1);
        assert_eq!(walk.stack_base, 1);
        assert_eq!(walk.cut, vec![table(0)]);
        guard.settle_table_answer(
            guard.member_context(&table(1)),
            walk,
            Ok(LuaType::Integer),
            false,
        );
        let answer = guard
            .table_answers
            .get(&guard.member_context(&table(1)))
            .unwrap()[0]
            .clone();
        assert_eq!(answer.entered, 1..2);
        assert_eq!(answer.cut, vec![table(0)]);
    }

    #[test]
    fn class_checks_gate_the_replay_on_the_entry_chain() {
        let mut guard = TableMemberLookupGuard::default();
        let class = LuaTypeDeclId::global("TableMemberLookupCheckedClass");
        let context = guard.member_context(&table(0));
        guard.open_table_walk();
        guard.record_class_check(&class, false);
        let walk = guard.table_walks.pop().unwrap();
        guard.settle_table_answer(context.clone(), walk, Ok(LuaType::Integer), false);
        assert!(
            guard
                .replay_settled_answer(&context, &InferGuard::new())
                .is_some()
        );
        let loaded = InferGuard::new();
        loaded.check(&class).unwrap();
        assert!(guard.replay_settled_answer(&context, &loaded).is_none());
    }

    #[test]
    fn class_cuts_must_return_on_the_entry_chain() {
        let mut guard = TableMemberLookupGuard::default();
        let class = LuaTypeDeclId::global("TableMemberLookupCutClass");
        let context = guard.member_context(&table(0));
        guard.open_table_walk();
        guard.record_class_check(&class, true);
        let walk = guard.table_walks.pop().unwrap();
        guard.settle_table_answer(context.clone(), walk, Ok(LuaType::Nil), false);
        assert!(
            guard
                .replay_settled_answer(&context, &InferGuard::new())
                .is_none()
        );
        let loaded = InferGuard::new();
        loaded.check(&class).unwrap();
        assert!(guard.replay_settled_answer(&context, &loaded).is_some());
    }

    #[test]
    fn a_class_cut_after_its_check_needs_no_entry_chain() {
        let mut guard = TableMemberLookupGuard::default();
        let class = LuaTypeDeclId::global("TableMemberLookupRecheckedClass");
        let context = guard.member_context(&table(0));
        guard.open_table_walk();
        guard.record_class_check(&class, true);
        guard.record_class_check(&class, false);
        let walk = guard.table_walks.pop().unwrap();
        guard.settle_table_answer(context.clone(), walk, Ok(LuaType::Integer), false);
        assert!(
            guard
                .replay_settled_answer(&context, &InferGuard::new())
                .is_some()
        );
        let loaded = InferGuard::new();
        loaded.check(&class).unwrap();
        assert!(guard.replay_settled_answer(&context, &loaded).is_none());
    }

    #[test]
    fn witness_cut_constrains_the_consuming_answer() {
        let mut guard = TableMemberLookupGuard::default();
        let infer_guard = InferGuard::new();
        assert!(guard.insert(table(0)));
        guard.open_table_walk();
        assert!(guard.insert(table(1)));
        assert!(!guard.insert(table(0)));
        let walk = guard.table_walks.pop().unwrap();
        let r = guard.member_context(&table(1));
        guard.settle_table_answer(r.clone(), walk, Ok(LuaType::Nil), false);
        guard.remove(&table(1));
        guard.open_table_walk();
        assert!(guard.insert(table(2)));
        assert!(guard.replay_settled_answer(&r, &infer_guard).is_some());
        let walk = guard.table_walks.pop().unwrap();
        let w = guard.member_context(&table(2));
        guard.settle_table_answer(w.clone(), walk, Ok(LuaType::Nil), false);
        guard.remove(&table(2));
        guard.remove(&table(0));
        assert!(guard.replay_settled_answer(&r, &infer_guard).is_none());
        assert!(guard.replay_settled_answer(&w, &infer_guard).is_none());
        assert!(guard.insert(table(0)));
        assert!(guard.replay_settled_answer(&r, &infer_guard).is_some());
        assert!(guard.replay_settled_answer(&w, &infer_guard).is_some());
    }

    #[test]
    fn witness_entered_tables_constrain_the_consuming_answer() {
        let mut guard = TableMemberLookupGuard::default();
        let infer_guard = InferGuard::new();
        guard.open_table_walk();
        assert!(guard.insert(table(1)));
        assert!(guard.insert(table(3)));
        guard.remove(&table(3));
        let walk = guard.table_walks.pop().unwrap();
        let r = guard.member_context(&table(1));
        guard.settle_table_answer(r.clone(), walk, Ok(LuaType::Integer), false);
        guard.remove(&table(1));
        guard.open_table_walk();
        assert!(guard.insert(table(2)));
        assert!(guard.replay_settled_answer(&r, &infer_guard).is_some());
        let walk = guard.table_walks.pop().unwrap();
        let w = guard.member_context(&table(2));
        guard.settle_table_answer(w.clone(), walk, Ok(LuaType::Integer), false);
        guard.remove(&table(2));
        assert!(guard.insert(table(3)));
        assert!(guard.replay_settled_answer(&w, &infer_guard).is_none());
        guard.remove(&table(3));
        assert!(guard.replay_settled_answer(&w, &infer_guard).is_some());
    }

    #[test]
    fn witness_class_checks_constrain_the_consuming_answer() {
        let mut guard = TableMemberLookupGuard::default();
        let fresh = InferGuard::new();
        let class = LuaTypeDeclId::global("WitnessCheckedClass");
        guard.open_table_walk();
        guard.record_class_check(&class, false);
        let walk = guard.table_walks.pop().unwrap();
        let r = guard.member_context(&table(1));
        guard.settle_table_answer(r.clone(), walk, Ok(LuaType::Integer), false);
        guard.open_table_walk();
        assert!(guard.replay_settled_answer(&r, &fresh).is_some());
        let walk = guard.table_walks.pop().unwrap();
        let w = guard.member_context(&table(2));
        guard.settle_table_answer(w.clone(), walk, Ok(LuaType::Integer), false);
        let loaded = InferGuard::new();
        loaded.check(&class).unwrap();
        assert!(guard.replay_settled_answer(&w, &loaded).is_none());
        assert!(guard.replay_settled_answer(&w, &fresh).is_some());
    }

    #[test]
    fn witness_refusal_from_the_entry_chain_constrains_the_consumer() {
        let mut guard = TableMemberLookupGuard::default();
        let loaded = InferGuard::new();
        let class = LuaTypeDeclId::global("WitnessRefusedClass");
        loaded.check(&class).unwrap();
        guard.open_table_walk();
        guard.record_class_check(&class, true);
        let walk = guard.table_walks.pop().unwrap();
        let r = guard.member_context(&table(1));
        guard.settle_table_answer(r.clone(), walk, Ok(LuaType::Nil), false);
        guard.open_table_walk();
        assert!(guard.replay_settled_answer(&r, &loaded).is_some());
        let walk = guard.table_walks.pop().unwrap();
        let w = guard.member_context(&table(2));
        guard.settle_table_answer(w.clone(), walk, Ok(LuaType::Nil), false);
        let fresh = InferGuard::new();
        assert!(guard.replay_settled_answer(&w, &fresh).is_none());
        assert!(guard.replay_settled_answer(&w, &loaded).is_some());
    }

    #[test]
    fn witness_refusal_readded_by_the_consuming_walk_stays_free() {
        let mut guard = TableMemberLookupGuard::default();
        let class = LuaTypeDeclId::global("WitnessReaddedClass");
        guard.open_table_walk();
        guard.record_class_check(&class, true);
        let walk = guard.table_walks.pop().unwrap();
        let r = guard.member_context(&table(1));
        guard.settle_table_answer(r.clone(), walk, Ok(LuaType::Nil), false);
        let added = InferGuard::new();
        added.check(&class).unwrap();
        guard.open_table_walk();
        guard.record_class_check(&class, false);
        assert!(guard.replay_settled_answer(&r, &added).is_some());
        let walk = guard.table_walks.pop().unwrap();
        let w = guard.member_context(&table(2));
        guard.settle_table_answer(w.clone(), walk, Ok(LuaType::Nil), false);
        let fresh = InferGuard::new();
        assert!(guard.replay_settled_answer(&r, &fresh).is_none());
        assert!(guard.replay_settled_answer(&w, &fresh).is_some());
    }

    #[test]
    fn nested_cached_miss_requires_the_cut_ancestor() {
        let mut guard = TableMemberLookupGuard::default();
        let x = table(0);
        let w = table(1);
        let a = table(2);
        let b = table(3);
        let inst = Arc::new(LuaInstanceType::new(
            LuaType::from_vec(vec![
                LuaType::TableConst(w.clone()),
                LuaType::TableConst(a.clone()),
            ]),
            table(4),
        ));
        let i_context = guard.instance_context(&inst);
        let h = table(5);
        guard.open_table_walk();
        assert!(guard.insert(h.clone()));
        let h_walk = guard.table_walks.pop().unwrap();
        let h_context = guard.member_context(&h);
        guard.settle_table_answer(h_context, h_walk, Ok(LuaType::Integer), false);
        guard.remove(&h);
        assert!(guard.saw_ok);

        guard.open_table_walk();
        assert!(guard.insert(x.clone()));
        guard.open_table_walk();
        assert!(guard.insert_instance(i_context.clone()));
        guard.open_table_walk();
        assert!(guard.insert(w.clone()));
        assert!(!guard.insert(x.clone()));
        let w_walk = guard.table_walks.pop().unwrap();
        let w_context = guard.member_context(&w);
        guard.settle_table_answer(
            w_context.clone(),
            w_walk,
            Err(InferFailReason::FieldNotFound),
            false,
        );
        guard.remove(&w);

        guard.open_table_walk();
        assert!(guard.insert(a.clone()));
        guard.open_table_walk();
        assert!(guard.insert(b.clone()));
        assert_eq!(
            guard.replay_settled_answer(&w_context, &InferGuard::new()),
            Some(Err(InferFailReason::FieldNotFound))
        );
        let b_walk = guard.table_walks.pop().unwrap();
        let b_context = guard.member_context(&b);
        guard.settle_table_answer(
            b_context,
            b_walk,
            Err(InferFailReason::FieldNotFound),
            false,
        );
        guard.remove(&b);
        let a_walk = guard.table_walks.pop().unwrap();
        let a_context = guard.member_context(&a);
        guard.settle_table_answer(
            a_context.clone(),
            a_walk,
            Err(InferFailReason::FieldNotFound),
            false,
        );
        guard.remove(&a);
        let i_walk = guard.table_walks.pop().unwrap();
        guard.settle_table_answer(i_context.clone(), i_walk, Ok(LuaType::Integer), false);
        guard.remove_instance(&i_context);
        let x_walk = guard.table_walks.pop().unwrap();
        let x_context = guard.member_context(&x);
        guard.settle_table_answer(x_context, x_walk, Ok(LuaType::Integer), false);
        guard.remove(&x);

        let infer_guard = InferGuard::new();
        assert_eq!(guard.replay_settled_answer(&a_context, &infer_guard), None);
        assert!(guard.insert(x.clone()));
        assert_eq!(
            guard.replay_settled_answer(&a_context, &infer_guard),
            Some(Err(InferFailReason::FieldNotFound))
        );
    }

    #[test]
    fn nested_cached_miss_matches_untreated_lookup() {
        let source = r#"
local X, W, A, B = {}, {}, {}, {}
local base = math.random() > 0.5 and W or A
local I = setmetatable({ foo = 1 }, { __index = base })
setmetatable(X, { __index = I })
setmetatable(A, { __index = B })
setmetatable(B, { __index = W })
setmetatable(W, { __index = X })
local pick = math.random() > 0.5 and X or A
local probe = pick.foo
local from_x = X.foo
local from_a = A.foo
"#;
        let walked = probe_answers(source, false);
        let shared = probe_answers(source, true);
        assert_eq!(walked.0, shared.0);
        assert_eq!(walked.1, shared.1);
        assert_eq!(shared.1, LuaType::IntegerConst(1));

        for shared_reads in [false, true] {
            SHARED_READS_OFF.with(|off| off.set(!shared_reads));
            let mut ws = VirtualWorkspace::new();
            let file = def(&mut ws, source);
            let from_x = member_read(&ws, file, "X.foo");
            let from_a = member_read(&ws, file, "A.foo");
            let from_pick = member_read(&ws, file, "pick.foo");
            SHARED_READS_OFF.with(|off| off.set(false));
            assert_eq!(from_x, Ok(LuaType::IntegerConst(1)));
            assert_eq!(from_a, Ok(LuaType::IntegerConst(1)));
            assert_eq!(from_pick, Ok(LuaType::IntegerConst(1)));
        }
    }

    #[test]
    fn nested_cached_miss_keeps_genuine_cyclic_miss() {
        let source = r#"
local X, W, A, B = {}, {}, {}, {}
local base = math.random() > 0.5 and W or A
local I = setmetatable({}, { __index = base })
setmetatable(X, { __index = I })
setmetatable(A, { __index = B })
setmetatable(B, { __index = W })
setmetatable(W, { __index = X })
local pick = math.random() > 0.5 and X or A
local probe = pick.foo
"#;
        let walked = probe_answers(source, false);
        let shared = probe_answers(source, true);
        assert_eq!(walked.0, shared.0);
        assert_eq!(walked.1, shared.1);
        assert_eq!(shared.1, LuaType::Nil);
        for shared_reads in [false, true] {
            SHARED_READS_OFF.with(|off| off.set(!shared_reads));
            let mut ws = VirtualWorkspace::new();
            let file = def(&mut ws, source);
            assert_eq!(
                member_read(&ws, file, "pick.foo"),
                Err(InferFailReason::FieldNotFound)
            );
            SHARED_READS_OFF.with(|off| off.set(false));
        }
    }

    #[test]
    fn first_hit_discards_cached_misses() {
        let mut guard = TableMemberLookupGuard::default();
        let a = table(0);
        guard.open_table_walk();
        assert!(guard.insert(a.clone()));
        let a_walk = guard.table_walks.pop().unwrap();
        let a_context = guard.member_context(&a);
        guard.settle_table_answer(
            a_context.clone(),
            a_walk,
            Err(InferFailReason::FieldNotFound),
            false,
        );
        guard.remove(&a);
        let infer_guard = InferGuard::new();
        assert_eq!(
            guard.replay_settled_answer(&a_context, &infer_guard),
            Some(Err(InferFailReason::FieldNotFound))
        );
        let hit = table(1);
        guard.open_table_walk();
        assert!(guard.insert(hit.clone()));
        let hit_walk = guard.table_walks.pop().unwrap();
        let hit_context = guard.member_context(&hit);
        guard.settle_table_answer(hit_context, hit_walk, Ok(LuaType::Integer), false);
        guard.remove(&hit);
        assert_eq!(guard.replay_settled_answer(&a_context, &infer_guard), None);
    }
}
