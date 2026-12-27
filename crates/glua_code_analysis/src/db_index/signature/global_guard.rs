use rustc_hash::FxHashMap as HashMap;
use smol_str::SmolStr;

use crate::{
    DbIndex, GmodRealm, GmodStateMask, LuaCastAction, LuaCastTarget, LuaDeclId, LuaSignatureCast,
    LuaSignatureId, LuaType, WorkspaceId, db_index::derivation::FactName, semantic::gmod_null_type,
};

use super::gmod_domains::{
    global_function_name, signature_id_for_semantic_decl, signature_is_valid_guard_with_mask,
};

const REALMS: [GmodRealm; 5] = [
    GmodRealm::Client,
    GmodRealm::Server,
    GmodRealm::Shared,
    GmodRealm::Menu,
    GmodRealm::Unknown,
];

/// What a call of a global function such as `IsValid` proves about its first
/// argument, where every definition the call can reach proves the same.
#[derive(Debug, Clone)]
pub(crate) struct GlobalValidGuard {
    /// Whether every definition is a valid guard in each of [`REALMS`].
    guards_in: [bool; REALMS.len()],
    /// The states some definition is loaded in, empty when one of them is
    /// loaded in an unknown state.
    states: GmodStateMask,
    /// Whether a falsy answer says the argument may be NULL, as a
    /// `---@return_cast object -NULL` does.
    pub(super) fails_on_null: bool,
}

impl GlobalValidGuard {
    /// Whether a call made in `realm`, where the states `states` run, reaches a
    /// definition and finds each a valid guard.
    pub(crate) fn holds_for(&self, realm: GmodRealm, states: GmodStateMask) -> bool {
        states.is_compatible_with(self.states)
            && REALMS
                .iter()
                .zip(self.guards_in)
                .any(|(of, guards)| guards && *of == realm)
    }

    /// What a caller reads before it knows which way the call went.
    pub(super) fn reach(&self) -> ([bool; REALMS.len()], GmodStateMask) {
        (self.guards_in, self.states)
    }

    fn of_definition(
        db: &DbIndex,
        name: &str,
        decl_id: LuaDeclId,
        effective: &HashMap<LuaSignatureId, GmodStateMask>,
    ) -> Option<Self> {
        let decl_type = db.get_type_index().get_type_cache(&decl_id.into())?;
        let LuaType::Signature(signature_id) = *decl_type.as_type() else {
            return None;
        };
        if signature_id.get_file_id() != decl_id.file_id
            || signature_id_for_semantic_decl(db, &decl_id.into()) != Some(signature_id)
            || global_function_name(db, signature_id).as_deref() != Some(name)
        {
            return None;
        }
        let index = db.get_signature_index();
        let traits = index.get_traits(&signature_id)?;
        if traits.is_colon_define() || traits.has_call_arg_roles() {
            return None;
        }
        let narrowing = index.narrowing(&signature_id)?;
        let guards_any = match narrowing.guard_return() {
            None => true,
            Some(LuaType::TypeGuard(guarded)) => guarded.is_any(),
            Some(_) => false,
        };
        let narrows_first = |param_idx: usize| param_idx == 0;
        if !guards_any
            || index
                .inferred_positive_guard(&signature_id)
                .is_some_and(|guard| {
                    !guard
                        .narrowed
                        .iter()
                        .all(|param| narrows_first(param.param_idx))
                })
        {
            return None;
        }
        let fails_on_null = match narrowing.return_cast() {
            None => false,
            Some(cast)
                if removes_null(cast)
                    && index
                        .get_declared(&signature_id)?
                        .find_param_idx(&cast.name)
                        .is_some_and(narrows_first) =>
            {
                true
            }
            Some(_) => return None,
        };
        let mask = effective.get(&signature_id).copied();
        Some(Self {
            guards_in: REALMS
                .map(|realm| signature_is_valid_guard_with_mask(db, signature_id, mask, realm)),
            states: db
                .get_gmod_infer_index()
                .get_state_mask_at_offset(&decl_id.file_id, decl_id.position),
            fails_on_null,
        })
    }

    /// The guard a call that can reach either definition finds.
    fn or(mut self, other: Self) -> Option<Self> {
        if self.fails_on_null != other.fails_on_null {
            return None;
        }
        for (guards, other_guards) in self.guards_in.iter_mut().zip(other.guards_in) {
            *guards &= other_guards;
        }
        self.states = if self.states.is_empty() || other.states.is_empty() {
            GmodStateMask::EMPTY
        } else {
            self.states.union(other.states)
        };
        Some(self)
    }
}

fn removes_null(cast: &LuaSignatureCast) -> bool {
    cast.fallback_cast.is_none()
        && cast.cast.action == LuaCastAction::Remove
        && cast.cast.target == Some(LuaCastTarget::Type(gmod_null_type()))
}

/// The global valid guards among `effective`, by name and the workspace a
/// caller is in.
pub(super) fn global_valid_guards(
    db: &DbIndex,
    effective: &HashMap<LuaSignatureId, GmodStateMask>,
) -> HashMap<(FactName, WorkspaceId), GlobalValidGuard> {
    let mut names = effective
        .keys()
        .filter_map(|signature_id| global_function_name(db, *signature_id))
        .collect::<Vec<SmolStr>>();
    names.sort_unstable();
    names.dedup();

    let module_index = db.get_module_index();
    let mut workspace_ids = module_index
        .workspaces()
        .iter()
        .map(|workspace| workspace.id)
        .chain([WorkspaceId::STD, WorkspaceId::MAIN])
        .collect::<Vec<_>>();
    workspace_ids.sort_unstable_by_key(|workspace_id| workspace_id.id);
    workspace_ids.dedup();

    let mut guards = HashMap::default();
    for name in names {
        if module_index.has_legacy_module_namespace(&name) {
            continue;
        }
        for workspace_id in &workspace_ids {
            let guard = db
                .get_global_index()
                .get_global_decl_id_priority_tiers(&name, module_index, *workspace_id)
                .and_then(|tiers| tiers.into_iter().next())
                .and_then(|(_, decl_ids)| {
                    let mut definitions = decl_ids.into_iter().map(|decl_id| {
                        GlobalValidGuard::of_definition(db, &name, decl_id, effective)
                    });
                    let first = definitions.next()??;
                    definitions.try_fold(first, |guard, definition| guard.or(definition?))
                });
            if let Some(guard) = guard {
                guards.insert((FactName::new(&name), *workspace_id), guard);
            }
        }
    }
    guards
}
