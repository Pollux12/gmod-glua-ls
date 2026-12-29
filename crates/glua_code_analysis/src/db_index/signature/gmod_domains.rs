//! Centralized Garry's Mod metadata domains and roles.
//!
//! This module provides typed/shared constants for the GMod metadata domains
//! currently consumed by call-arg roles (`@call_arg`, `@call_arg_field`,
//! `@overload_call_arg`, `@overload_call_arg_field`), plus a small set of
//! Phase 1 metadata names reserved for future annotation-driven recognizer
//! phases (`gmod.member_guard`, `gmod.self_guard`, `gmod.valid_guard`,
//! `gmod.net_payload`).
//!
//! It also exposes cheap, general-purpose helpers built on top of the existing
//! `LuaSignature::visit_call_arg_roles_for_param` /
//! `find_call_arg_role_from_type` infrastructure and the existing
//! `LuaPropertyIndex` standalone-attribute storage keyed by
//! `LuaSemanticDeclId::Signature`. No class/type-level `---@class` attribute
//! support is added here; signature-level standalone attributes only.
//!
//! These helpers are intentionally mechanical: they centralize raw domain/role
//! strings and selection logic so analyzer and LSP code can consume them
//! without duplicating literals, and without introducing broad per-call
//! semantic inference or whole-workspace scans.

use smol_str::SmolStr;

use crate::{
    DbIndex, FileId, GmodRealm, GmodStateMask, LuaMemberId, LuaMemberKey, LuaSemanticDeclId,
    LuaSignatureId, LuaType, NetOpDescriptor, NetOpDirection, NetSendKind,
    db_index::declaration::LuaDeclExtra,
};

use super::global_guard::global_valid_guards;
use super::signature::{LuaCallArgRole, LuaSignature, visit_call_arg_roles_from_type};

// ---------------------------------------------------------------------------
// Domain constants.
// ---------------------------------------------------------------------------

/// Load/path discovery domain (e.g. `include`, `AddCSLuaFile`, `require`).
pub const GMOD_DOMAIN_LOAD: &str = "gmod.load";

/// Execution-environment assignment domain (e.g. `setfenv`).
pub const GMOD_DOMAIN_ENVIRONMENT: &str = "gmod.environment";

/// Document-color domain (e.g. `Color(r, g, b, a)` channel roles).
pub const GMOD_DOMAIN_COLOR: &str = "gmod.color";

/// Scripted-class base reference domain (e.g. `DEFINE_BASECLASS`).
pub const GMOD_DOMAIN_CLASS_BASE: &str = "gmod.class_base";

/// Gamemode derivation domain (e.g. `DeriveGamemode`).
pub const GMOD_DOMAIN_GAMEMODE: &str = "gmod.gamemode";

/// Network variable definition domain (e.g. `Entity:NetworkVar`).
pub const GMOD_DOMAIN_NETWORK_VAR: &str = "gmod.network_var";

/// VGUI panel definition/registration domain.
pub const GMOD_DOMAIN_VGUI_PANEL: &str = "gmod.vgui_panel";

/// Derma skin definition/reference domain.
pub const GMOD_DOMAIN_DERMA_SKIN: &str = "gmod.derma_skin";

/// Scripted entity/weapon registration domain (e.g. `scripted_ents.Register`).
pub const GMOD_DOMAIN_SCRIPTED_CLASS: &str = "gmod.scripted_class";

/// Net message definition/start/receive domain.
pub const GMOD_DOMAIN_NET_MESSAGE: &str = "gmod.net_message";

/// Hook registration/emission/removal domain.
pub const GMOD_DOMAIN_HOOK: &str = "gmod.hook";

/// Concommand definition/callback domain.
pub const GMOD_DOMAIN_CONCOMMAND: &str = "gmod.concommand";

/// ConVar definition domain (server/client).
pub const GMOD_DOMAIN_CONVAR: &str = "gmod.convar";

/// Timer definition/callback domain.
pub const GMOD_DOMAIN_TIMER: &str = "gmod.timer";

/// File discovery (`file.Find`) domain.
pub const GMOD_DOMAIN_FILE_FIND: &str = "gmod.file_find";

/// Font definition/reference domain (e.g. `surface.CreateFont`, `surface.SetFont`).
pub const GMOD_DOMAIN_FONT: &str = "gmod.font";

/// Localization phrase definition/reference domain (e.g. `language.Add`,
/// `language.GetPhrase`, and `#phrase` strings).
pub const GMOD_DOMAIN_LOCALIZATION: &str = "gmod.localization";

/// A system code registers by a string name and refers to by that name
/// again. Hover, go-to-definition and completion work on every string an
/// argument with one of its roles takes.
#[derive(Debug)]
pub struct GmodStringRegistry {
    pub domain: &'static str,
    /// What the hover calls one registered name, such as `ConVar`.
    pub label: &'static str,
    /// Roles of the argument naming what a call registers.
    pub define_roles: &'static [&'static str],
    /// Roles of an argument naming something registered elsewhere.
    pub reference_roles: &'static [&'static str],
    /// Roles of a registering call's other arguments the hover shows, with
    /// the heading each is shown under.
    pub detail_roles: &'static [(&'static str, &'static str)],
    /// Whether the system matches names regardless of case.
    pub ignores_case: bool,
}

impl GmodStringRegistry {
    pub fn key<'a>(&self, name: &'a str) -> std::borrow::Cow<'a, str> {
        let name = name.trim();
        if self.ignores_case {
            name.to_ascii_lowercase().into()
        } else if self.domain == GMOD_DOMAIN_LOCALIZATION {
            name.strip_prefix('#').unwrap_or(name).into()
        } else {
            name.into()
        }
    }

    pub fn is_define_role(&self, role: &str) -> bool {
        self.define_roles.contains(&role)
    }
}

pub const GMOD_STRING_REGISTRIES: &[GmodStringRegistry] = &[
    GmodStringRegistry {
        domain: GMOD_DOMAIN_CONVAR,
        label: "ConVar",
        define_roles: &["define", "define_server", "define_client"],
        reference_roles: &[GMOD_ROLE_REFERENCE, GMOD_ROLE_EXISTS],
        detail_roles: &[("value", "Default"), ("description", "Help")],
        ignores_case: true,
    },
    GmodStringRegistry {
        domain: GMOD_DOMAIN_CONCOMMAND,
        label: "Console command",
        define_roles: &["define"],
        reference_roles: &[GMOD_ROLE_REFERENCE],
        detail_roles: &[("description", "Help")],
        ignores_case: true,
    },
    GmodStringRegistry {
        domain: GMOD_DOMAIN_TIMER,
        label: "Timer",
        define_roles: &["define"],
        reference_roles: &[GMOD_ROLE_REFERENCE, GMOD_ROLE_EXISTS],
        detail_roles: &[("delay", "Delay"), ("repetitions", "Repetitions")],
        ignores_case: false,
    },
    GmodStringRegistry {
        domain: GMOD_DOMAIN_FONT,
        label: "Font",
        define_roles: &["define"],
        reference_roles: &[GMOD_ROLE_REFERENCE],
        detail_roles: &[("data", "Font data")],
        ignores_case: false,
    },
    GmodStringRegistry {
        domain: GMOD_DOMAIN_LOCALIZATION,
        label: "Phrase",
        define_roles: &["define"],
        reference_roles: &[GMOD_ROLE_REFERENCE],
        detail_roles: &[("value", "Text")],
        ignores_case: false,
    },
];

pub fn gmod_string_registry(domain: &str) -> Option<&'static GmodStringRegistry> {
    GMOD_STRING_REGISTRIES
        .iter()
        .find(|registry| registry.domain == domain)
}

/// Generic string-registry lookup/reference role, domain-scoped.
///
/// A true-branch call carrying [`GMOD_ROLE_EXISTS`] may prove a direct call carrying this role
/// non-nil when both roles share the same domain and static string key.
pub const GMOD_ROLE_REFERENCE: &str = "reference";

/// Generic string-registry existence predicate role, domain-scoped.
///
/// See [`GMOD_ROLE_REFERENCE`] for the diagnostic-layer existence guard contract.
pub const GMOD_ROLE_EXISTS: &str = "exists";

/// Explicit runtime parent argument for a constructed VGUI panel.
pub const GMOD_ROLE_VGUI_PARENT: &str = "parent";

/// The call receiver is the VGUI panel whose parent is being set.
pub const GMOD_ROLE_VGUI_CHILD_SELF: &str = "child_self";

/// The call receiver is the runtime parent of the constructed VGUI panel.
pub const GMOD_ROLE_VGUI_PARENT_SELF: &str = "parent_self";

/// The parameter receives the receiver panel's own registered class name
/// (e.g. the `class` parameter of `PANEL:GenerateExample`, which the
/// `derma_controls` example UI fills with the registered name).
pub const GMOD_ROLE_VGUI_OWN_CLASS: &str = "own_class";

/// The class name a scripted-class base test checks, such as the
/// `ent:GetClass()` passed to `scripted_ents.IsBasedOn`.
pub const GMOD_ROLE_SCRIPTED_CLASS_NAME: &str = "class_name";

/// The base class name a scripted-class base test checks against. A true
/// result proves the object whose class name was tested is that class or
/// one derived from it.
pub const GMOD_ROLE_SCRIPTED_BASED_ON: &str = "based_on";

// ---------------------------------------------------------------------------
// Phase 1 reserved metadata names.
// ---------------------------------------------------------------------------

/// Reserved for future member-guard call-argument roles: a guard predicate
/// parameter that intentionally accepts an index/member expression whose
/// existence or callable shape is being tested.
pub const GMOD_DOMAIN_MEMBER_GUARD: &str = "gmod.member_guard";

/// Reserved for future self-guard markers: a signature that establishes a
/// guarded `self` parameter contract. Modeled as a signature-level standalone
/// attribute.
pub const GMOD_DOMAIN_SELF_GUARD: &str = "gmod.self_guard";

/// Signature-level standalone attribute name for self/receiver guard metadata.
///
/// The domain value above is carried as an argument to this attribute; the
/// attribute id itself intentionally stays a single name so it resolves through
/// the current attribute storage path (`---@[self_guard("gmod.entity")]`).
pub const GMOD_ATTR_SELF_GUARD: &str = "self_guard";

/// Signature-level standalone attribute name for callbacks where calling a
/// named method on callback `self` is guaranteed to return a valid value.
///
/// Example: `---@[self_call_valid("GetOwner")]` on weapon fire callbacks means
/// `self:GetOwner()` is valid inside that callback, without changing the global
/// `Weapon:GetOwner()` return type.
pub const GMOD_ATTR_SELF_CALL_VALID: &str = "self_call_valid";

/// Reserved for validity guards: predicates that prove the guarded value is a
/// valid/truthy runtime object without reclassifying it to the guard return's
/// inner type.
pub const GMOD_DOMAIN_VALID_GUARD: &str = "gmod.valid_guard";

/// Signature-level standalone attribute name for validity-guard metadata.
///
/// Example: `---@[valid_guard]` on global `IsValid` means the true branch should
/// remove false/nil/NULL from the guarded expression while preserving its known
/// static type when one exists.
pub const GMOD_ATTR_VALID_GUARD: &str = "valid_guard";

pub const GMOD_ATTR_EXHAUSTIVE_TYPE_GUARD: &str = "exhaustive_type_guard";

pub const GMOD_ATTR_FRESH_RESULT: &str = "fresh_result";

/// Signature-level standalone attribute for no-argument methods returning the
/// class name of their receiver, such as `Entity:GetClass`.
pub const GMOD_ATTR_SELF_CLASS_NAME: &str = "self_class_name";

/// Signature-level standalone attribute for functions returning a new table
/// that starts as a copy of their first argument.
pub const GMOD_ATTR_COPY_RESULT: &str = "copy_result";

/// Signature-level standalone attribute name for calls whose write effects are
/// bounded to the listed global/root identities.
///
/// Example: `---@[writes_global("ConVarCache")]` on `GetConVar` means the call
/// may mutate `_G.ConVarCache`, but should be rejected by consumers whose proof
/// depends on that root. This is not purity; unknown writes outside the listed
/// roots are not permitted by the metadata contract.
pub const GMOD_ATTR_WRITES_GLOBAL: &str = "writes_global";

/// Net payload domain: signatures that write into or read out of the current net
/// message, plus the call-arg roles those signatures expose.
pub const GMOD_DOMAIN_NET_PAYLOAD: &str = "gmod.net_payload";

/// Signature-level standalone attribute name for net send terminators.
///
/// Example: `---@[net_send("client")]` on `net.Broadcast` means the call ends the
/// current message and delivers it to the client realm.
pub const GMOD_ATTR_NET_SEND: &str = "net_send";

/// Signature-level standalone attribute name for net payload write/read ops.
///
/// Example: `---@[net_payload("write", "string")]` on `net.WriteString`.
pub const GMOD_ATTR_NET_PAYLOAD: &str = "net_payload";

/// Recipient parameter of a net send terminator (e.g. `ply` in `net.Send(ply)`).
pub const GMOD_ROLE_NET_TARGET: &str = "target";

/// Bit-width parameter of a net payload op (e.g. `bitCount` in `net.WriteUInt`).
pub const GMOD_ROLE_NET_BITS: &str = "bits";

/// Receiver-callback parameter of a net receive registration (e.g. `callback` in
/// `net.Receive(name, callback)`).
pub const GMOD_ROLE_NET_CALLBACK: &str = "callback";

/// All currently-active GMod call-arg domains, sorted for stable, deterministic
/// iteration. Callers must never assume any domain-specific precedence from the
/// order here; role priority comes from each role's `priority` field.
pub const GMOD_CALL_ARG_DOMAINS: &[&str] = &[
    GMOD_DOMAIN_CLASS_BASE,
    GMOD_DOMAIN_COLOR,
    GMOD_DOMAIN_CONCOMMAND,
    GMOD_DOMAIN_CONVAR,
    GMOD_DOMAIN_DERMA_SKIN,
    GMOD_DOMAIN_ENVIRONMENT,
    GMOD_DOMAIN_FILE_FIND,
    GMOD_DOMAIN_FONT,
    GMOD_DOMAIN_GAMEMODE,
    GMOD_DOMAIN_HOOK,
    GMOD_DOMAIN_LOAD,
    GMOD_DOMAIN_LOCALIZATION,
    GMOD_DOMAIN_NET_MESSAGE,
    GMOD_DOMAIN_NET_PAYLOAD,
    GMOD_DOMAIN_NETWORK_VAR,
    GMOD_DOMAIN_SCRIPTED_CLASS,
    GMOD_DOMAIN_TIMER,
    GMOD_DOMAIN_VGUI_PANEL,
];

/// Phase 1 reserved signature-level metadata domains (no call-arg roles yet).
pub const GMOD_SIGNATURE_METADATA_DOMAINS: &[&str] =
    &[GMOD_DOMAIN_SELF_GUARD, GMOD_DOMAIN_VALID_GUARD];

// ---------------------------------------------------------------------------
// Call-arg role selection helpers.
// ---------------------------------------------------------------------------

/// Returns the highest-priority call-arg role attached to `param_idx` of
/// `signature` whose `domain` matches and whose `role` is listed in `roles`.
///
/// This is a thin, cheap selector over [`LuaSignature::visit_call_arg_roles_for_param`]:
/// it visits only the roles already attached to the given signature/param (plus
/// its overloads) and picks the one with the largest `priority` (missing
/// priorities are treated as `0`). It performs no per-call semantic inference
/// and does not scan other signatures.
///
/// Pass `&[]` for `roles` to match any role within `domain`.
pub fn find_best_call_arg_role_for_param(
    signature: &LuaSignature,
    param_idx: usize,
    domain: &str,
    roles: &[&str],
) -> Option<LuaCallArgRole> {
    find_best_call_arg_role_for_param_by(signature, param_idx, domain, roles, |_| true)
}

pub fn find_best_direct_call_arg_role_for_param(
    signature: &LuaSignature,
    param_idx: usize,
    domain: &str,
    roles: &[&str],
) -> Option<LuaCallArgRole> {
    find_best_call_arg_role_for_param_by(signature, param_idx, domain, roles, |role| {
        role.is_direct_arg()
    })
}

fn find_best_call_arg_role_for_param_by(
    signature: &LuaSignature,
    param_idx: usize,
    domain: &str,
    roles: &[&str],
    mut predicate: impl FnMut(&LuaCallArgRole) -> bool,
) -> Option<LuaCallArgRole> {
    let mut best: Option<LuaCallArgRole> = None;
    let mut consider = |role: &LuaCallArgRole| {
        if !predicate(role) {
            return;
        }
        if role.domain != domain {
            return;
        }
        if !roles.is_empty() && !roles.iter().any(|candidate| *candidate == role.role) {
            return;
        }
        if best
            .as_ref()
            .is_none_or(|current| role.priority.unwrap_or(0) > current.priority.unwrap_or(0))
        {
            best = Some(role.clone());
        }
    };
    signature.visit_call_arg_roles_for_param(param_idx, &mut consider);
    best
}

/// Like [`find_best_call_arg_role_for_param`] but resolves roles from a
/// `LuaType` (typically a callee's resolved type) via the existing
/// [`visit_call_arg_roles_from_type`] traversal. Useful for callers that
/// already hold the resolved callee type rather than a `LuaSignature` handle.
///
/// Pass `&[]` for `roles` to match any role within `domain`, matching
/// [`find_best_call_arg_role_for_param`].
pub fn find_best_call_arg_role_from_type(
    db: &DbIndex,
    typ: &crate::LuaType,
    arg_idx: usize,
    domain: &str,
    roles: &[&str],
) -> Option<LuaCallArgRole> {
    find_best_call_arg_role_from_type_by(db, typ, arg_idx, domain, roles, |_| true)
}

pub fn find_best_direct_call_arg_role_from_type(
    db: &DbIndex,
    typ: &crate::LuaType,
    arg_idx: usize,
    domain: &str,
    roles: &[&str],
) -> Option<LuaCallArgRole> {
    find_best_call_arg_role_from_type_by(db, typ, arg_idx, domain, roles, |role| {
        role.is_direct_arg()
    })
}

fn find_best_call_arg_role_from_type_by(
    db: &DbIndex,
    typ: &crate::LuaType,
    arg_idx: usize,
    domain: &str,
    roles: &[&str],
    mut predicate: impl FnMut(&LuaCallArgRole) -> bool,
) -> Option<LuaCallArgRole> {
    let mut best: Option<LuaCallArgRole> = None;
    visit_call_arg_roles_from_type(db, typ, arg_idx, &mut |role| {
        if !predicate(role) {
            return;
        }
        if role.domain != domain {
            return;
        }
        if !roles.is_empty() && !roles.iter().any(|candidate| *candidate == role.role) {
            return;
        }
        if best
            .as_ref()
            .is_none_or(|current| role.priority.unwrap_or(0) > current.priority.unwrap_or(0))
        {
            best = Some(role.clone());
        }
    });
    best
}

/// Collects *all* call-arg roles for `param_idx` whose domain matches (and
/// whose role is in `roles`, when non-empty), sorted by descending priority
/// then by param index. This is the non-selective counterpart to
/// [`find_best_call_arg_role_for_param`] for callers that need every matching
/// role rather than just the best.
pub fn collect_call_arg_roles_for_param(
    signature: &LuaSignature,
    param_idx: usize,
    domain: &str,
    roles: &[&str],
) -> Vec<LuaCallArgRole> {
    let mut roles_out = Vec::new();
    signature.visit_call_arg_roles_for_param(param_idx, &mut |role| {
        if role.domain != domain {
            return;
        }
        if !roles.is_empty() && !roles.iter().any(|candidate| *candidate == role.role) {
            return;
        }
        roles_out.push(role.clone());
    });
    roles_out.sort_by_key(|role| {
        (
            role.param_idx,
            std::cmp::Reverse(role.priority.unwrap_or(0)),
        )
    });
    roles_out
}

// ---------------------------------------------------------------------------
// Signature-level standalone attribute helpers.
// ---------------------------------------------------------------------------

/// Returns the standalone attribute uses attached directly to a signature
/// (i.e. attributes stored against `LuaSemanticDeclId::Signature(signature_id)`
/// in the property index), if any.
///
/// This reads existing storage only; it does not synthesize or scan
/// class/type-level attributes. Use [`find_signature_attribute_use`] for a
/// single-name lookup.
pub fn signature_attribute_uses(
    db: &DbIndex,
    signature_id: LuaSignatureId,
) -> Option<&[crate::LuaAttributeUse]> {
    db.get_property_index()
        .get_attribute_uses(&crate::LuaSemanticDeclId::Signature(signature_id))
        .map(|uses| uses.as_slice())
}

/// Finds a standalone attribute use attached directly to a signature by name.
///
/// Convenience wrapper over [`signature_attribute_uses`]. Returns `None` when
/// the signature has no standalone attributes or none match `attribute_name`.
pub fn find_signature_attribute_use<'a>(
    db: &'a DbIndex,
    signature_id: LuaSignatureId,
    attribute_name: &str,
) -> Option<&'a crate::LuaAttributeUse> {
    signature_attribute_uses(db, signature_id)?
        .iter()
        .find(|attribute| attribute.id.get_name() == attribute_name)
}

/// Whether annotations tag `signature_id` as the runtime builtin `name`.
pub(crate) fn signature_is_builtin(db: &DbIndex, signature_id: LuaSignatureId, name: &str) -> bool {
    find_signature_attribute_use(db, signature_id, "builtin_alias").is_some_and(|attribute| {
        matches!(
            attribute
                .get_param_by_name("name")
                .or_else(|| attribute.args.first().and_then(|(_, typ)| typ.as_ref())),
            Some(LuaType::StringConst(alias) | LuaType::DocStringConst(alias))
                if alias.as_str() == name
        )
    })
}

pub fn signature_is_exhaustive_type_guard(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    find_signature_attribute_use(db, signature_id, GMOD_ATTR_EXHAUSTIVE_TYPE_GUARD).is_some()
}

pub fn signature_is_valid_guard_in_realm(
    db: &DbIndex,
    signature_id: LuaSignatureId,
    call_realm: GmodRealm,
) -> bool {
    signature_is_annotated_valid_guard_in_realm(db, signature_id, call_realm)
        || db
            .get_signature_index()
            .effective_valid_guard_signature_mask(&signature_id)
            .is_some_and(|guard_mask| guard_mask.is_compatible_with(call_realm.state_mask()))
}

fn signature_is_annotated_valid_guard_in_realm(
    db: &DbIndex,
    signature_id: LuaSignatureId,
    call_realm: GmodRealm,
) -> bool {
    signature_has_valid_guard_attribute(db, signature_id)
        && signature_realm_mask(db, signature_id).is_compatible_with(call_realm.state_mask())
}

/// Reads the `net_send` standalone attribute off a signature, if present.
///
/// The recipient parameter index is resolved separately through the
/// `gmod.net_payload`/`target` call-arg role, so a terminator with no recipient
/// (e.g. `net.Broadcast`) yields `target_arg_idx: None` without needing a
/// distinct attribute form.
pub fn signature_net_send(db: &DbIndex, signature_id: LuaSignatureId) -> Option<NetSendKind> {
    let attribute_use = find_signature_attribute_use(db, signature_id, GMOD_ATTR_NET_SEND)?;
    let realm_text = attribute_positional_or_named(attribute_use, "receiver_realm", 0)?;
    let receiver_realm = match realm_text.as_str() {
        "client" => GmodRealm::Client,
        "server" => GmodRealm::Server,
        _ => return None,
    };

    let signature = db.get_signature_index().get_declared(&signature_id)?;
    Some(NetSendKind {
        receiver_realm,
        target_arg_idx: find_param_idx_with_role(
            signature,
            GMOD_DOMAIN_NET_PAYLOAD,
            GMOD_ROLE_NET_TARGET,
        ),
    })
}

/// Reads the `net_payload` standalone attribute off a signature, if present.
pub fn signature_net_payload(
    db: &DbIndex,
    signature_id: LuaSignatureId,
) -> Option<NetOpDescriptor> {
    let attribute_use = find_signature_attribute_use(db, signature_id, GMOD_ATTR_NET_PAYLOAD)?;
    let direction_text = attribute_positional_or_named(attribute_use, "direction", 0)?;
    let direction = NetOpDirection::from_attribute_value(&direction_text)?;
    let wire_format = attribute_positional_or_named(attribute_use, "wire_format", 1)?;
    if wire_format.is_empty() {
        return None;
    }

    Some(NetOpDescriptor {
        wire_format: SmolStr::new(wire_format),
        direction,
    })
}

/// True when a signature is an annotated net *operation*: a send terminator, a
/// payload write/read, or a message start.
///
/// Excludes receive registrations. A receive carries net metadata but acts on no
/// message of its own, and editor features that list the operations in a message
/// render it through its own path.
pub fn signature_has_net_op_metadata(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    signature_net_send(db, signature_id).is_some()
        || signature_net_payload(db, signature_id).is_some()
        || signature_has_net_message_role(db, signature_id, &["start"])
}

fn signature_has_net_message_role(
    db: &DbIndex,
    signature_id: LuaSignatureId,
    roles: &[&str],
) -> bool {
    let Some(signature) = db.get_signature_index().get_declared(&signature_id) else {
        return false;
    };
    (0..signature.params.len()).any(|param_idx| {
        find_best_call_arg_role_for_param(signature, param_idx, GMOD_DOMAIN_NET_MESSAGE, roles)
            .is_some()
    })
}

/// True when `typ` is a function annotated as a net payload read.
///
/// Lets an editor feature test a *member* for readiness without a call
/// expression — used to decide whether an index prefix is a net read namespace
/// before offering read completions on it.
pub fn type_is_net_read_op(db: &DbIndex, typ: &LuaType) -> bool {
    let LuaType::Signature(signature_id) = typ else {
        return false;
    };
    signature_net_payload(db, *signature_id).is_some_and(|descriptor| descriptor.is_read())
}

/// Index of the bit-width parameter of a net payload op, when one is annotated.
pub fn signature_net_bits_param_idx(db: &DbIndex, signature_id: LuaSignatureId) -> Option<usize> {
    let signature = db.get_signature_index().get_declared(&signature_id)?;
    find_param_idx_with_role(signature, GMOD_DOMAIN_NET_PAYLOAD, GMOD_ROLE_NET_BITS)
}

/// Index of the receiver-callback parameter of a net receive registration, when
/// one is annotated. Lets a wrapper place its callback anywhere in the parameter
/// list rather than assuming `net.Receive`'s own second slot.
///
/// Takes the signature rather than an id because the net call resolver already
/// holds one, and would otherwise pay for a second index lookup per call.
pub fn signature_net_callback_param_idx(signature: &LuaSignature) -> Option<usize> {
    find_param_idx_with_role(signature, GMOD_DOMAIN_NET_MESSAGE, GMOD_ROLE_NET_CALLBACK)
}

/// Finds the first parameter carrying `role` within `domain`.
fn find_param_idx_with_role(signature: &LuaSignature, domain: &str, role: &str) -> Option<usize> {
    (0..signature.params.len()).find(|param_idx| {
        find_best_call_arg_role_for_param(signature, *param_idx, domain, &[role]).is_some()
    })
}

/// Reads an attribute argument by name, falling back to its positional slot so
/// annotations can be written either way.
fn attribute_positional_or_named(
    attribute_use: &crate::LuaAttributeUse,
    name: &str,
    position: usize,
) -> Option<String> {
    if let Some(value) = attribute_string_param(attribute_use, name) {
        return Some(value);
    }
    match attribute_use.args.get(position)?.1.as_ref()? {
        LuaType::DocStringConst(value) | LuaType::StringConst(value) => Some(value.to_string()),
        _ => None,
    }
}

pub fn signature_writes_global_roots(
    db: &DbIndex,
    signature_id: LuaSignatureId,
) -> Option<Vec<String>> {
    let mut roots = Vec::new();
    let uses = signature_attribute_uses(db, signature_id)?;
    for attribute_use in uses {
        if attribute_use.id.get_name() != GMOD_ATTR_WRITES_GLOBAL {
            continue;
        }
        let root = attribute_use_write_global_root(attribute_use)?;
        roots.push(root);
    }
    if roots.is_empty() { None } else { Some(roots) }
}

pub fn attribute_use_write_global_root(attribute_use: &crate::LuaAttributeUse) -> Option<String> {
    for param_name in ["global", "name", "root", ""] {
        if let Some(root) = attribute_string_param(attribute_use, param_name) {
            return Some(root);
        }
    }
    if attribute_use.args.len() == 1
        && let Some(LuaType::DocStringConst(root) | LuaType::StringConst(root)) =
            attribute_use.args[0].1.as_ref()
    {
        return Some(root.to_string());
    }
    None
}

fn attribute_string_param(attribute_use: &crate::LuaAttributeUse, name: &str) -> Option<String> {
    match attribute_use.get_param_by_name(name)? {
        LuaType::DocStringConst(value) | LuaType::StringConst(value) => Some(value.to_string()),
        _ => None,
    }
}

pub fn signature_copies_result(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    find_signature_attribute_use(db, signature_id, GMOD_ATTR_COPY_RESULT).is_some()
}

pub fn signature_has_fresh_result(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    find_signature_attribute_use(db, signature_id, GMOD_ATTR_FRESH_RESULT).is_some()
}

pub fn signature_returns_self_class_name(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    find_signature_attribute_use(db, signature_id, GMOD_ATTR_SELF_CLASS_NAME).is_some()
}

fn signature_has_valid_guard_attribute(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    find_signature_attribute_use(db, signature_id, GMOD_ATTR_VALID_GUARD).is_some()
}

/// Rebuilds the effective valid-guard signature set consumed by hot flow
/// paths, the union of every file's contributions, and what each global among
/// them proves for the workspaces that call it.
pub fn rebuild_effective_valid_guard_signatures(db: &mut DbIndex) {
    if !db.get_emmyrc().gmod.enabled {
        db.get_signature_index_mut()
            .clear_effective_valid_guard_signatures();
        return;
    }
    db.get_signature_index_mut()
        .rederive_effective_valid_guard_signatures();
    let guards = global_valid_guards(
        db,
        &db.get_signature_index().effective_valid_guard_signatures,
    );
    db.get_signature_index_mut().set_global_valid_guards(guards);
}

/// One file's valid-guard signatures: its global declarations' and members'
/// identities, resolved against the shadowing-aware semantic declaration.
/// Source functions can shadow metadata-bearing annotation declarations of the
/// same global or member identity, so the identity is resolved once here and
/// call narrowing stays an O(1) signature lookup.
pub fn compute_valid_guard_signatures(
    db: &DbIndex,
    file_id: FileId,
) -> Vec<(LuaSignatureId, GmodStateMask)> {
    if !db.get_emmyrc().gmod.enabled {
        return Vec::new();
    }
    let mut found = valid_guard_globals_in_file(db, file_id);
    found.extend(valid_guard_contributions_for_file(db, file_id));
    found
        .sort_by_key(|(signature_id, _)| (signature_id.get_file_id(), signature_id.get_position()));
    found
}

/// Stores one file's valid-guard signatures, when it has any.
pub fn store_valid_guard_signatures(
    db: &mut DbIndex,
    file_id: FileId,
    found: Vec<(LuaSignatureId, GmodStateMask)>,
) {
    if found.is_empty() {
        return;
    }
    db.get_signature_index_mut()
        .store_valid_guard_file_contributions(file_id, found);
}

fn valid_guard_globals_in_file(
    db: &DbIndex,
    file_id: FileId,
) -> Vec<(LuaSignatureId, GmodStateMask)> {
    let mut effective_signatures = Vec::new();
    let Some(tree) = db.get_decl_index().get_decl_tree(&file_id) else {
        return effective_signatures;
    };
    let signature_index = db.get_signature_index();
    let mut decl_ids = tree
        .get_decls()
        .values()
        .filter(|decl| {
            matches!(decl.extra, LuaDeclExtra::Global { .. })
                && signature_index.is_valid_guard_name(decl.get_name())
        })
        .map(|decl| decl.get_id())
        .collect::<Vec<_>>();
    decl_ids.sort_by_key(|decl_id| decl_id.position);
    for decl_id in decl_ids {
        let Some(decl) = db.get_decl_index().get_decl(&decl_id) else {
            continue;
        };
        let semantic_decl = LuaSemanticDeclId::from(decl_id);
        let Some(signature_id) = signature_id_for_semantic_decl(db, &semantic_decl) else {
            continue;
        };
        let state_mask = union_valid_guard_masks(
            global_identity_direct_valid_guard_mask(db, decl_id.file_id, decl.get_name()),
            global_member_identity_direct_valid_guard_mask(db, decl.get_name()),
        );
        if let Some(state_mask) = state_mask
            && state_mask.is_compatible_with(signature_realm_mask(db, signature_id))
        {
            effective_signatures.push((signature_id, state_mask));
        }
    }
    effective_signatures
}

/// The member-identity part for one file: every member's identity, resolved
/// against the shadowing-aware semantic declaration.
fn valid_guard_contributions_for_file(
    db: &DbIndex,
    file_id: FileId,
) -> Vec<(LuaSignatureId, GmodStateMask)> {
    let mut found = Vec::new();
    let Some(root) = db
        .get_vfs()
        .get_syntax_tree(&file_id)
        .map(|tree| tree.get_red_root())
    else {
        return found;
    };
    let signature_index = db.get_signature_index();
    let member_ids = db
        .get_member_index()
        .file_member_ids(file_id)
        .into_iter()
        .filter(|member_id| {
            member_syntax_name(&root, member_id)
                .is_some_and(|name| signature_index.is_valid_guard_name(&name))
        })
        .collect::<Vec<_>>();
    for member_id in member_ids {
        let semantic_decl = LuaSemanticDeclId::from(member_id);
        let Some(signature_id) = signature_id_for_semantic_decl(db, &semantic_decl) else {
            continue;
        };
        if let Some(state_mask) = member_identity_direct_valid_guard_mask(db, member_id)
            && state_mask.is_compatible_with(signature_realm_mask(db, signature_id))
        {
            found.push((signature_id, state_mask));
        }
    }
    found
}

/// Whether `signature_id` is a validity guard in `call_realm`: annotated as one, or the base
/// runtime redeclaration in `lua/includes/util.lua` of a global annotated as one.
pub fn signature_is_valid_guard_or_base_runtime_isvalid_in_realm(
    db: &DbIndex,
    signature_id: LuaSignatureId,
    call_realm: GmodRealm,
) -> bool {
    signature_is_valid_guard_in_realm(db, signature_id, call_realm)
        || is_base_runtime_valid_guard(db, signature_id)
}

/// [`signature_is_valid_guard_or_base_runtime_isvalid_in_realm`], given the
/// effective mask of `signature_id`.
pub(super) fn signature_is_valid_guard_with_mask(
    db: &DbIndex,
    signature_id: LuaSignatureId,
    effective_mask: Option<GmodStateMask>,
    call_realm: GmodRealm,
) -> bool {
    signature_is_annotated_valid_guard_in_realm(db, signature_id, call_realm)
        || effective_mask
            .is_some_and(|guard_mask| guard_mask.is_compatible_with(call_realm.state_mask()))
        || is_base_runtime_valid_guard(db, signature_id)
}

fn is_base_runtime_valid_guard(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    db.get_emmyrc().gmod.enabled
        && is_base_runtime_util_file(db, signature_id.get_file_id())
        && global_function_name(db, signature_id)
            .is_some_and(|name| db.get_signature_index().is_valid_guard_name(&name))
}

/// Whether `signature_id` classifies its argument as the `type` intrinsic does: it returns
/// `std.type`, or it is the base runtime redeclaration in `lua/includes/util.lua` of a global
/// whose other declarations return `std.type`.
pub fn signature_is_type_classifier(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    if signature_returns_std_type(db, signature_id) {
        return true;
    }

    db.get_emmyrc().gmod.enabled
        && is_base_runtime_util_file(db, signature_id.get_file_id())
        && global_function_name(db, signature_id).is_some_and(|name| {
            db.get_global_index()
                .get_global_decl_ids(&name)
                .is_some_and(|decl_ids| {
                    decl_ids.iter().any(|decl_id| {
                        signature_id_for_semantic_decl(db, &LuaSemanticDeclId::LuaDecl(*decl_id))
                            .is_some_and(|declared| signature_returns_std_type(db, declared))
                    })
                })
        })
}

fn signature_returns_std_type(db: &DbIndex, signature_id: LuaSignatureId) -> bool {
    db.get_signature_index()
        .get(&signature_id)
        .is_some_and(|signature| {
            matches!(signature.get_return_type(), LuaType::Ref(id) if id.get_name() == "std.type")
        })
}

fn is_base_runtime_util_file(db: &DbIndex, file_id: FileId) -> bool {
    db.get_vfs()
        .get_file_path(&file_id)
        .and_then(|path| path.to_str())
        .map(|path| path.replace('\\', "/"))
        .is_some_and(|path| path.ends_with("/lua/includes/util.lua"))
}

/// The global name `function name(...)` or `function _G.name(...)` gives the
/// closure `signature_id` describes.
pub(super) fn global_function_name(db: &DbIndex, signature_id: LuaSignatureId) -> Option<SmolStr> {
    use glua_parser::{LuaAstNode, LuaClosureExpr, LuaExpr, LuaFuncStat, LuaIndexKey, LuaVarExpr};
    let file_id = signature_id.get_file_id();
    let position = signature_id.get_position();
    let closure = db
        .get_vfs()
        .syntax_tree_around(&file_id, rowan::TextRange::empty(position))?
        .get_red_root()
        .token_at_offset(position)
        .right_biased()?
        .parent_ancestors()
        .find_map(LuaClosureExpr::cast)
        .filter(|closure| LuaSignatureId::from_closure(file_id, closure) == signature_id)?;
    match closure.get_parent::<LuaFuncStat>()?.get_func_name()? {
        LuaVarExpr::NameExpr(name) => Some(name.get_name_token()?.get_name_text().into()),
        LuaVarExpr::IndexExpr(field) => match (field.get_prefix_expr()?, field.get_index_key()?) {
            (LuaExpr::NameExpr(table), LuaIndexKey::Name(name))
                if matches!(table.get_name_text()?.as_str(), "_G" | "_ENV") =>
            {
                Some(name.get_name_text().into())
            }
            _ => None,
        },
    }
}

/// The name a member's own syntax gives it: the key of `x.name`, `x:name` or
/// a `name = value` table field.
fn member_syntax_name(
    root: &glua_parser::LuaSyntaxNode,
    member_id: &LuaMemberId,
) -> Option<SmolStr> {
    use glua_parser::{LuaAstNode, LuaIndexExpr, LuaIndexKey, LuaTableField};
    let node = member_id.get_syntax_id().to_node_from_root(root)?;
    let key = if let Some(index_expr) = LuaIndexExpr::cast(node.clone()) {
        index_expr.get_index_key()?
    } else {
        LuaTableField::cast(node)?.get_field_key()?
    };
    match key {
        LuaIndexKey::Name(name) => Some(name.get_name_text().into()),
        LuaIndexKey::String(string) => Some(string.get_value().into()),
        _ => None,
    }
}

fn global_identity_direct_valid_guard_mask(
    db: &DbIndex,
    current_file_id: FileId,
    name: &str,
) -> Option<GmodStateMask> {
    let global_index = db.get_global_index();
    let module_index = db.get_module_index();
    let decl_ids = module_index
        .get_workspace_id(current_file_id)
        .and_then(|workspace_id| {
            global_index.get_global_decl_ids_in_workspace(name, module_index, workspace_id)
        })
        .or_else(|| global_index.get_global_decl_ids(name).cloned());

    let mut state_mask = None;
    if let Some(decl_ids) = decl_ids {
        for decl_id in decl_ids {
            state_mask = union_valid_guard_masks(
                state_mask,
                semantic_decl_direct_valid_guard_mask(db, &decl_id.into()),
            );
        }
    }
    state_mask
}

fn global_member_identity_direct_valid_guard_mask(
    db: &DbIndex,
    name: &str,
) -> Option<GmodStateMask> {
    let key = LuaMemberKey::name(name);
    let mut state_mask = None;
    for member in db
        .get_member_index()
        .get_current_members_for_key(&key)
        .into_iter()
        .filter(|member| {
            member
                .get_global_id()
                .is_some_and(|global_id| global_id.get_name().rsplit('.').next() == Some(name))
        })
    {
        state_mask = union_valid_guard_masks(
            state_mask,
            semantic_decl_direct_valid_guard_mask(db, &member.get_id().into()),
        );
    }
    state_mask
}

fn member_identity_direct_valid_guard_mask(
    db: &DbIndex,
    member_id: LuaMemberId,
) -> Option<GmodStateMask> {
    let member_index = db.get_member_index();
    let owner = member_index.get_member_owner(&member_id).cloned()?;
    let member = member_index.get_member(&member_id)?;
    let mut state_mask = None;
    for member in member_index
        .get_current_owner_members_for_key(&owner, member.get_key())
        .into_iter()
    {
        state_mask = union_valid_guard_masks(
            state_mask,
            semantic_decl_direct_valid_guard_mask(db, &member.get_id().into()),
        );
    }
    state_mask
}

fn semantic_decl_direct_valid_guard_mask(
    db: &DbIndex,
    semantic_decl: &LuaSemanticDeclId,
) -> Option<GmodStateMask> {
    let signature_id = signature_id_for_semantic_decl(db, semantic_decl)?;
    if !signature_has_valid_guard_attribute(db, signature_id) {
        return None;
    }
    Some(signature_realm_mask(db, signature_id))
}

fn signature_realm_mask(db: &DbIndex, signature_id: LuaSignatureId) -> GmodStateMask {
    let realm = db
        .get_gmod_infer_index()
        .get_realm_at_offset(&signature_id.get_file_id(), signature_id.get_position());
    realm.state_mask()
}

fn union_valid_guard_masks(
    left: Option<GmodStateMask>,
    right: Option<GmodStateMask>,
) -> Option<GmodStateMask> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.union(right)),
        (Some(mask), None) | (None, Some(mask)) => Some(mask),
        (None, None) => None,
    }
}

pub(super) fn signature_id_for_semantic_decl(
    db: &DbIndex,
    semantic_decl: &LuaSemanticDeclId,
) -> Option<LuaSignatureId> {
    if let Some(signature_id) = db.get_property_index().get_signature_owner(&semantic_decl) {
        return Some(signature_id);
    }

    match *semantic_decl {
        LuaSemanticDeclId::LuaDecl(decl_id) => db
            .get_type_index()
            .get_type_cache(&decl_id.into())
            .and_then(|type_cache| match type_cache.as_type() {
                crate::LuaType::Signature(signature_id) => Some(*signature_id),
                _ => None,
            }),
        LuaSemanticDeclId::Member(member_id) => db
            .get_type_index()
            .get_type_cache(&member_id.into())
            .and_then(|type_cache| match type_cache.as_type() {
                crate::LuaType::Signature(signature_id) => Some(*signature_id),
                _ => None,
            }),
        LuaSemanticDeclId::Signature(signature_id) => Some(signature_id),
        LuaSemanticDeclId::TypeDecl(_) => None,
    }
}

/// Returns the signature id that owns the standalone attributes attached to
/// the given semantic-decl owner, when the owner resolves back to a signature
/// via the property index's signature-owner map.
///
/// This bridges `LuaSemanticDeclId::Signature(...)` aliases added through
/// [`LuaPropertyIndex::add_owner_map`] back to the canonical signature, so
/// callers that hold an alias owner id can still reach the owning signature.
pub fn signature_owner_for(
    db: &DbIndex,
    owner_id: &crate::LuaSemanticDeclId,
) -> Option<LuaSignatureId> {
    db.get_property_index().get_signature_owner(owner_id)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        LuaAttributeUse, LuaSignatureId, LuaType, LuaTypeDeclId, VirtualWorkspace,
        db_index::signature::{CALL_ARG_ATTRIBUTE, LuaDocParamInfo, LuaSignature},
    };
    use smol_str::SmolStr;

    fn call_arg_attribute(domain: &str, role: &str, priority: Option<i64>) -> LuaAttributeUse {
        let mut args = vec![
            (
                "domain".to_string(),
                Some(LuaType::DocStringConst(SmolStr::new(domain).into())),
            ),
            (
                "role".to_string(),
                Some(LuaType::DocStringConst(SmolStr::new(role).into())),
            ),
        ];
        if let Some(priority) = priority {
            args.push((
                "priority".to_string(),
                Some(LuaType::DocIntegerConst(priority)),
            ));
        }
        LuaAttributeUse::new(LuaTypeDeclId::global(CALL_ARG_ATTRIBUTE), args)
    }

    fn signature_with_param_roles(param_name: &str, roles: Vec<LuaAttributeUse>) -> LuaSignature {
        let mut signature = LuaSignature::new();
        signature.params.push(param_name.into());
        signature.param_docs.insert(
            0,
            LuaDocParamInfo {
                name: param_name.to_string(),
                type_ref: LuaType::String,
                default_value: None,
                nullable: false,
                description: None,
                attributes: Some(roles),
            },
        );
        signature
    }

    #[test]
    fn find_best_call_arg_role_picks_highest_priority() {
        let signature = signature_with_param_roles(
            "name",
            vec![
                call_arg_attribute(GMOD_DOMAIN_VGUI_PANEL, "define", Some(1)),
                call_arg_attribute(GMOD_DOMAIN_VGUI_PANEL, "table", Some(5)),
                call_arg_attribute(GMOD_DOMAIN_VGUI_PANEL, "base", Some(3)),
            ],
        );

        let best = find_best_call_arg_role_for_param(
            &signature,
            0,
            GMOD_DOMAIN_VGUI_PANEL,
            &["define", "table", "base"],
        );
        let best = best.expect("a matching role exists");
        assert_eq!(best.role, "table");
        assert_eq!(best.priority, Some(5));
    }

    #[test]
    fn find_best_call_arg_role_filters_by_domain_and_role() {
        let signature = signature_with_param_roles(
            "name",
            vec![
                call_arg_attribute(GMOD_DOMAIN_VGUI_PANEL, "define", Some(5)),
                call_arg_attribute(GMOD_DOMAIN_DERMA_SKIN, "define", Some(99)),
                call_arg_attribute(GMOD_DOMAIN_VGUI_PANEL, "base", Some(2)),
            ],
        );

        // Wrong domain ignored even with higher priority.
        let best =
            find_best_call_arg_role_for_param(&signature, 0, GMOD_DOMAIN_VGUI_PANEL, &["define"]);
        let best = best.expect("a matching role exists");
        assert_eq!(best.role, "define");
        assert_eq!(best.priority, Some(5));

        // Wrong role ignored.
        let none = find_best_call_arg_role_for_param(
            &signature,
            0,
            GMOD_DOMAIN_VGUI_PANEL,
            &["nonexistent"],
        );
        assert!(none.is_none(), "no role matches the role filter");
    }

    #[test]
    fn find_best_call_arg_role_empty_roles_matches_any_role_in_domain() {
        let signature = signature_with_param_roles(
            "name",
            vec![
                call_arg_attribute(GMOD_DOMAIN_HOOK, "add", Some(1)),
                call_arg_attribute(GMOD_DOMAIN_HOOK, "remove", Some(4)),
            ],
        );

        let best = find_best_call_arg_role_for_param(&signature, 0, GMOD_DOMAIN_HOOK, &[]);
        let best = best.expect("a matching role exists");
        assert_eq!(best.role, "remove");
        assert_eq!(best.priority, Some(4));
    }

    #[test]
    fn find_best_call_arg_role_treats_missing_priority_as_zero() {
        let signature = signature_with_param_roles(
            "name",
            vec![
                call_arg_attribute(GMOD_DOMAIN_LOAD, "include", None),
                call_arg_attribute(GMOD_DOMAIN_LOAD, "require", Some(-1)),
            ],
        );

        // Missing priority (0) beats explicit -1.
        let best = find_best_call_arg_role_for_param(&signature, 0, GMOD_DOMAIN_LOAD, &[]);
        let best = best.expect("a matching role exists");
        assert_eq!(best.role, "include");
        assert_eq!(best.priority, None);
    }

    #[test]
    fn collect_call_arg_roles_returns_all_sorted_by_priority() {
        let signature = signature_with_param_roles(
            "name",
            vec![
                call_arg_attribute(GMOD_DOMAIN_COLOR, "r", Some(1)),
                call_arg_attribute(GMOD_DOMAIN_COLOR, "b", Some(9)),
                call_arg_attribute(GMOD_DOMAIN_COLOR, "g", Some(3)),
                call_arg_attribute(GMOD_DOMAIN_VGUI_PANEL, "define", Some(100)),
            ],
        );

        let roles = collect_call_arg_roles_for_param(&signature, 0, GMOD_DOMAIN_COLOR, &[]);
        assert_eq!(roles.len(), 3);
        // Descending priority.
        assert_eq!(roles[0].role, "b");
        assert_eq!(roles[1].role, "g");
        assert_eq!(roles[2].role, "r");
    }

    #[test]
    fn find_best_call_arg_role_from_type_filters_by_domain_and_role() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@attribute call_arg(domain: string, role: string, priority: integer?)

            ---@[call_arg("gmod.load", "include", 3)]
            ---@param path string
            function LoadPath(path) end
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let (signature_id, _signature) = db
            .get_signature_index()
            .iter()
            .next()
            .expect("at least one signature is defined");
        let callee_type = LuaType::Signature(*signature_id);

        let best =
            find_best_call_arg_role_from_type(db, &callee_type, 0, GMOD_DOMAIN_LOAD, &["include"]);
        let best = best.expect("matching role exists on the signature type");
        assert_eq!(best.role, "include");
        assert_eq!(best.priority, Some(3));

        let none =
            find_best_call_arg_role_from_type(db, &callee_type, 0, GMOD_DOMAIN_COLOR, &["include"]);
        assert!(none.is_none(), "wrong domain must not match");
    }

    #[test]
    fn find_best_call_arg_role_from_type_empty_roles_matches_any_role_in_domain() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@attribute call_arg(domain: string, role: string, priority: integer?)

            ---@[call_arg("gmod.hook", "add", 1)]
            ---@[call_arg("gmod.hook", "remove", 7)]
            ---@param name string
            function HookName(name) end
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let (signature_id, _signature) = db
            .get_signature_index()
            .iter()
            .next()
            .expect("at least one signature is defined");
        let callee_type = LuaType::Signature(*signature_id);

        let best = find_best_call_arg_role_from_type(db, &callee_type, 0, GMOD_DOMAIN_HOOK, &[]);
        let best = best.expect("empty role filter matches any role in the domain");
        assert_eq!(best.role, "remove");
        assert_eq!(best.priority, Some(7));
    }

    // -----------------------------------------------------------------------
    // Signature standalone attribute helpers (via VirtualWorkspace so the
    // property index is populated through the real analyzer pipeline).
    // -----------------------------------------------------------------------

    #[test]
    fn signature_attribute_helpers_find_standalone_attribute() {
        // Signature-level standalone attributes follow the same convention as
        // the existing `call_arg` attribute: a single-name attribute declared
        // via `---@attribute <name>(...)` and referenced via `---@[<name>(...)]`
        // attached to the function (not to a `---@param`/`---@return` tag, which
        // routes to param/return attribute storage instead). The GMod domain
        // constant is passed as a string argument value, matching how
        // `@call_arg("gmod.load", "include")` carries the `gmod.load` domain.
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@attribute self_guard(member: string)

            ---@param member string
            ---@[self_guard("gmod.self_guard")]
            function GuardSpawn(member) end
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let signature_index = db.get_signature_index();
        // Exactly one signature should be defined in the workspace.
        let (signature_id, _signature) = signature_index
            .iter()
            .next()
            .expect("at least one signature is defined");

        let uses = signature_attribute_uses(db, *signature_id);
        let uses = uses.expect("signature has standalone attributes");
        // The attribute id resolves to the single declared name `self_guard`.
        assert_eq!(uses.len(), 1);
        assert_eq!(uses[0].id.get_name(), "self_guard");
        // The GMod domain is carried as a string argument value.
        let domain_arg = uses[0].get_param_by_name("member");
        let domain_arg = domain_arg.expect("member arg is present");
        match domain_arg {
            crate::LuaType::DocStringConst(value) | crate::LuaType::StringConst(value) => {
                assert_eq!(value.as_str(), GMOD_DOMAIN_SELF_GUARD);
            }
            other => panic!("expected string const domain arg, got {other:?}"),
        }

        // The helper locates the attribute by its resolved name.
        let found = find_signature_attribute_use(db, *signature_id, "self_guard");
        let found = found.expect("find_signature_attribute_use locates the attribute");
        assert_eq!(found.id.get_name(), "self_guard");
    }

    #[test]
    fn self_class_name_is_read_from_the_builtin_attribute() {
        let source = r#"
            ---@class Entity
            local Entity = {}

            ---@return string
            ---@[self_class_name]
            function Entity:GetClass() end

            ---@return string
            function Entity:GetOwnerClass() end
            "#;
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let file_id = ws.def(source);

        let db = ws.analysis.compilation.get_db();
        let marked_lines = db
            .get_signature_index()
            .iter()
            .filter(|(id, _)| {
                id.get_file_id() == file_id && signature_returns_self_class_name(db, **id)
            })
            .map(|(id, _)| {
                let position = usize::from(id.get_position());
                let line_start = source[..position].rfind('\n').map_or(0, |at| at + 1);
                let line_end = source[position..]
                    .find('\n')
                    .map_or(source.len(), |at| position + at);
                source[line_start..line_end].trim()
            })
            .collect::<Vec<_>>();
        assert_eq!(marked_lines, ["function Entity:GetClass() end"]);
    }

    #[test]
    fn signature_attribute_helpers_return_none_when_absent() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@param member string
            function NoAttributes(member) end
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let (signature_id, _signature) = db
            .get_signature_index()
            .iter()
            .next()
            .expect("at least one signature is defined");

        assert!(signature_attribute_uses(db, *signature_id).is_none());
        assert!(find_signature_attribute_use(db, *signature_id, GMOD_DOMAIN_SELF_GUARD).is_none());
    }

    #[test]
    fn class_level_attributes_are_not_surfaced_by_signature_helpers() {
        // A ---@class with an attribute must not be returned by the
        // signature-level helpers, confirming Phase 1 only models
        // signature standalone attributes.
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@attribute gmod.member_guard(member: string)

            ---@[gmod.member_guard("Spawn")]
            ---@class SpawnGuard
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        // No function signatures are defined.
        assert!(
            db.get_signature_index().iter().next().is_none(),
            "no signatures defined in this fixture"
        );
        // Therefore no signature-level attribute can be resolved.
        for (signature_id, _) in db.get_signature_index().iter() {
            assert!(
                signature_attribute_uses(db, *signature_id).is_none(),
                "class attribute must not leak into signature storage"
            );
        }
    }

    #[test]
    fn gmod_call_arg_domains_are_unique_and_sorted() {
        let mut copied: Vec<&str> = GMOD_CALL_ARG_DOMAINS.to_vec();
        let mut sorted = copied.clone();
        sorted.sort_unstable();
        assert_eq!(copied, sorted, "GMOD_CALL_ARG_DOMAINS is sorted");
        copied.sort_unstable();
        copied.dedup();
        assert_eq!(
            copied.len(),
            GMOD_CALL_ARG_DOMAINS.len(),
            "GMOD_CALL_ARG_DOMAINS has no duplicates"
        );
    }

    /// Only definitions named like an annotated guard can take its identity,
    /// so a file of unrelated functions is not scanned member by member: its
    /// valid-guard scan reads a handful of facts, not one per definition,
    /// while a same-named shadow still becomes a guard.
    #[test]
    fn valid_guard_scan_reads_only_same_named_definitions() {
        use crate::Emmyrc;
        use crate::db_index::derivation::DerivationKind;

        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/includes/valid_guard_anno.lua",
            r#"
            ---@meta
            ---@attribute valid_guard()

            ---@param value any
            ---@return boolean
            ---@[valid_guard]
            function IsValid(value) end
            "#,
        );
        let mut unrelated = String::from(
            "Helpers = {}
",
        );
        for i in 0..200 {
            unrelated.push_str(&format!(
                "function Helpers.f{i}(x) return x end
"
            ));
        }
        let unrelated_file = ws.def_file("lua/autorun/helpers.lua", &unrelated);
        let shadow_file = ws.def_file(
            "lua/autorun/shadow.lua",
            "function IsValid(value)
    return value ~= nil
end
",
        );

        let db = ws.analysis.compilation.get_db();
        assert!(
            db.get_signature_index()
                .iter()
                .any(|(id, _)| id.get_file_id() == shadow_file
                    && db
                        .get_signature_index()
                        .effective_valid_guard_signature_mask(id)
                        .is_some()),
            "the same-named shadow is a guard"
        );
        let scan = db
            .reader_graph()
            .derivations_of_file(unrelated_file)
            .find(|id| id.kind == DerivationKind::ValidGuardScan)
            .expect("the file has a valid-guard scan");
        let reads = db
            .reader_graph()
            .reads_of(scan)
            .filter(|key| !matches!(key, crate::db_index::derivation::FactKey::ValidGuardName(_)))
            .count();
        assert!(
            reads < 20,
            "the scan read {reads} facts besides guard names"
        );
    }

    /// Removing the file that shadows a valid-guard annotation drops its
    /// contribution explicitly: the incremental rebuild must agree exactly
    /// with a fresh workspace that never contained the shadow.
    #[test]
    fn incremental_valid_guard_rebuild_matches_fresh_after_shadow_removal() {
        use crate::Emmyrc;

        const ANNOTATION: &str = r#"
            ---@meta
            ---@attribute valid_guard()

            ---@class Entity

            ---@param value any
            ---@return TypeGuard<Entity>
            ---@[valid_guard]
            function IsValid(value) end

            ---@class Widget

            ---@param value any
            ---@return TypeGuard<Widget>
            ---@[valid_guard]
            function Widget:IsValid() end
        "#;
        const SHADOW: &str = r#"
            function IsValid(value)
                return value ~= nil
            end
        "#;

        fn effective_snapshot(db: &crate::DbIndex) -> Vec<(LuaSignatureId, Option<GmodStateMask>)> {
            let index = db.get_signature_index();
            let mut entries: Vec<_> = index
                .iter()
                .map(|(id, _)| (*id, index.effective_valid_guard_signature_mask(id)))
                .collect();
            entries.sort_by_key(|(id, _)| (id.get_file_id(), id.get_position()));
            entries
        }

        fn workspace_with_annotation() -> VirtualWorkspace {
            let mut ws = VirtualWorkspace::new();
            let mut emmyrc = Emmyrc::default();
            emmyrc.gmod.enabled = true;
            ws.update_emmyrc(emmyrc);
            let uri = ws
                .virtual_url_generator
                .new_uri("lua/includes/valid_guard_anno.lua");
            ws.analysis
                .update_file_by_uri(&uri, Some(ANNOTATION.to_string()))
                .map(|(id, _)| id)
                .expect("annotation file indexed");
            ws
        }

        let mut ws = workspace_with_annotation();
        let shadow_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/shared/shadow.lua");
        let shadow_file = ws
            .analysis
            .update_file_by_uri(&shadow_uri, Some(SHADOW.to_string()))
            .map(|(id, _)| id)
            .expect("shadow file indexed");
        let before = effective_snapshot(ws.analysis.compilation.get_db());
        assert!(
            before
                .iter()
                .any(|(id, mask)| id.get_file_id() == shadow_file && mask.is_some()),
            "the shadowing source contributes to the effective set while present",
        );

        ws.analysis.update_file_by_uri(&shadow_uri, None);
        let after = effective_snapshot(ws.analysis.compilation.get_db());
        assert!(
            after.iter().all(|(id, _)| id.get_file_id() != shadow_file),
            "the removed shadow leaves no signature behind at all",
        );

        let fresh = workspace_with_annotation();
        assert_eq!(
            after,
            effective_snapshot(fresh.analysis.compilation.get_db()),
            "incremental rebuild after removal agrees with a fresh workspace",
        );
    }
}
