//! Edits move the positions that facts are keyed and valued by.
//!
//! Re-indexing a file rebuilds its facts at their new positions. A fact of
//! another file read one of them under its old position: [`EditMaps::map_key`]
//! names the fact it read in new coordinates, and [`fingerprint_before_edits`]
//! fingerprints the current value with the edited files' identities mapped
//! back to their old positions, so a reader whose input only moved compares
//! equal and is not re-run.

use std::cell::{Cell, RefCell};
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};

use rowan::{TextRange, TextSize};
use rustc_hash::FxHashMap;

use super::{CompactDerivationId, FactKey, Fingerprint};
use crate::{
    DynamicFieldOwner, FileId, InFiled, LuaDeclId, LuaDeclOrMemberId, LuaDefinitionId, LuaMemberId,
    LuaMemberKey, LuaMemberOwner, LuaOperatorOwner, LuaSignatureId, PositionMap, SelfRefId,
    VarRefId, VarRefRootId,
};
use glua_parser::{LuaSyntaxId, LuaSyntaxKind};

/// The position maps of the files one update re-indexed.
#[derive(Debug, Default, Clone)]
pub struct EditMaps {
    maps: FxHashMap<FileId, PositionMap>,
}

impl EditMaps {
    pub fn new(maps: impl IntoIterator<Item = (FileId, PositionMap)>) -> Self {
        Self {
            maps: maps
                .into_iter()
                .filter(|(_, map)| !map.is_identity())
                .collect(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.maps.is_empty()
    }

    pub fn files(&self) -> impl Iterator<Item = FileId> + '_ {
        self.maps.keys().copied()
    }

    /// Whether these edits change `file_id`'s text.
    pub fn edits(&self, file_id: FileId) -> bool {
        self.maps.contains_key(&file_id)
    }

    pub fn map(&self, file_id: FileId) -> Option<PositionMap> {
        self.maps.get(&file_id).cloned()
    }

    /// These edits followed by `later`, edits of the text these produced.
    pub fn then(&self, later: &Self) -> Self {
        let mut maps = self.maps.clone();
        for (file_id, map) in &later.maps {
            let composed = maps
                .get(file_id)
                .map_or_else(|| map.clone(), |earlier| earlier.then(map));
            maps.insert(*file_id, composed);
        }
        Self::new(maps)
    }

    pub(crate) fn inverse(&self) -> Self {
        Self {
            maps: self
                .maps
                .iter()
                .map(|(file_id, map)| (*file_id, map.inverse()))
                .collect(),
        }
    }

    fn position(&self, file_id: FileId, position: TextSize) -> Option<TextSize> {
        match self.maps.get(&file_id) {
            Some(map) => map.map(position),
            None => Some(position),
        }
    }

    fn range(&self, file_id: FileId, range: TextRange) -> Option<TextRange> {
        match self.maps.get(&file_id) {
            Some(map) => map.map_range(range),
            None => Some(range),
        }
    }

    fn syntax_id(&self, file_id: FileId, id: LuaSyntaxId) -> Option<LuaSyntaxId> {
        Some(id.with_range(self.range(file_id, id.get_range())?))
    }

    fn decl_id(&self, id: LuaDeclId) -> Option<LuaDeclId> {
        Some(LuaDeclId::new(
            id.file_id,
            self.position(id.file_id, id.position)?,
        ))
    }

    fn member_id(&self, id: LuaMemberId) -> Option<LuaMemberId> {
        Some(LuaMemberId::new_in_slot(
            self.syntax_id(id.file_id, id.get_syntax_id())?,
            id.file_id,
            id.get_slot(),
        ))
    }

    fn signature_id(&self, id: LuaSignatureId) -> Option<LuaSignatureId> {
        Some(LuaSignatureId::new(
            id.get_file_id(),
            self.position(id.get_file_id(), id.get_position())?,
        ))
    }

    /// A chunk is all of its file's text, so it takes in what an edit adds at
    /// either end.
    fn derivation_id(&self, id: CompactDerivationId) -> Option<CompactDerivationId> {
        let id = id.to_id();
        let moved = id.moved_by(|site| {
            if id.syntax_id().get_kind() == LuaSyntaxKind::Chunk {
                let end = self.position(id.file_id, site.end())?;
                Some(TextRange::new(site.start(), end))
            } else if site.is_empty() {
                let position = self.position(id.file_id, site.start())?;
                Some(TextRange::empty(position))
            } else {
                self.range(id.file_id, site)
            }
        })?;
        Some(CompactDerivationId::from_id(moved))
    }

    fn site(&self, site: &InFiled<TextRange>) -> Option<InFiled<TextRange>> {
        Some(InFiled::new(
            site.file_id,
            self.range(site.file_id, site.value)?,
        ))
    }

    fn definition_id(&self, id: &LuaDefinitionId) -> Option<LuaDefinitionId> {
        Some(match id {
            LuaDefinitionId::Declaration(decl_id) => {
                LuaDefinitionId::Declaration(self.decl_id(*decl_id)?)
            }
            LuaDefinitionId::Assignment {
                file_id,
                assignment,
                target_idx,
            } => LuaDefinitionId::Assignment {
                file_id: *file_id,
                assignment: self.syntax_id(*file_id, *assignment)?,
                target_idx: *target_idx,
            },
        })
    }

    fn decl_or_member_id(&self, id: &LuaDeclOrMemberId) -> Option<LuaDeclOrMemberId> {
        Some(match id {
            LuaDeclOrMemberId::Decl(id) => LuaDeclOrMemberId::Decl(self.decl_id(*id)?),
            LuaDeclOrMemberId::Member(id) => LuaDeclOrMemberId::Member(self.member_id(*id)?),
        })
    }

    fn self_ref_id(&self, id: &SelfRefId) -> Option<SelfRefId> {
        Some(SelfRefId {
            self_decl_id: self.decl_id(id.self_decl_id)?,
            receiver: self.decl_or_member_id(&id.receiver)?,
        })
    }

    /// A variable reference in the coordinates after the edits. A global
    /// name's position is not part of its identity, so it stays.
    fn var_ref_id(&self, id: &VarRefId) -> Option<VarRefId> {
        Some(match id {
            VarRefId::VarRef(decl_id) => VarRefId::VarRef(self.decl_id(*decl_id)?),
            VarRefId::SelfRef(self_ref) => VarRefId::SelfRef(self.self_ref_id(self_ref)?),
            VarRefId::IndexRef(root, path) => VarRefId::IndexRef(
                match root {
                    VarRefRootId::Decl(id) => VarRefRootId::Decl(self.decl_id(*id)?),
                    VarRefRootId::Member(id) => VarRefRootId::Member(self.member_id(*id)?),
                    VarRefRootId::SelfRef(self_ref) => {
                        VarRefRootId::SelfRef(self.self_ref_id(self_ref)?)
                    }
                    VarRefRootId::Global(..) => root.clone(),
                },
                path.clone(),
            ),
            VarRefId::GlobalName(..) => id.clone(),
        })
    }

    fn member_owner(&self, owner: &LuaMemberOwner) -> Option<LuaMemberOwner> {
        Some(match owner {
            LuaMemberOwner::Element(site) => LuaMemberOwner::Element(self.site(site)?),
            other => other.clone(),
        })
    }

    /// A member key naming the edited files' table literals, in the
    /// coordinates after the edits.
    fn member_key(&self, key: &LuaMemberKey) -> Option<LuaMemberKey> {
        let LuaMemberKey::ExprType(typ) = key else {
            return Some(key.clone());
        };
        let mut typ = typ.as_ref().clone();
        for (file_id, map) in &self.maps {
            let result = crate::db_index::remap_identities_in_type(
                &typ,
                &crate::FileRemap::unvalidated(*file_id, map.clone()),
            );
            if result.lost {
                return None;
            }
            if let Some(moved) = result.typ {
                typ = moved;
            }
        }
        Some(LuaMemberKey::ExprType(Box::new(typ)))
    }

    /// `key` in the coordinates after the edits, or `None` when a position it
    /// names fell inside an edited hunk.
    pub fn map_key(&self, key: &FactKey) -> Option<FactKey> {
        use FactKey as K;
        Some(match key {
            K::TypeCacheDecl(id) => K::TypeCacheDecl(self.decl_id(*id)?),
            K::TypeCacheMember(id) => {
                K::TypeCacheMember(super::CompactMemberId::from_id(self.member_id(id.to_id())?))
            }
            K::TypeCacheSyntax(id) => {
                let id = id.to_in_filed();
                K::TypeCacheSyntax(super::CompactSyntaxId::from_in_filed(InFiled::new(
                    id.file_id,
                    self.syntax_id(id.file_id, id.value)?,
                )))
            }
            K::TypeFallbackDecl(id) => K::TypeFallbackDecl(self.decl_id(*id)?),
            K::TypeFallbackMember(id) => {
                K::TypeFallbackMember(super::CompactMemberId::from_id(self.member_id(id.to_id())?))
            }
            K::TypeFallbackSyntax(id) => {
                let id = id.to_in_filed();
                K::TypeFallbackSyntax(super::CompactSyntaxId::from_in_filed(InFiled::new(
                    id.file_id,
                    self.syntax_id(id.file_id, id.value)?,
                )))
            }
            K::TypeContrib(id) => K::TypeContrib(self.derivation_id(*id)?),
            K::PathClassContrib(id) => K::PathClassContrib(self.derivation_id(*id)?),
            K::DeclContrib(id) => K::DeclContrib(self.derivation_id(*id)?),
            K::ReferenceContrib(id) => K::ReferenceContrib(self.derivation_id(*id)?),
            K::OperatorContrib(id) => K::OperatorContrib(self.derivation_id(*id)?),
            K::DefinitionFact(id) => K::definition_fact(self.definition_id(id)?),
            K::DeclClaim(id) => K::DeclClaim(self.decl_id(*id)?),
            K::MemberCollection(id) => K::member_collection(self.member_id(id.to_id())?),
            K::Decl(id) => K::Decl(self.decl_id(*id)?),
            K::DeclDefault(id) => K::DeclDefault(self.decl_id(*id)?),
            K::DeclReferences(id) => K::DeclReferences(self.decl_id(*id)?),
            K::Member(id) => K::member(self.member_id(id.to_id())?),
            K::MemberObject(id) => K::member_object(self.member_id(id.to_id())?),
            K::MemberHome(id) => K::member_home(self.member_id(id.to_id())?),
            K::MemberTransfer(id) => K::member_transfer(self.member_id(id.to_id())?),
            K::MemberMarks(id) => K::member_marks(self.member_id(id.to_id())?),
            K::MemberSlot(boxed) => {
                K::member_slot(self.member_owner(&boxed.0)?, self.member_key(&boxed.1)?)
            }
            K::MemberSlotHistory(boxed) => {
                K::member_slot_history(self.member_owner(&boxed.0)?, self.member_key(&boxed.1)?)
            }
            K::MemberKey(key) => K::member_key(self.member_key(key)?),
            K::MemberOwnerMap(owner) => K::member_owner_map(self.member_owner(owner)?),
            K::MemberOwnerHistory(owner) => K::member_owner_history(self.member_owner(owner)?),
            K::MemberOwnerExprKeys(owner) => K::member_owner_expr_keys(self.member_owner(owner)?),
            K::MemberOwnerFields(owner) => K::member_owner_fields(self.member_owner(owner)?),
            K::MemberOwnerPresence(owner) => K::member_owner_presence(self.member_owner(owner)?),
            K::DefinitionSite(site) => K::DefinitionSite(self.site(site)?),
            K::Metatable(site) => K::Metatable(self.site(site)?),
            K::CallTarget(site) => K::CallTarget(self.site(site)?),
            K::CallTargetRole(site) => K::CallTargetRole(self.site(site)?),
            K::CallSiteParam(site) => K::CallSiteParam(self.site(site)?),
            K::TableClass(site) => K::TableClass(self.site(site)?),
            K::DynamicFieldSite(site) => K::DynamicFieldSite(self.site(site)?),
            K::InstalledSite(site) => K::InstalledSite(self.site(site)?),
            K::NetCall(site) if site.value == crate::db_index::TOP_LEVEL_BODY => key.clone(),
            K::NetCall(site) => K::NetCall(self.site(site)?),
            K::NetHelper(site) => K::NetHelper(self.site(site)?),
            K::NetReadSite(site) => K::NetReadSite(self.site(site)?),
            K::NetDefinitionUses(site) => K::NetDefinitionUses(self.site(site)?),
            K::Syntax(site) => K::Syntax(self.site(site)?),
            K::FunctionScope(site) => K::FunctionScope(InFiled::new(
                site.file_id,
                self.position(site.file_id, site.value)?,
            )),
            K::Signature(id) => K::Signature(self.signature_id(*id)?),
            K::SignatureDecl(id) => K::SignatureDecl(self.signature_id(*id)?),
            K::SignatureReturnsNever(id) => K::SignatureReturnsNever(self.signature_id(*id)?),
            K::SignatureTraits(id) => K::SignatureTraits(self.signature_id(*id)?),
            K::SignaturePerCall(id) => K::SignaturePerCall(self.signature_id(*id)?),
            K::SignatureCall(id) => K::SignatureCall(self.signature_id(*id)?),
            K::SignatureTypedParams(id) => K::SignatureTypedParams(self.signature_id(*id)?),
            K::SignatureNarrowing(id) => K::SignatureNarrowing(self.signature_id(*id)?),
            K::SignatureAccepts(id, passed) => {
                K::SignatureAccepts(self.signature_id(*id)?, *passed)
            }
            K::ValidGuard(id) => K::ValidGuard(self.signature_id(*id)?),
            K::InferredGuard(id) => K::InferredGuard(self.signature_id(*id)?),
            K::OrdinaryParam(id, idx) => K::OrdinaryParam(self.signature_id(*id)?, *idx),
            K::CallbackParam(id, idx) => K::CallbackParam(self.signature_id(*id)?, *idx),
            K::RegistryPayload(id, idx) => K::RegistryPayload(self.signature_id(*id)?, *idx),
            K::Contrib(id, idx) => K::Contrib(self.signature_id(*id)?, *idx),
            K::ReceiverAuthority(id) => K::ReceiverAuthority(self.signature_id(*id)?),
            K::CallbackParams(id) => K::CallbackParams(self.signature_id(*id)?),
            K::InstallerSummary(id) => K::InstallerSummary(self.signature_id(*id)?),
            K::CallRole(boxed) => match boxed.as_ref() {
                super::CallRoleKey::Signature(id) => {
                    K::call_role(super::CallRoleKey::Signature(self.signature_id(*id)?))
                }
                _ => key.clone(),
            },
            K::SpecialCall(file_id, position) => {
                K::SpecialCall(*file_id, self.position(*file_id, *position)?)
            }
            K::SpecialCallForDecl(file_id, decl_id) => {
                K::SpecialCallForDecl(*file_id, self.decl_id(*decl_id)?)
            }
            K::SpecialCallFor(file_id, var_ref_id) => {
                K::special_call_for(*file_id, self.var_ref_id(var_ref_id)?)
            }
            K::GmodRealmAt(file_id, offset) => {
                K::GmodRealmAt(*file_id, self.position(*file_id, *offset)?)
            }
            K::GmodMemberRealmAt(file_id, offset) => {
                K::GmodMemberRealmAt(*file_id, self.position(*file_id, *offset)?)
            }
            K::DynamicFieldWildcards(owner) => match owner.as_ref() {
                DynamicFieldOwner::Table(site) => {
                    K::dynamic_field_wildcards(DynamicFieldOwner::Table(self.site(site)?))
                }
                _ => key.clone(),
            },
            K::DynamicFieldFinite(owner) => match owner.as_ref() {
                DynamicFieldOwner::Table(site) => {
                    K::dynamic_field_finite(DynamicFieldOwner::Table(self.site(site)?))
                }
                _ => key.clone(),
            },
            K::DynamicField(boxed) => match &boxed.0 {
                DynamicFieldOwner::Table(site) => {
                    K::dynamic_field(DynamicFieldOwner::Table(self.site(site)?), boxed.1.clone())
                }
                _ => key.clone(),
            },
            K::InstalledField(boxed) => match &boxed.0 {
                DynamicFieldOwner::Table(site) => {
                    K::installed_field(DynamicFieldOwner::Table(self.site(site)?), boxed.1.clone())
                }
                _ => key.clone(),
            },
            K::OperatorOwner(owner) => match owner.as_ref() {
                LuaOperatorOwner::Table(site) => {
                    K::operator_owner(LuaOperatorOwner::Table(self.site(site)?))
                }
                _ => key.clone(),
            },
            K::PropertyMember(id) => {
                K::PropertyMember(super::CompactMemberId::from_id(self.member_id(id.to_id())?))
            }
            K::PropertyDecl(id) => K::PropertyDecl(self.decl_id(*id)?),
            K::PropertyDeclMarks(id) => K::PropertyDeclMarks(self.decl_id(*id)?),
            K::PropertySignature(id) => K::PropertySignature(self.signature_id(*id)?),
            K::PropertySignatureAttributes(id) => {
                K::PropertySignatureAttributes(self.signature_id(*id)?)
            }
            K::PropertyTypeDecl(_) => key.clone(),
            other => other.clone(),
        })
    }
}

/// How many threads are fingerprinting with edits mapped back: a cheap guard
/// in front of the thread-local lookup every positional hash makes.
static MAPPING_BACK: AtomicUsize = AtomicUsize::new(0);

fn any_thread_mapping_back() -> bool {
    MAPPING_BACK.load(Ordering::Relaxed) != 0
}

/// How many threads are hashing with positions set aside
/// ([`hash_apart_from_positions`]): the same guard for that lookup.
static SETTING_ASIDE: AtomicUsize = AtomicUsize::new(0);

/// Combined active count of [`MAPPING_BACK`] and [`SETTING_ASIDE`] so the hot
/// positional hash fast path performs a single relaxed atomic load.
static ACTIVE_POSITION_MODES: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static BACK_MAPS: RefCell<Option<EditMaps>> = const { RefCell::new(None) };
    static NAMED_EDITED: Cell<bool> = const { Cell::new(false) };
    static HASHING: Cell<bool> = const { Cell::new(false) };
    static FINGERPRINTING: Cell<bool> = const { Cell::new(false) };
    static FACT_FILE: Cell<Option<FileId>> = const { Cell::new(None) };
    static SET_ASIDE: RefCell<Option<SetAside>> = const { RefCell::new(None) };
}

/// Runs `f` with `file_id` as the file whose positions bare ranges, offsets
/// and syntax ids name while fingerprinting (see [`hash_local`]).
pub fn in_file<T>(file_id: Option<FileId>, f: impl FnOnce() -> T) -> T {
    let outer = FACT_FILE.with(|current| current.replace(file_id));
    let _restore = super::OnDrop(|| FACT_FILE.with(|current| current.set(outer)));
    f()
}

/// Hashes a position that does not carry its file: one of the file whose
/// fact is being fingerprinted ([`in_file`]).
#[inline(always)]
pub fn hash_local<P: FilePosition + ?Sized, H: Hasher>(position: &P, state: &mut H) {
    if ACTIVE_POSITION_MODES.load(Ordering::Relaxed) == 0 {
        position.hash_in_file(FileId::VIRTUAL, state);
        return;
    }
    let file_id = FACT_FILE.with(Cell::get).unwrap_or(FileId::VIRTUAL);
    position.hash_in_file(file_id, state);
}

/// A position of the file whose fact is being fingerprinted, hashed as
/// [`hash_local`] hashes it.
pub struct Local<'a, P: ?Sized>(pub &'a P);

impl<P: FilePosition + ?Sized> Hash for Local<'_, P> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_local(self.0, state);
    }
}

/// Whether a fact value is being fingerprinted on this thread: types whose
/// ordinary hash is a cheap bucketing summary hash their whole content then.
pub fn fingerprinting() -> bool {
    FINGERPRINTING.with(Cell::get)
}

/// Whether fingerprints on this thread are being taken with edits mapped
/// back. A fingerprint folded incrementally at write time cannot be mapped,
/// so it is recomputed from its entries then.
pub fn mapping_back() -> bool {
    any_thread_mapping_back() && BACK_MAPS.with(|maps| maps.borrow().is_some())
}

/// Whether fingerprints on this thread are being taken with an edit of
/// `file_id` mapped back.
pub fn maps_back(file_id: FileId) -> bool {
    let maps_back = any_thread_mapping_back()
        && BACK_MAPS.with(|maps| {
            maps.borrow()
                .as_ref()
                .is_some_and(|maps| maps.edits(file_id))
        });
    if maps_back {
        NAMED_EDITED.set(true);
    }
    maps_back
}

/// Runs `fingerprint` with the edited files' identities hashing as their
/// positions before `edits`.
pub fn fingerprint_before_edits(
    edits: &EditMaps,
    fingerprint: impl FnOnce() -> Fingerprint,
) -> Fingerprint {
    fingerprint_naming_edited(edits, fingerprint).0
}

/// [`fingerprint_before_edits`], and whether the value names a position in a
/// file `edits` change: one that names none fingerprints the same before any
/// edit of those files.
pub fn fingerprint_naming_edited(
    edits: &EditMaps,
    fingerprint: impl FnOnce() -> Fingerprint,
) -> (Fingerprint, bool) {
    if edits.is_empty() {
        return (fingerprint(), false);
    }
    NAMED_EDITED.set(false);
    BACK_MAPS.with(|maps| *maps.borrow_mut() = Some(edits.inverse()));
    MAPPING_BACK.fetch_add(1, Ordering::Relaxed);
    ACTIVE_POSITION_MODES.fetch_add(1, Ordering::Relaxed);
    let _restore = super::OnDrop(|| {
        ACTIVE_POSITION_MODES.fetch_sub(1, Ordering::Relaxed);
        MAPPING_BACK.fetch_sub(1, Ordering::Relaxed);
        BACK_MAPS.with(|maps| *maps.borrow_mut() = None);
    });
    (fingerprint(), NAMED_EDITED.get())
}

/// Runs `f` with fingerprints taken as they stand, even inside
/// [`fingerprint_before_edits`]: for a value stored while one is taken.
pub fn unmapped<T>(f: impl FnOnce() -> T) -> T {
    let mut maps = BACK_MAPS.with(|maps| maps.borrow_mut().take());
    let _restore = super::OnDrop(move || BACK_MAPS.with(|slot| *slot.borrow_mut() = maps.take()));
    f()
}

/// Hashes a fact value; inside [`fingerprint_before_edits`] its positional
/// identities hash as their pre-edit form. Map lookups made while computing
/// the fingerprint happen outside this and hash normally.
pub(super) fn hash_value<T: Hash + ?Sized, H: Hasher>(value: &T, state: &mut H) {
    let _hashing = HashingValue::begin();
    value.hash(state);
}

/// Marks this thread as hashing a fact value, until it is dropped.
struct HashingValue {
    fingerprinting: bool,
    hashing: bool,
}

impl HashingValue {
    fn begin() -> Self {
        let mapping = mapping_back();
        Self {
            fingerprinting: FINGERPRINTING.replace(true),
            hashing: HASHING.replace(mapping || HASHING.get()),
        }
    }
}

impl Drop for HashingValue {
    fn drop(&mut self) {
        HASHING.set(self.hashing);
        FINGERPRINTING.set(self.fingerprinting);
    }
}

/// The positions [`hash_apart_from_positions`] leaves out.
#[derive(Default)]
struct SetAside {
    listed: Vec<u64>,
    /// Where each was listed, once they are listed once each.
    places: Option<FxHashMap<u64, usize>>,
}

/// Lists each position set aside from here on once, and hashes its place in the
/// list: what one part of a value names then hashes alike wherever it recurs.
pub fn list_positions_once() {
    if SETTING_ASIDE.load(Ordering::Relaxed) == 0 {
        return;
    }
    SET_ASIDE.with_borrow_mut(|set_aside| {
        if let Some(set_aside) = set_aside {
            set_aside.places.get_or_insert_default();
        }
    });
}

/// Hashes `value` as a fingerprint does but with every file and position it
/// names left out, and returns that hash with those, each packed file-major,
/// in the order it named them. An edit that only moves positions leaves the
/// hash as it is and the positions in the same order, and the hash is the same
/// whichever id a file was opened under.
pub fn hash_apart_from_positions<T: Hash + ?Sized>(value: &T) -> (u64, Vec<u64>) {
    let mut outer = SET_ASIDE.with(|positions| positions.replace(Some(SetAside::default())));
    let fingerprinting = FINGERPRINTING.with(|flag| flag.replace(true));
    SETTING_ASIDE.fetch_add(1, Ordering::Relaxed);
    ACTIVE_POSITION_MODES.fetch_add(1, Ordering::Relaxed);
    let mut state = std::collections::hash_map::DefaultHasher::new();
    let mut positions = Vec::new();
    {
        let _restore = super::OnDrop(|| {
            ACTIVE_POSITION_MODES.fetch_sub(1, Ordering::Relaxed);
            SETTING_ASIDE.fetch_sub(1, Ordering::Relaxed);
            FINGERPRINTING.with(|flag| flag.set(fingerprinting));
            positions = SET_ASIDE
                .with(|set_aside| set_aside.replace(outer.take()))
                .unwrap_or_default()
                .listed;
        });
        value.hash(&mut state);
    }
    (state.finish(), positions)
}

/// Sets a position of `file_id` aside instead of hashing it, inside
/// [`hash_apart_from_positions`]. Returns whether it did.
fn set_aside<H: Hasher>(file_id: FileId, offset: u32, state: &mut H) -> bool {
    if SETTING_ASIDE.load(Ordering::Relaxed) == 0 {
        return false;
    }
    SET_ASIDE.with(|positions| {
        let mut positions = positions.borrow_mut();
        let Some(SetAside { listed, places }) = positions.as_mut() else {
            return false;
        };
        let position = (u64::from(file_id.id) << 32) | u64::from(offset);
        let Some(places) = places else {
            listed.push(position);
            return true;
        };
        let place = *places.entry(position).or_insert_with(|| {
            listed.push(position);
            listed.len()
        });
        place.hash(state);
        true
    })
}

/// Where a positional identity starts.
trait Offset {
    fn offset(&self) -> u32;
}

impl Offset for TextSize {
    fn offset(&self) -> u32 {
        u32::from(*self)
    }
}

impl Offset for TextRange {
    fn offset(&self) -> u32 {
        u32::from(self.start())
    }
}

impl Offset for LuaSyntaxId {
    fn offset(&self) -> u32 {
        u32::from(self.get_range().start())
    }
}

/// What a positional identity in `file_id` hashes as right now: `None` to
/// hash it as it is.
fn mapped<T>(file_id: FileId, map: impl FnOnce(&EditMaps) -> Option<T>) -> Option<Option<T>> {
    if !any_thread_mapping_back() || !HASHING.with(Cell::get) {
        return None;
    }
    BACK_MAPS.with(|maps| {
        let maps = maps.borrow();
        let maps = maps.as_ref()?;
        maps.maps.contains_key(&file_id).then(|| {
            NAMED_EDITED.set(true);
            map(maps)
        })
    })
}

/// Hashes a position of `file_id`, or a lost marker when it has no pre-edit
/// image.
#[inline(always)]
fn hash_mapped<T: Hash + Offset, H: Hasher>(
    file_id: FileId,
    value: &T,
    map: impl FnOnce(&EditMaps) -> Option<T>,
    state: &mut H,
) {
    if ACTIVE_POSITION_MODES.load(Ordering::Relaxed) == 0 {
        value.hash(state);
        return;
    }
    hash_mapped_slow(file_id, value, map, state);
}

#[cold]
#[inline(never)]
fn hash_mapped_slow<T: Hash + Offset, H: Hasher>(
    file_id: FileId,
    value: &T,
    map: impl FnOnce(&EditMaps) -> Option<T>,
    state: &mut H,
) {
    if set_aside(file_id, value.offset(), state) {
        return;
    }
    match mapped(file_id, map) {
        None => value.hash(state),
        Some(Some(old)) => old.hash(state),
        Some(None) => u64::MAX.hash(state),
    }
}

/// Hashes a file's id, or sets it aside as [`hash_apart_from_positions`] does
/// a position: ids number files in the order they were opened.
#[inline(always)]
pub fn hash_file<H: Hasher>(file_id: FileId, state: &mut H) {
    if ACTIVE_POSITION_MODES.load(Ordering::Relaxed) == 0 {
        file_id.hash(state);
        return;
    }
    hash_file_slow(file_id, state);
}

#[cold]
#[inline(never)]
fn hash_file_slow<H: Hasher>(file_id: FileId, state: &mut H) {
    if !set_aside(file_id, 0, state) {
        file_id.hash(state);
    }
}

/// Hashes `file_id` and a position in it, which name something together.
#[inline(always)]
fn hash_identity<T: Hash + Offset, H: Hasher>(
    file_id: FileId,
    value: &T,
    map: impl FnOnce(&EditMaps) -> Option<T>,
    state: &mut H,
) {
    if ACTIVE_POSITION_MODES.load(Ordering::Relaxed) == 0 {
        file_id.hash(state);
        value.hash(state);
        return;
    }
    hash_identity_slow(file_id, value, map, state);
}

#[cold]
#[inline(never)]
fn hash_identity_slow<T: Hash + Offset, H: Hasher>(
    file_id: FileId,
    value: &T,
    map: impl FnOnce(&EditMaps) -> Option<T>,
    state: &mut H,
) {
    if !set_aside(file_id, value.offset(), state) {
        file_id.hash(state);
        hash_mapped_slow(file_id, value, map, state);
    }
}

impl Hash for LuaSignatureId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let file_id = self.get_file_id();
        hash_identity(
            file_id,
            &self.get_position(),
            |maps| maps.position(file_id, self.get_position()),
            state,
        );
    }
}

impl Hash for LuaDeclId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_identity(
            self.file_id,
            &self.position,
            |maps| maps.position(self.file_id, self.position),
            state,
        );
    }
}

impl Hash for LuaMemberId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let id = self.get_syntax_id();
        hash_identity(
            self.file_id,
            &id,
            |maps| maps.syntax_id(self.file_id, id),
            state,
        );
        self.get_slot().hash(state);
    }
}

impl Hash for LuaDefinitionId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            LuaDefinitionId::Declaration(decl_id) => {
                0u8.hash(state);
                decl_id.hash(state);
            }
            LuaDefinitionId::Assignment {
                file_id,
                assignment,
                target_idx,
            } => {
                1u8.hash(state);
                hash_identity(
                    *file_id,
                    assignment,
                    |maps| maps.syntax_id(*file_id, *assignment),
                    state,
                );
                target_idx.hash(state);
            }
        }
    }
}

/// A value that names a position inside the file an [`InFiled`] wraps it in.
pub trait FilePosition {
    fn hash_in_file<H: Hasher>(&self, file_id: FileId, state: &mut H);

    /// Hashes `file_id`, then this in it.
    fn hash_with_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        hash_file(file_id, state);
        self.hash_in_file(file_id, state);
    }
}

impl FilePosition for TextRange {
    fn hash_in_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        hash_mapped(file_id, self, |maps| maps.range(file_id, *self), state);
    }

    fn hash_with_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        hash_identity(file_id, self, |maps| maps.range(file_id, *self), state);
    }
}

impl FilePosition for TextSize {
    fn hash_in_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        hash_mapped(file_id, self, |maps| maps.position(file_id, *self), state);
    }

    fn hash_with_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        hash_identity(file_id, self, |maps| maps.position(file_id, *self), state);
    }
}

impl FilePosition for LuaSyntaxId {
    fn hash_in_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        hash_mapped(file_id, self, |maps| maps.syntax_id(file_id, *self), state);
    }

    fn hash_with_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        hash_identity(file_id, self, |maps| maps.syntax_id(file_id, *self), state);
    }
}

impl<P: FilePosition> FilePosition for Option<P> {
    fn hash_in_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        self.is_some().hash(state);
        if let Some(position) = self {
            position.hash_in_file(file_id, state);
        }
    }
}

impl<P: FilePosition> FilePosition for [P] {
    fn hash_in_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        self.len().hash(state);
        for position in self {
            position.hash_in_file(file_id, state);
        }
    }
}

impl<P: FilePosition> FilePosition for Vec<P> {
    fn hash_in_file<H: Hasher>(&self, file_id: FileId, state: &mut H) {
        self.as_slice().hash_in_file(file_id, state);
    }
}

impl<N: FilePosition> Hash for InFiled<N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.value.hash_with_file(self.file_id, state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db_index::derivation::{DerivationId, DerivationKind};

    const EDITED: FileId = FileId { id: 1 };

    const CONTRIBUTIONS: [fn(DerivationId) -> FactKey; 5] = [
        FactKey::type_contrib,
        FactKey::path_class_contrib,
        FactKey::decl_contrib,
        FactKey::reference_contrib,
        FactKey::operator_contrib,
    ];

    fn at(file_id: FileId, kind: LuaSyntaxKind, start: u32, end: u32) -> DerivationId {
        let range = TextRange::new(TextSize::new(start), TextSize::new(end));
        DerivationId::new(
            DerivationKind::Call,
            file_id,
            LuaSyntaxId::new(kind.into(), range),
        )
    }

    fn call(file_id: FileId, start: u32, end: u32) -> DerivationId {
        at(file_id, LuaSyntaxKind::CallExpr, start, end)
    }

    fn assert_contributions_map(edits: &EditMaps, from: DerivationId, to: Option<DerivationId>) {
        for key_of in CONTRIBUTIONS {
            assert_eq!(edits.map_key(&key_of(from)), to.map(key_of));
        }
    }

    #[test]
    fn what_a_derivation_contributed_is_named_where_its_syntax_moved() {
        let edits = EditMaps::new([(EDITED, PositionMap::new("f()\ng()", "f()\n\n\ng()"))]);
        assert_contributions_map(&edits, call(EDITED, 4, 7), Some(call(EDITED, 6, 9)));
        let elsewhere = call(FileId::new(2), 4, 7);
        assert_contributions_map(&edits, elsewhere, Some(elsewhere));
    }

    #[test]
    fn what_a_derivation_of_destroyed_syntax_contributed_has_no_name() {
        let edits = EditMaps::new([(EDITED, PositionMap::new("f()\ng()\nh()", "f()\nh()"))]);
        assert_contributions_map(&edits, call(EDITED, 5, 7), None);
    }

    #[test]
    fn what_a_derivation_of_a_whole_file_contributed_keeps_its_file() {
        let edits = EditMaps::new([(EDITED, PositionMap::new("f()", "\nf()\n"))]);
        let of_file = DerivationId::of_file(DerivationKind::GmodPost, EDITED);
        assert_contributions_map(&edits, of_file, Some(of_file));
        let unclaimed = DerivationId::unclaimed_guess(EDITED);
        assert_contributions_map(&edits, unclaimed, Some(unclaimed));
        let workspace = DerivationId::workspace(DerivationKind::GmodLoad);
        assert_contributions_map(&edits, workspace, Some(workspace));
        assert_contributions_map(
            &edits,
            at(EDITED, LuaSyntaxKind::Chunk, 0, 3),
            Some(at(EDITED, LuaSyntaxKind::Chunk, 0, 5)),
        );
    }

    #[test]
    fn what_a_guess_contributed_follows_its_declaration() {
        let guess = |position| DerivationId::guess(LuaDeclId::new(EDITED, TextSize::new(position)));
        let edits = EditMaps::new([(EDITED, PositionMap::new("f(a)", "f( a)"))]);
        assert_contributions_map(&edits, guess(2), Some(guess(3)));
    }
}
