//! Derivations: the re-runnable units that produce every inferred fact.
//!
//! A derivation is identified by the syntax site whose recipe produces it.
//! While one is evaluated, the index accessors report every fact they read
//! (with its fingerprint) and every fact they write here; the engine stores
//! the result in the [`ReaderGraph`] and re-evaluates exactly the readers of
//! facts whose fingerprint changed.

mod frames;
mod graph;
mod guesses;
mod key_index;
mod parts;
mod positions;
mod transport;

pub(crate) use transport::query_requires_canonical as worker_requires_canonical;
pub(crate) use transport::{
    FactStateRef, RecordingSnapshot, ReleaseQuarantine, TaskRecorder, TaskRecording,
    clear_kept_keys, compute_recorded, note_observed_query_read, require_canonical_query,
    worker_query_readiness,
};

use std::cell::RefCell;

use rowan::{TextRange, TextSize};
use rustc_hash::FxHashSet;

mod paged;
pub use frames::{
    CALL_SITE_PARAMS_GATE, DIAGNOSTICS_PHASE_GATE, DYNAMIC_FIELDS_GATE, FORCE_PHASE_GATE, Gates,
    ORDERED_PHASE_GATE, OpenFrame, Provenance, Reuse, ScopeMark, Tainted, check_cache, close_frame,
    consult_absorbed, consult_cycle, consult_gates, consult_realm, consult_scope, consult_unkeyed,
    frame_depth, new_stamp, note_recomputed, note_recomputing, note_written, open_frame,
    open_frame_absorbing, report_frames, reuse, scope_mark, taint, take_reused_across,
};

/// A value an analyzer derivation stores on the index without the index
/// naming its type, fingerprinted on demand.
pub trait DerivedFact: std::any::Any + Send + Sync {
    fn fingerprint(&self) -> Fingerprint;

    /// The files other than `own` whose positions the value names.
    fn named_files(&self, _own: FileId) -> FxHashSet<FileId> {
        FxHashSet::default()
    }

    /// The value with the positions of `remap`'s file it names moved to their
    /// new place: `Unrelated` when none of them moved, `Lost` when one did not
    /// survive the edit.
    fn remap(&self, _remap: &crate::FileRemap) -> crate::Remap<std::sync::Arc<dyn DerivedFact>> {
        crate::Remap::Unrelated
    }

    /// [`Self::remap`] for a value filed in `remap`'s own file, whose positions
    /// there it also holds without naming the file.
    fn remap_own(&self, remap: &crate::FileRemap) -> crate::Remap<std::sync::Arc<dyn DerivedFact>> {
        self.remap(remap)
    }
}

/// Two stored facts are the same when they are one allocation.
impl PartialEq for dyn DerivedFact {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::addr_eq(self, other)
    }
}

/// The workspace call roles and net-helper registry: the folds read it whole,
/// a per-file pass entry by entry, as [`FactKey::CallRole`].
pub trait CallRoles: DerivedFact {
    /// Every entry.
    fn entries(&self) -> Vec<CallRoleKey>;

    /// One entry's fingerprint, [`ABSENT`] when there is none.
    fn entry_fingerprint(&self, key: &CallRoleKey) -> Fingerprint;
}

impl std::fmt::Debug for dyn CallRoles {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CallRoles")
    }
}

impl std::fmt::Debug for dyn DerivedFact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("DerivedFact")
    }
}
pub(crate) use graph::KeySlots;
pub(crate) use graph::SourceRecord;
pub use graph::{KeptRecord, KeyIdx, KeyTable, ReaderGraph, Stop};
pub use guesses::{claim_guess, guess_scope};
pub(crate) use parts::{KeptReads, ReadParts};
pub use parts::{Parts, charge_parts};
pub use positions::{
    EditMaps, FilePosition, Local, fingerprint_before_edits, fingerprint_naming_edited,
    fingerprinting, hash_apart_from_positions, hash_file, hash_local, in_file, list_positions_once,
    mapping_back, maps_back, unmapped,
};

use glua_parser::{LuaSyntaxId, LuaSyntaxKind};
use smol_str::SmolStr;

use crate::{
    DynamicFieldOwner, FileId, GlobalId, InFiled, LuaDeclId, LuaDefinitionId, LuaMemberId,
    LuaMemberKey, LuaMemberOwner, LuaOperatorOwner, LuaSemanticDeclId, LuaSignatureId,
    LuaTypeDeclId, LuaTypeOwner, PassedArgs, WorkspaceId,
};

/// How far an engine run has settled. A read whose answer only holds once no
/// derivation can add a fact any more waits for the stage that answers it,
/// so the order derivations happen to run in cannot decide it.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum AnalysisStage {
    /// Derivations still add facts: a read of one that has not landed, a
    /// field no writer declares included, stays unanswered, and so does a
    /// member slot some of whose writers are untyped.
    Open,
    /// A slot's untyped writers are left out while another has a type.
    SkipUntyped,
    /// Settled: what is still unanswered reads as a floor. Everything outside
    /// an engine run reads at this stage.
    #[default]
    Closed,
}

impl AnalysisStage {
    pub fn next(self) -> Option<Self> {
        match self {
            Self::Open => Some(Self::SkipUntyped),
            Self::SkipUntyped => Some(Self::Closed),
            Self::Closed => None,
        }
    }
}

/// A rule of reading that holds from one [`AnalysisStage`] on. A read that
/// consults one records it, so the engine re-evaluates the reader when the
/// rule starts to hold.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StageRule {
    /// A member slot's untyped writers are left out while another writer has
    /// a type.
    SkipUntypedWriters,
    /// A read of a fact that has not landed answers with a floor: unknown, or
    /// nil for a field no writer declares.
    FloorUnsettled,
    /// The dynamic fields their writers file once the statements settle are
    /// read; before then a run reads none, as a cold build does, rather than
    /// what an earlier run left.
    DynamicFieldsFiled,
}

impl StageRule {
    pub const ALL: [Self; 3] = [
        Self::SkipUntypedWriters,
        Self::FloorUnsettled,
        Self::DynamicFieldsFiled,
    ];

    /// The first stage the rule holds at.
    pub fn holds_from(self) -> AnalysisStage {
        match self {
            Self::SkipUntypedWriters => AnalysisStage::SkipUntyped,
            Self::FloorUnsettled => AnalysisStage::Closed,
            Self::DynamicFieldsFiled => DerivationKind::DynamicFieldWrite.first_stage(),
        }
    }

    /// Whether the rule holds at `stage`.
    pub fn holds_at(self, stage: AnalysisStage) -> bool {
        stage >= self.holds_from()
    }
}

/// One entry of the workspace call roles and net-helper registry, as a
/// per-file pass looks it up: present or absent, so an entry added later
/// reaches exactly the files that asked for it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CallRoleKey {
    /// A global call path's annotated roles.
    Path(SmolStr),
    ClassLoader(SmolStr),
    /// The annotated role presence of methods sharing a receiver method name.
    ReceiverMethod(SmolStr),
    /// The helper body a global function names.
    Global(GlobalId),
    /// The helper body a method name uniquely names.
    Method(SmolStr),
    /// The helper body a signature resolves to.
    Signature(LuaSignatureId),
}

/// Interned string key for [`FactKey`] variants (8 bytes instead of 24-byte
/// `SmolStr`, keeping [`FactKey`] at 24 bytes and [`KeySlot`] at 80 bytes).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FactName(internment::ArcIntern<SmolStr>);

impl FactName {
    pub fn new(name: &str) -> Self {
        Self(crate::db_index::intern_smol_str(name))
    }

    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

impl std::ops::Deref for FactName {
    type Target = str;

    fn deref(&self) -> &str {
        self.0.as_str()
    }
}

impl AsRef<str> for FactName {
    fn as_ref(&self) -> &str {
        self.0.as_str()
    }
}

impl std::borrow::Borrow<str> for FactName {
    fn borrow(&self) -> &str {
        self.0.as_str()
    }
}

impl std::fmt::Debug for FactName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_str(), f)
    }
}

impl std::fmt::Display for FactName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl From<&str> for FactName {
    fn from(name: &str) -> Self {
        Self::new(name)
    }
}

impl From<SmolStr> for FactName {
    fn from(name: SmolStr) -> Self {
        Self::new(name.as_str())
    }
}

impl From<&SmolStr> for FactName {
    fn from(name: &SmolStr) -> Self {
        Self::new(name.as_str())
    }
}

impl From<String> for FactName {
    fn from(name: String) -> Self {
        Self::new(&name)
    }
}

impl From<&String> for FactName {
    fn from(name: &String) -> Self {
        Self::new(name.as_str())
    }
}

impl FactName {
    pub fn as_smol_str(&self) -> &SmolStr {
        &self.0
    }
}

/// Compact 15-byte representation of [`LuaMemberId`] (align 1), packing its
/// `LuaKind` (9 bits: syntax/token flag + 8-bit kind) and `slot` (15 bits)
/// into 3 bytes so `FactKey` fits in 16 bytes with zero heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CompactMemberId([u8; 15]);

const _: () = assert!(std::mem::size_of::<CompactMemberId>() == 15);
const _: () = assert!(std::mem::align_of::<CompactMemberId>() == 1);

impl CompactMemberId {
    #[inline]
    pub fn from_id(id: LuaMemberId) -> Self {
        let syntax = id.get_syntax_id();
        let range = syntax.get_range();
        let raw = syntax.raw_kind().get_raw();
        debug_assert!((raw & 0x7FFF) < 256, "LuaKind discriminant fits in u8");
        let k9 = ((raw >> 7) & 0x100) | (raw & 0xFF);
        let slot = id.get_slot();
        assert!(slot < (1 << 15), "member slot fits in 15 bits");
        let packed = (slot << 9) | u32::from(k9);
        let mut buf = [0u8; 15];
        buf[0..4].copy_from_slice(&id.file_id.id.to_ne_bytes());
        buf[4..8].copy_from_slice(&u32::from(range.start()).to_ne_bytes());
        buf[8..12].copy_from_slice(&u32::from(range.end()).to_ne_bytes());
        buf[12] = packed as u8;
        buf[13] = (packed >> 8) as u8;
        buf[14] = (packed >> 16) as u8;
        Self(buf)
    }

    #[inline]
    pub fn file_id(self) -> FileId {
        FileId::new(u32::from_ne_bytes([
            self.0[0], self.0[1], self.0[2], self.0[3],
        ]))
    }

    #[inline]
    pub fn to_id(self) -> LuaMemberId {
        let file_id = self.file_id();
        let start = TextSize::new(u32::from_ne_bytes([
            self.0[4], self.0[5], self.0[6], self.0[7],
        ]));
        let end = TextSize::new(u32::from_ne_bytes([
            self.0[8], self.0[9], self.0[10], self.0[11],
        ]));
        let packed =
            u32::from(self.0[12]) | (u32::from(self.0[13]) << 8) | (u32::from(self.0[14]) << 16);
        let k9 = (packed & 0x1FF) as u16;
        let raw = ((k9 & 0x100) << 7) | (k9 & 0xFF);
        let slot = packed >> 9;
        LuaMemberId::new_in_slot(
            LuaSyntaxId::new(
                glua_parser::LuaKind::from_raw(raw),
                TextRange::new(start, end),
            ),
            file_id,
            slot,
        )
    }
}

impl std::fmt::Debug for CompactMemberId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.to_id(), f)
    }
}

impl From<LuaMemberId> for CompactMemberId {
    #[inline]
    fn from(id: LuaMemberId) -> Self {
        Self::from_id(id)
    }
}

/// Compact 14-byte representation of [`InFiled<LuaSyntaxId>`] (align 1) so
/// `FactKey::TypeCacheSyntax` fits in 16 bytes without heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CompactSyntaxId([u8; 14]);

const _: () = assert!(std::mem::size_of::<CompactSyntaxId>() == 14);
const _: () = assert!(std::mem::align_of::<CompactSyntaxId>() == 1);

impl CompactSyntaxId {
    #[inline]
    pub fn from_in_filed(id: InFiled<LuaSyntaxId>) -> Self {
        let range = id.value.get_range();
        let raw = id.value.raw_kind().get_raw();
        let mut buf = [0u8; 14];
        buf[0..4].copy_from_slice(&id.file_id.id.to_ne_bytes());
        buf[4..8].copy_from_slice(&u32::from(range.start()).to_ne_bytes());
        buf[8..12].copy_from_slice(&u32::from(range.end()).to_ne_bytes());
        buf[12..14].copy_from_slice(&raw.to_ne_bytes());
        Self(buf)
    }

    #[inline]
    pub fn file_id(self) -> FileId {
        FileId::new(u32::from_ne_bytes([
            self.0[0], self.0[1], self.0[2], self.0[3],
        ]))
    }

    #[inline]
    pub fn to_in_filed(self) -> InFiled<LuaSyntaxId> {
        let file_id = self.file_id();
        let start = TextSize::new(u32::from_ne_bytes([
            self.0[4], self.0[5], self.0[6], self.0[7],
        ]));
        let end = TextSize::new(u32::from_ne_bytes([
            self.0[8], self.0[9], self.0[10], self.0[11],
        ]));
        let raw = u16::from_ne_bytes([self.0[12], self.0[13]]);
        InFiled::new(
            file_id,
            LuaSyntaxId::new(
                glua_parser::LuaKind::from_raw(raw),
                TextRange::new(start, end),
            ),
        )
    }
}

impl std::fmt::Debug for CompactSyntaxId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.to_in_filed(), f)
    }
}

/// Compact 15-byte representation of [`DerivationId`] (align 1) so
/// contribution keys fit in 16-byte [`FactKey`] without heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CompactDerivationId([u8; 15]);

const _: () = assert!(std::mem::size_of::<CompactDerivationId>() == 15);
const _: () = assert!(std::mem::align_of::<CompactDerivationId>() == 1);

impl CompactDerivationId {
    #[inline]
    pub fn from_id(id: DerivationId) -> Self {
        let mut buf = [0u8; 15];
        buf[0..4].copy_from_slice(&id.file_id.id.to_ne_bytes());
        buf[4..8].copy_from_slice(&id.start.to_ne_bytes());
        buf[8..12].copy_from_slice(&id.end.to_ne_bytes());
        buf[12..14].copy_from_slice(
            &(glua_parser::LuaKind::Syntax(id.syntax_kind).get_raw()).to_ne_bytes(),
        );
        buf[14] = id.kind as u8;
        Self(buf)
    }

    #[inline]
    pub fn to_id(self) -> DerivationId {
        let file_id = FileId::new(u32::from_ne_bytes([
            self.0[0], self.0[1], self.0[2], self.0[3],
        ]));
        let start = u32::from_ne_bytes([self.0[4], self.0[5], self.0[6], self.0[7]]);
        let end = u32::from_ne_bytes([self.0[8], self.0[9], self.0[10], self.0[11]]);
        let raw_kind = u16::from_ne_bytes([self.0[12], self.0[13]]);
        let syntax_kind = glua_parser::LuaKind::from_raw(raw_kind).to_syntax();
        let kind = DerivationKind::from_u8(self.0[14]);
        DerivationId {
            kind,
            file_id,
            syntax_kind,
            start,
            end,
        }
    }
}

impl std::fmt::Debug for CompactDerivationId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.to_id(), f)
    }
}

impl From<DerivationId> for CompactDerivationId {
    #[inline]
    fn from(id: DerivationId) -> Self {
        Self::from_id(id)
    }
}

/// One readable fact. Every analysis read of an index lands on exactly one
/// key, and [`crate::DbIndex::fact_fingerprint`] hashes exactly what a read
/// of that key can observe.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FactKey {
    /// A stored declaration type and its fact metadata.
    TypeCacheDecl(LuaDeclId),
    /// A stored member type and its fact metadata.
    TypeCacheMember(CompactMemberId),
    /// A stored syntax-id type and its fact metadata.
    TypeCacheSyntax(CompactSyntaxId),
    /// Which of a file's calls hold a type its source layer did not write:
    /// what a derivation of the file itself reads for a call that holds none.
    CallTypes(FileId),
    /// The type its file's local fallbacks published for a declaration over
    /// what its statements left (see [`writes_fallback_of`]).
    TypeFallbackDecl(LuaDeclId),
    /// [`Self::TypeFallbackDecl`] for a member.
    TypeFallbackMember(CompactMemberId),
    /// [`Self::TypeFallbackDecl`] for a syntax id.
    TypeFallbackSyntax(CompactSyntaxId),
    /// The inference events reported in a file, whichever file holds the type
    /// that carries each.
    InferenceEvents(FileId),
    /// A definition-anchored inferred fact.
    DefinitionFact(Box<LuaDefinitionId>),
    /// A `---` type declaration: its object, alias origin included, and the
    /// flags any of its locations carries, but not where it is declared.
    TypeDecl(LuaTypeDeclId),
    /// Whether a type declaration has any non-auto-generated declaration site.
    TypeDeclNonAuto(LuaTypeDeclId),
    /// Where a type declaration is declared: its locations and their flags.
    TypeDeclLocations(LuaTypeDeclId),
    /// The files a type declaration is declared in and the flags each location
    /// carries, not where in the file. Read out of its
    /// [`FactKey::TypeDeclLocations`].
    TypeDeclFiles(LuaTypeDeclId),
    /// A type declaration's supertypes.
    TypeSupers(LuaTypeDeclId),
    /// A type declaration's distinct supertypes in order, not where each is
    /// declared. Read out of its [`FactKey::TypeSupers`].
    TypeSuperTypes(LuaTypeDeclId),
    /// A type declaration's super edges as the file and type of each in
    /// order, not where in the file. Read out of its [`FactKey::TypeSupers`].
    TypeSuperEdges(LuaTypeDeclId),
    /// The gmod realm at each of a type declaration's super edges in a file,
    /// in order. Read out of the file's [`FactKey::GmodRealm`]; the type index
    /// also notes it written when the edges in the file change.
    TypeSuperRealms(LuaTypeDeclId, FileId),
    /// A type declaration's generic parameters.
    TypeGenericParams(LuaTypeDeclId),
    /// A type declaration as the source layer declares it: whether it does,
    /// its kind and attribute type.
    SourceTypeDecl(LuaTypeDeclId),
    /// The type declaration locations and super edges one derivation added.
    TypeContrib(CompactDerivationId),
    /// The class a registration turned a table literal into.
    TableClass(InFiled<TextRange>),
    /// The global-path class candidates one derivation proposed.
    PathClassContrib(CompactDerivationId),
    /// The declarations one derivation synthesized.
    DeclContrib(CompactDerivationId),
    /// The member-key references one derivation added.
    ReferenceContrib(CompactDerivationId),
    /// What one dynamic-field write site filed: an assignment or function
    /// statement, or a call, by its range.
    DynamicFieldSite(InFiled<TextRange>),
    /// The installed registry bindings published by one call site, by its
    /// range.
    InstalledSite(InFiled<TextRange>),
    /// The installed registry bindings of one named slot: a distinct fact
    /// from legacy dynamic-field writers, so a legacy write never wakes an
    /// installed-only reader.
    InstalledField(Box<(DynamicFieldOwner, FactName)>),
    /// The direct subtypes of a type declaration.
    SubTypes(LuaTypeDeclId),
    HasSubTypes(LuaTypeDeclId),
    /// Whether a proper subtype may reach this id through any supported super edge.
    HasNominalSubtypeEvidence(LuaTypeDeclId),
    /// The declarations of one file whose stored type names a class.
    BoundDecls(LuaTypeDeclId, FileId),
    /// The positional claim on a local's type.
    DeclClaim(LuaDeclId),
    /// The raw inferred collection element base assigned directly to a member,
    /// before sibling-collection widening or element appends.
    MemberCollection(CompactMemberId),
    /// Every type declaration (whole-map enumeration).
    TypeDeclScan,
    /// A file's namespace, `using` list and declared types.
    TypeFile(FileId),
    /// One declaration object.
    Decl(LuaDeclId),
    /// A file's whole declaration tree.
    DeclTree(FileId),
    /// A member object with its owner, flags and function scope.
    Member(CompactMemberId),
    /// A member object alone: its key, feature and global id. Read out of its
    /// [`FactKey::Member`].
    MemberObject(CompactMemberId),
    /// Where a member lives now: its owner, whether it is listed there, and
    /// the global path it was homed through. Its own writers and a transfer
    /// both move it.
    MemberHome(CompactMemberId),
    /// The class a scripted-class synthesis moved a member to, and whether a
    /// global path's class change leaves it there.
    MemberTransfer(CompactMemberId),
    /// A member's path provenance, flags and function scope. Read out of its
    /// [`FactKey::Member`].
    MemberMarks(CompactMemberId),
    /// The visible members of one owner under one key.
    MemberSlot(Box<(LuaMemberOwner, LuaMemberKey)>),
    /// The owner-key history of one owner under one key, including owner-only
    /// writes and displaced members.
    MemberSlotHistory(Box<(LuaMemberOwner, LuaMemberKey)>),
    /// Every member of one owner.
    MemberOwnerMap(Box<LuaMemberOwner>),
    /// Every member ever keyed or currently homed under one owner, including
    /// owner-only writes and displaced history.
    MemberOwnerHistory(Box<LuaMemberOwner>),
    /// The members of one owner whose key is an expression.
    MemberOwnerExprKeys(Box<LuaMemberOwner>),
    /// The members of one owner that are not methods: what a structural
    /// check against the owner compares.
    MemberOwnerFields(Box<LuaMemberOwner>),
    /// Whether one owner has a member map at all.
    MemberOwnerPresence(Box<LuaMemberOwner>),
    /// Every current member under one key, across owners.
    MemberKey(Box<LuaMemberKey>),
    /// A file's members and member-function scopes.
    MemberFile(FileId),
    /// A global path's definition sites, class and provenance.
    GlobalPath(GlobalId),
    /// The owner a table literal initialises.
    DefinitionSite(InFiled<TextRange>),
    /// A signature object.
    Signature(LuaSignatureId),
    /// The workspace's effective valid-guard mask for a signature.
    ValidGuard(LuaSignatureId),
    /// The positive guard inferred from a signature's body, and its owner.
    InferredGuard(LuaSignatureId),
    /// One file's valid-guard signatures.
    ValidGuardFile(FileId),
    /// The files that have valid-guard signatures.
    ValidGuardFiles,
    /// Whether a definition of this name is marked `valid_guard`.
    ValidGuardName(FactName),
    /// What a call of the global of this name proves for a reader in this
    /// workspace, when it is a valid guard.
    GlobalValidGuard(FactName, WorkspaceId),
    /// Whether that guard's falsy answer says its argument may be NULL.
    GlobalValidGuardNull(FactName, WorkspaceId),
    /// Whether a definition of this name has a body that asserts some of its
    /// arguments, so a call through the name narrows them.
    AssertingCalleeName(FactName),
    /// A file's signatures and receiver out-param names.
    SignatureFile(FileId),
    /// Out-param member names a receiver type is known to carry.
    ReceiverOutParam(FactName),
    /// A call-site-inferred parameter of a callee.
    Contrib(LuaSignatureId, u32),
    /// The call-site parameter evidence one file holds, every call's and its
    /// callback receivers'.
    CallSiteFile(FileId),
    /// The call-site parameter evidence one call contributed.
    CallSiteParam(InFiled<TextRange>),
    /// The call-site parameter evidence one file's callback receivers
    /// contributed.
    CallSiteCallbacks(FileId),
    /// A module's export and metadata.
    Module(FileId),
    /// A module's workspace, its meta flag and its legacy environments: what
    /// a reader asking where a file belongs sees, not its path or name.
    ModuleMeta(FileId),
    /// The modules whose name (last path segment) is this: every module
    /// lookup of a path ending in it.
    ModuleName(FactName),
    /// The modules filed at one full module path.
    ModulePath(FactName),
    /// The legacy `module()` namespaces under this first path segment.
    ModuleNamespace(FactName),
    /// The set of modules: their files, paths and workspaces.
    ModuleFiles,
    /// One call site's special-call facts.
    SpecialCall(FileId, TextSize),
    /// Every special-call effect of one file.
    SpecialCallFile(FileId),
    /// The special-call effects of one file that narrow one local declaration,
    /// read out of its [`FactKey::SpecialCallFile`].
    SpecialCallForDecl(FileId, LuaDeclId),
    /// The special-call effects of one file that narrow one non-local variable
    /// reference: their positions and targets, read out of its
    /// [`FactKey::SpecialCallFile`].
    SpecialCallFor(FileId, Box<crate::VarRefId>),
    /// What the callee of one call resolves to.
    CallTarget(InFiled<TextRange>),
    /// The declared signature of one call when it carries `@[call_arg]`
    /// metadata, read out of its [`FactKey::CallTarget`].
    CallTargetRole(InFiled<TextRange>),
    /// A file's flow tree and casts.
    FlowTree(FileId),
    /// One dynamic field (`None`: the owner's named fields as a whole).
    DynamicField(Box<(DynamicFieldOwner, Option<FactName>)>),
    /// An owner's wildcard (dynamic-key) definition sites.
    DynamicFieldWildcards(Box<DynamicFieldOwner>),
    /// An owner's members written through a finite set of names.
    DynamicFieldFinite(Box<DynamicFieldOwner>),
    /// The types that hold a direct dynamic field, by name.
    DynamicFieldName(FactName),
    /// An unattributed dynamic field, by name.
    UnattributedField(FactName),
    /// One operand owner's operator table.
    OperatorOwner(Box<LuaOperatorOwner>),
    /// A file's operators.
    OperatorFile(FileId),
    /// The operators one derivation installed.
    OperatorContrib(CompactDerivationId),
    /// One setmetatable binding site.
    Metatable(InFiled<TextRange>),
    /// A file's setmetatable factory bindings.
    MetatableFactory(FileId),
    /// Name-keyed gmod metadata (vgui panels, derma skins, net/system names).
    GmodMeta(FactName),
    /// A file's gmod class call metadata.
    GmodClassFile(FileId),
    /// A file's `vgui.Register` and `derma.DefineControl` calls, read out of
    /// its [`FactKey::GmodClassFile`].
    GmodVguiRegistrations(FileId),
    /// The set of files that have vgui parent calls.
    VguiParentCallFiles,
    /// The names of every registered vgui panel.
    VguiPanelNames,
    /// What one file's own vgui parent calls resolve to.
    VguiRelations(FileId),
    /// The methods that parent what they are passed, and to what.
    VguiForwardingParents,
    /// What the calls of one file to those methods resolve to.
    VguiForwarding(FileId),
    /// A vgui panel's parent chain.
    VguiChain(LuaTypeDeclId),
    /// A file's gmod realm, hook, system and scoped-class metadata.
    GmodInferFile(FileId),
    /// Stable semantic class-load plan keyed by target, assembled from
    /// source-owned load-site publications. This aggregate is not a primary
    /// or positional fact and has no single owning file.
    GmodLoaderClassPlan(FileId),
    /// A loaded file's own scoped slot and getter types. GmodPre is its
    /// only writer; ordinary expression and declaration owners are separate.
    GmodLoaderBindings(FileId),
    /// A file's realm as the workspace load graph decided it.
    GmodRealm(FileId),
    /// The realm and state mask at one offset of a file, read out of its
    /// [`FactKey::GmodRealm`].
    GmodRealmAt(FileId, TextSize),
    /// A signature as declared: its params with their docs and attributes,
    /// overloads, generic params and colon and vararg flags, and the local
    /// function declaration it is bound to.
    SignatureDecl(LuaSignatureId),
    /// Whether a call of a signature never returns.
    SignatureReturnsNever(LuaSignatureId),
    /// What a signature's declaration says short of naming a parameter (see
    /// [`crate::SignatureTraits`]). A write of the signature that leaves them
    /// as they are is not a write of this.
    SignatureTraits(LuaSignatureId),
    /// How far each call decides what a signature takes and returns (see
    /// [`crate::PerCallTraits`]), written as [`FactKey::SignatureTraits`] is.
    SignaturePerCall(LuaSignatureId),
    /// What calling a signature yields: all of it but its parameter list (see
    /// [`crate::CalledSignature`]). Read out of its [`FactKey::Signature`].
    SignatureCall(LuaSignatureId),
    /// The params of a signature whose type tells values apart (see
    /// [`crate::LuaSignatureIndex::typed_params`]). Read out of its
    /// [`FactKey::Signature`].
    SignatureTypedParams(LuaSignatureId),
    /// What a signature lets a condition that calls it prove by its return
    /// (see [`crate::LuaSignatureIndex::narrowing`]). Read out of its
    /// [`FactKey::Signature`].
    SignatureNarrowing(LuaSignatureId),
    /// Whether a call may pass a signature these arguments (see
    /// [`crate::LuaSignatureIndex::accepts`]). Read out of its
    /// [`FactKey::Signature`].
    SignatureAccepts(LuaSignatureId, PassedArgs),
    /// The `---@realm` annotation covering one offset of a file, read out of
    /// its [`FactKey::GmodInferFile`].
    GmodMemberRealmAt(FileId, TextSize),
    /// A file's own realm evidence (its realm branches and `---@realm`
    /// annotation), read out of its [`FactKey::GmodInferFile`].
    GmodRealmInputs(FileId),
    /// A file's `hook.Run` / `hook.Call` emit sites, read out of its
    /// [`FactKey::GmodInferFile`].
    GmodHookEmits(FileId),
    /// The `hook.Add` callback sites registered under one hook name, across files.
    GmodHookAdds(FactName),
    /// The gmod realm and hook aggregates across files.
    GmodInferScan,
    /// The gmod system registrations of one kind under one name, across files.
    GmodSystem(crate::db_index::GmodSystemRegistrationKind, FactName),
    /// A file's load edges, roots and execution environment.
    GmodLoadFile(FileId),
    /// A file's own contribution to the load graph: its execution-environment
    /// flow and dynamic loaders.
    LoadScan(FileId),
    /// Which files have a load scan.
    LoadScanFiles,
    /// A file's network flows, assembled from its calls' [`FactKey::NetFlows`].
    NetworkFile(FileId),
    /// Network flows by message name (whole-map).
    NetworkScan,
    /// The network flows sent under one message name.
    NetSends(FactName),
    /// The network flows received under one message name.
    NetReceives(FactName),
    /// The receive flows that consume the call at this read site.
    NetReadSite(InFiled<TextRange>),
    /// Whether a client-reaching transaction in some file has an unknown
    /// message name.
    NetDynamicClientSend,
    /// [`FactKey::NetDynamicClientSend`] of one file.
    NetDynamicClientSendIn(FileId),
    /// Whether a wire format's canonical reader returns a primitive.
    NetPrimitiveRead(FactName),
    /// Whether a member name belongs to an annotated net operation.
    NetOperationName(FactName),
    /// Whether flows elsewhere materialize the net send defined at a site,
    /// which then stands for them.
    NetDefinitionUses(InFiled<TextRange>),
    /// The workspace net-helper registry.
    HelperRegistry,
    /// One entry of the workspace call roles and net-helper registry.
    CallRole(Box<CallRoleKey>),
    /// The global paths one file's syntax names.
    RoleMentions(FileId),
    /// One file's gmod helper scan: its call roles and net-helper definitions.
    HelperScan(FileId),
    /// The set of files that have a gmod helper scan.
    HelperScanFiles,
    /// Whether a name names a function that can produce a net operation.
    NetHelperName(FactName),
    /// The names the net operations are declared under.
    NetOperationNames,
    /// The net facts of the calls directly in one function body, by the body's
    /// block, or in none, by [`crate::db_index::TOP_LEVEL_BODY`]: each call's
    /// role, the function body it expands into, and whether it can expand into
    /// a helper.
    NetCall(InFiled<TextRange>),
    /// One function body's net summary, by the body's block.
    NetHelper(InFiled<TextRange>),
    /// The net flows a file's calls start, receive or materialize.
    NetFlows(FileId),
    /// A file's function-body summaries, from its syntax and local references.
    FunctionSummaries(FileId),
    /// One signature's projected installer-write summary, read out of its
    /// file's [`FactKey::FunctionSummaries`].
    InstallerSummary(LuaSignatureId),
    /// A property (docs, attributes, visibility) of a type declaration.
    PropertyTypeDecl(LuaTypeDeclId),
    /// A property (docs, attributes, visibility) of a member.
    PropertyMember(CompactMemberId),
    /// A property (docs, attributes, visibility) of a declaration.
    PropertyDecl(LuaDeclId),
    /// Whether a use of a declaration can be reported, read out of its
    /// [`FactKey::PropertyDecl`].
    PropertyDeclMarks(LuaDeclId),
    /// A property (docs, attributes, visibility) of a signature.
    PropertySignature(LuaSignatureId),
    /// The attributes on a signature, read out of its
    /// [`FactKey::PropertySignature`].
    PropertySignatureAttributes(LuaSignatureId),
    /// A declaration's inferred string default.
    DeclDefault(LuaDeclId),
    /// Global declarations of one name.
    Global(FactName),
    /// Every global declaration (whole-map enumeration).
    GlobalScan,
    /// A file's reference index.
    References(FileId),
    /// Where one local declaration is read and written, read out of its
    /// file's [`FactKey::References`].
    DeclReferences(LuaDeclId),
    /// Name-keyed references across files.
    ReferencesByName(FactName),
    IndexReferenceFiles(FactName),
    /// Which names every file's named functions refer to.
    NamedCallers,
    /// The member-key references derivations resolved in one file.
    DerivedReferences(FileId),
    /// Numeric-range populations of one global table.
    NumericPopulation(FactName),
    /// Accessor-function annotations of one function name.
    AccessorFunc(FactName),
    /// A file's accessor-function calls.
    AccessorCalls(FileId),
    /// A file's dependency edges and the sites that name it.
    Dependency(FileId),
    /// The load-call dependency sites derivations found in a file.
    LoadSites(FileId),
    /// A file's diagnostic-control annotations.
    DiagnosticFile(FileId),
    /// A file's text and syntax tree.
    FileText(FileId),
    /// A file's path and its place in the file order.
    FilePath(FileId),
    /// Which file is at a path: the one there whose text readers see.
    PathFile(std::sync::Arc<std::path::PathBuf>),
    /// One statement of a file, by its range: its kind and text, and the kind
    /// and range of every node between it and the top-level block.
    Syntax(InFiled<TextRange>),
    /// The innermost function statement or closure of a file around a
    /// position, by its range.
    FunctionScope(InFiled<TextSize>),
    /// The set of files in the workspace.
    FileSet,
    /// Whether a stage rule holds at the stage the engine run is in.
    StageRule(StageRule),
    /// Whether a method's receiver is authoritative, as its body infers it.
    ReceiverAuthority(LuaSignatureId),
    /// What a function passes to each callback parameter it calls.
    CallbackParams(LuaSignatureId),
    OrdinaryParam(LuaSignatureId, u32),
    CallbackParam(LuaSignatureId, u32),
    RegistryPayload(LuaSignatureId, u32),
}

const _: () = assert!(std::mem::size_of::<FactKey>() == 16);
const _: () = assert!(std::mem::size_of::<Option<FactKey>>() == 16);
const _: () = assert!(std::mem::size_of::<HashedKey>() == 24);

impl FactKey {
    #[inline]
    pub fn type_cache(owner: &LuaTypeOwner) -> Self {
        match owner {
            LuaTypeOwner::Decl(id) => Self::TypeCacheDecl(*id),
            LuaTypeOwner::Member(id) => Self::TypeCacheMember(CompactMemberId::from_id(*id)),
            LuaTypeOwner::SyntaxId(id) => {
                Self::TypeCacheSyntax(CompactSyntaxId::from_in_filed(id.clone()))
            }
        }
    }

    #[inline]
    pub fn as_type_owner(&self) -> Option<LuaTypeOwner> {
        match self {
            Self::TypeCacheDecl(id) => Some(LuaTypeOwner::Decl(*id)),
            Self::TypeCacheMember(id) => Some(LuaTypeOwner::Member(id.to_id())),
            Self::TypeCacheSyntax(id) => Some(LuaTypeOwner::SyntaxId(id.to_in_filed())),
            _ => None,
        }
    }

    /// The type a local fallback published for `owner`.
    pub fn type_fallback(owner: &LuaTypeOwner) -> Self {
        match owner {
            LuaTypeOwner::Decl(id) => Self::TypeFallbackDecl(*id),
            LuaTypeOwner::Member(id) => Self::TypeFallbackMember(CompactMemberId::from_id(*id)),
            LuaTypeOwner::SyntaxId(id) => {
                Self::TypeFallbackSyntax(CompactSyntaxId::from_in_filed(id.clone()))
            }
        }
    }

    /// The owner a [`Self::type_fallback`] key names.
    pub fn as_fallback_owner(&self) -> Option<LuaTypeOwner> {
        match self {
            Self::TypeFallbackDecl(id) => Some(LuaTypeOwner::Decl(*id)),
            Self::TypeFallbackMember(id) => Some(LuaTypeOwner::Member(id.to_id())),
            Self::TypeFallbackSyntax(id) => Some(LuaTypeOwner::SyntaxId(id.to_in_filed())),
            _ => None,
        }
    }

    #[inline]
    pub fn matches_type_owner(&self, owner: &LuaTypeOwner) -> bool {
        self.as_type_owner().as_ref() == Some(owner)
    }

    #[inline]
    pub fn definition_fact(definition: LuaDefinitionId) -> Self {
        Self::DefinitionFact(Box::new(definition))
    }

    #[inline]
    pub fn type_contrib(id: DerivationId) -> Self {
        Self::TypeContrib(CompactDerivationId::from_id(id))
    }

    #[inline]
    pub fn path_class_contrib(id: DerivationId) -> Self {
        Self::PathClassContrib(CompactDerivationId::from_id(id))
    }

    #[inline]
    pub fn decl_contrib(id: DerivationId) -> Self {
        Self::DeclContrib(CompactDerivationId::from_id(id))
    }

    #[inline]
    pub fn reference_contrib(id: DerivationId) -> Self {
        Self::ReferenceContrib(CompactDerivationId::from_id(id))
    }

    #[inline]
    pub fn operator_contrib(id: DerivationId) -> Self {
        Self::OperatorContrib(CompactDerivationId::from_id(id))
    }

    #[inline]
    pub fn member(id: LuaMemberId) -> Self {
        Self::Member(CompactMemberId::from_id(id))
    }

    #[inline]
    pub fn member_object(id: LuaMemberId) -> Self {
        Self::MemberObject(CompactMemberId::from_id(id))
    }

    #[inline]
    pub fn member_home(id: LuaMemberId) -> Self {
        Self::MemberHome(CompactMemberId::from_id(id))
    }

    #[inline]
    pub fn member_transfer(id: LuaMemberId) -> Self {
        Self::MemberTransfer(CompactMemberId::from_id(id))
    }

    #[inline]
    pub fn member_marks(id: LuaMemberId) -> Self {
        Self::MemberMarks(CompactMemberId::from_id(id))
    }

    #[inline]
    pub fn member_collection(id: LuaMemberId) -> Self {
        Self::MemberCollection(CompactMemberId::from_id(id))
    }

    #[inline]
    pub fn member_owner_map(owner: LuaMemberOwner) -> Self {
        Self::MemberOwnerMap(Box::new(owner))
    }

    #[inline]
    pub fn member_owner_history(owner: LuaMemberOwner) -> Self {
        Self::MemberOwnerHistory(Box::new(owner))
    }

    #[inline]
    pub fn member_owner_expr_keys(owner: LuaMemberOwner) -> Self {
        Self::MemberOwnerExprKeys(Box::new(owner))
    }

    #[inline]
    pub fn member_owner_fields(owner: LuaMemberOwner) -> Self {
        Self::MemberOwnerFields(Box::new(owner))
    }

    #[inline]
    pub fn member_owner_presence(owner: LuaMemberOwner) -> Self {
        Self::MemberOwnerPresence(Box::new(owner))
    }

    #[inline]
    pub fn contrib(signature_id: LuaSignatureId, param_idx: usize) -> Self {
        Self::Contrib(
            signature_id,
            u32::try_from(param_idx).expect("param index fits in u32"),
        )
    }

    #[inline]
    pub fn special_call_for(file_id: FileId, var_ref_id: crate::VarRefId) -> Self {
        match var_ref_id {
            crate::VarRefId::VarRef(decl_id) => Self::SpecialCallForDecl(file_id, decl_id),
            other => Self::SpecialCallFor(file_id, Box::new(other)),
        }
    }

    #[inline]
    pub fn property(owner: LuaSemanticDeclId) -> Self {
        match owner {
            LuaSemanticDeclId::TypeDecl(id) => Self::PropertyTypeDecl(id),
            LuaSemanticDeclId::Member(id) => Self::PropertyMember(CompactMemberId::from_id(id)),
            LuaSemanticDeclId::LuaDecl(id) => Self::PropertyDecl(id),
            LuaSemanticDeclId::Signature(id) => Self::PropertySignature(id),
        }
    }

    #[inline]
    pub fn as_property_owner(&self) -> Option<LuaSemanticDeclId> {
        match self {
            Self::PropertyTypeDecl(id) => Some(LuaSemanticDeclId::TypeDecl(id.clone())),
            Self::PropertyMember(id) => Some(LuaSemanticDeclId::Member(id.to_id())),
            Self::PropertyDecl(id) => Some(LuaSemanticDeclId::LuaDecl(*id)),
            Self::PropertySignature(id) => Some(LuaSemanticDeclId::Signature(*id)),
            _ => None,
        }
    }

    #[inline]
    pub fn member_slot(owner: LuaMemberOwner, key: LuaMemberKey) -> Self {
        Self::MemberSlot(Box::new((owner, key)))
    }

    #[inline]
    pub fn member_slot_history(owner: LuaMemberOwner, key: LuaMemberKey) -> Self {
        Self::MemberSlotHistory(Box::new((owner, key)))
    }

    #[inline]
    pub fn member_key(key: LuaMemberKey) -> Self {
        Self::MemberKey(Box::new(key))
    }

    #[inline]
    pub fn dynamic_field(owner: DynamicFieldOwner, name: Option<FactName>) -> Self {
        Self::DynamicField(Box::new((owner, name)))
    }

    #[inline]
    pub fn installed_field(owner: DynamicFieldOwner, name: FactName) -> Self {
        Self::InstalledField(Box::new((owner, name)))
    }

    #[inline]
    pub fn dynamic_field_wildcards(owner: DynamicFieldOwner) -> Self {
        Self::DynamicFieldWildcards(Box::new(owner))
    }

    #[inline]
    pub fn dynamic_field_finite(owner: DynamicFieldOwner) -> Self {
        Self::DynamicFieldFinite(Box::new(owner))
    }

    #[inline]
    pub fn operator_owner(owner: LuaOperatorOwner) -> Self {
        Self::OperatorOwner(Box::new(owner))
    }

    #[inline]
    pub fn call_role(key: CallRoleKey) -> Self {
        Self::CallRole(Box::new(key))
    }

    #[inline]
    pub fn path_file(path: std::path::PathBuf) -> Self {
        Self::PathFile(std::sync::Arc::new(path))
    }
}

/// A fact key with its hash taken once, so the sets and maps that record,
/// fingerprint and index it do not hash the key again.
#[derive(Debug, Clone)]
pub struct HashedKey {
    hash: u64,
    key: FactKey,
}

impl HashedKey {
    pub fn new(key: FactKey) -> Self {
        Self {
            hash: Self::hash_fact(&key),
            key,
        }
    }

    fn hash_fact(key: &FactKey) -> u64 {
        use std::hash::BuildHasher;
        rustc_hash::FxBuildHasher.hash_one(key)
    }

    pub fn key(&self) -> &FactKey {
        &self.key
    }

    pub(crate) fn into_key(self) -> FactKey {
        self.key
    }

    pub(crate) fn hash(&self) -> u64 {
        self.hash
    }
}

/// Sorts `keys` by their stored hashes on worker threads and drops repeats.
pub(crate) fn dedup_keys(keys: &mut Vec<HashedKey>) {
    use rayon::prelude::*;
    keys.par_sort_unstable_by_key(|key| key.hash);
    keys.dedup();
}

impl PartialEq for HashedKey {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.key == other.key
    }
}

impl Eq for HashedKey {}

impl std::hash::Hash for HashedKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

impl std::ops::Deref for HashedKey {
    type Target = FactKey;

    fn deref(&self) -> &FactKey {
        &self.key
    }
}

/// Hash of a fact's value, [`ABSENT`] when the key holds nothing.
pub type Fingerprint = u64;
pub const ABSENT: Fingerprint = 0;

/// What a read is recorded as having seen when the value it saw is not
/// known: no value fingerprints to it, so the read never holds.
pub const UNSEEN: Fingerprint = Fingerprint::MAX;

/// What a read that saw a value fingerprinting to `held` is told to have seen,
/// if `edits` of those a re-analysis took in came before it. A fingerprint
/// alone does not tell a value naming a position before an edit from one that
/// names what the edit put there.
pub fn seen_after(edits: u32, held: Fingerprint) -> Fingerprint {
    if edits == 0 || held == ABSENT || held == UNSEEN {
        return held;
    }
    fingerprint_of(&(held, edits))
}

/// The fingerprint of a present value; never [`ABSENT`]. Fx hashes are
/// nearly linear in their input words, so the hash is mixed before use: a
/// wrapping sum of fingerprints would otherwise take equal steps for unequal
/// changes, such as two members moving between the same two keys.
pub fn fingerprint_of<T: std::hash::Hash + ?Sized>(value: &T) -> Fingerprint {
    use std::hash::Hasher;
    let mut hasher = rustc_hash::FxHasher::default();
    positions::hash_value(value, &mut hasher);
    mix(hasher.finish()).max(1)
}

pub fn fingerprint_iter<I>(iter: I) -> Fingerprint
where
    I: IntoIterator,
    I::Item: std::hash::Hash,
{
    let mut hasher = FingerprintHasher::default();
    hasher.write_iter(iter);
    hasher.finish()
}

#[derive(Default)]
pub struct FingerprintHasher {
    hasher: rustc_hash::FxHasher,
}

impl FingerprintHasher {
    pub fn write_iter<I>(&mut self, iter: I) -> usize
    where
        I: IntoIterator,
        I::Item: std::hash::Hash,
    {
        let mut len = 0usize;
        for item in iter {
            positions::hash_value(&item, &mut self.hasher);
            len += 1;
        }
        positions::hash_value(&len, &mut self.hasher);
        len
    }

    #[inline]
    pub fn finish(self) -> Fingerprint {
        use std::hash::Hasher;
        mix(self.hasher.finish()).max(1)
    }
}

/// MurmurHash3's 64-bit finalizer: a bijection in which every input bit
/// flips each output bit with probability about one half.
fn mix(mut hash: u64) -> u64 {
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    hash ^ (hash >> 33)
}

/// An order-independent fingerprint of a set, kept up to date as members
/// come and go so reading it costs nothing however large the set grows.
#[derive(Debug, Clone, Copy, Default)]
pub struct SetFingerprint(Fingerprint);

/// Tasks fold members in and out apart, so their changes add up.
impl crate::db_index::cow_shards::TaskFork for SetFingerprint {
    fn task_fork(&self) -> Self {
        *self
    }

    fn wrote(&self, frozen: &Self) -> bool {
        self.0 != frozen.0
    }

    fn install_task(&mut self, frozen: &Self, fork: Self) -> bool {
        self.0 = self.0.wrapping_add(fork.0.wrapping_sub(frozen.0));
        false
    }
}

impl SetFingerprint {
    pub fn insert<T: std::hash::Hash + ?Sized>(&mut self, member: &T) {
        self.0 = self.0.wrapping_add(fingerprint_of(member));
    }

    pub fn remove<T: std::hash::Hash + ?Sized>(&mut self, member: &T) {
        self.0 = self.0.wrapping_sub(fingerprint_of(member));
    }

    pub fn get(&self) -> Fingerprint {
        self.0
    }
}

/// The fingerprint of an optional value.
pub fn fingerprint_opt<T: std::hash::Hash>(value: Option<&T>) -> Fingerprint {
    value.map_or(ABSENT, fingerprint_of)
}

impl FactKey {
    /// Whether the key is the output of a query derivation
    /// ([`DerivationKind::is_query`]).
    pub fn is_query_output(&self) -> bool {
        matches!(
            self,
            Self::ReceiverAuthority(_) | Self::CallbackParams(_) | Self::VguiForwarding(_)
        )
    }

    /// Whether the key holds the type a local fallback published for `owner`.
    #[inline]
    pub fn matches_fallback_owner(&self, owner: &LuaTypeOwner) -> bool {
        self.as_fallback_owner().as_ref() == Some(owner)
    }

    /// Whether the key holds one value that writes overwrite, as opposed to a
    /// view other keys determine (a member slot is the members filed under
    /// it; a scan is every entry) or a set that writers add to independently
    /// (see [`Self::is_additive`]). Before a derivation re-runs its exclusive
    /// keys are reset to the source layer, and every derivation that also
    /// wrote one of them re-runs with it.
    pub fn is_primary(&self) -> bool {
        use FactKey as K;
        matches!(
            self,
            K::TypeCacheDecl(_)
                | K::TypeCacheMember(_)
                | K::TypeCacheSyntax(_)
                | K::TypeFallbackDecl(_)
                | K::TypeFallbackMember(_)
                | K::TypeFallbackSyntax(_)
                | K::DefinitionFact(_)
                | K::DeclClaim(_)
                | K::MemberCollection(_)
                | K::Decl(_)
                | K::Member(_)
                | K::MemberTransfer(_)
                | K::Signature(_)
                | K::ValidGuard(_)
                | K::InferredGuard(_)
                | K::Module(_)
                | K::SpecialCall(..)
                | K::CallTarget(_)
                | K::FlowTree(_)
                | K::Metatable(_)
                | K::VguiChain(_)
                | K::VguiRelations(_)
                | K::VguiForwardingParents
                | K::GmodInferFile(_)
                | K::GmodRealm(_)
                | K::GmodLoadFile(_)
                | K::LoadScan(_)
                | K::NetCall(_)
                | K::NetHelper(_)
                | K::NetFlows(_)
                | K::HelperRegistry
                | K::CallRole(_)
                | K::HelperScan(_)
                | K::RoleMentions(_)
                | K::DeclDefault(_)
                | K::AccessorCalls(_)
                | K::LoadSites(_)
                | K::ValidGuardFile(_)
                | K::MetatableFactory(_)
                | K::DiagnosticFile(_)
                | K::TypeFile(_)
                | K::TypeContrib(_)
                | K::PathClassContrib(_)
                | K::DeclContrib(_)
                | K::ReferenceContrib(_)
                | K::OperatorContrib(_)
                | K::DynamicFieldSite(_)
                | K::InstalledSite(_)
                | K::GmodClassFile(_)
                | K::CallSiteParam(_)
                | K::CallSiteCallbacks(_)
        )
    }

    /// Whether a read of the key by one of the owning file's own derivations
    /// needs no record: only that file's source layer writes it, and a change
    /// replaces all of them. [`FactKey::FunctionSummaries`] is recorded all the
    /// same: whether a derivation that an edit rebuilds would read what it read
    /// is told from its record.
    pub fn is_file_source(&self) -> bool {
        use FactKey as K;
        matches!(
            self,
            K::DeclTree(_)
                | K::References(_)
                | K::FlowTree(_)
                | K::TypeFile(_)
                | K::ModuleMeta(_)
                | K::DiagnosticFile(_)
        )
    }

    /// Whether the edit remap (`remap_into_file`) rewrites the positions of an
    /// edited file that this key's value names. A decl claim, module metadata,
    /// module names, an owner's presence and a member-key entry name no
    /// position outside the writer's own file, so they never name an edited
    /// file's position for a writer that did not run. A writer's share of an
    /// edited file's member fingerprint is an owner there, which the member
    /// remap re-homes. A file's realm names only its own branch ranges, and a
    /// load fact only the ranges of its incoming edges, which the gmod remaps
    /// move.
    pub fn follows_edits(&self) -> bool {
        use FactKey as K;
        matches!(
            self,
            K::DeclClaim(_)
                | K::MemberCollection(_)
                | K::MemberFile(_)
                | K::MemberOwnerPresence(_)
                | K::MemberKey(_)
                | K::Module(_)
                | K::ModuleMeta(_)
                | K::ModuleName(_)
                | K::ModulePath(_)
                | K::DynamicFieldSite(_)
                | K::InstalledSite(_)
                | K::InstallerSummary(_)
                | K::TypeCacheDecl(_)
                | K::TypeCacheMember(_)
                | K::TypeCacheSyntax(_)
                | K::TypeFallbackDecl(_)
                | K::TypeFallbackMember(_)
                | K::TypeFallbackSyntax(_)
                | K::InferenceEvents(_)
                | K::DefinitionFact(_)
                | K::Signature(_)
                | K::SignatureDecl(_)
                | K::SignatureReturnsNever(_)
                | K::SignatureTraits(_)
                | K::SignaturePerCall(_)
                | K::SignatureCall(_)
                | K::SignatureTypedParams(_)
                | K::SignatureNarrowing(_)
                | K::SignatureAccepts(..)
                | K::DynamicField(..)
                | K::DynamicFieldWildcards(_)
                | K::DynamicFieldFinite(_)
                | K::InstalledField(..)
                | K::Metatable(_)
                | K::MetatableFactory(_)
                | K::SpecialCall(..)
                | K::Member(_)
                | K::MemberObject(_)
                | K::MemberHome(_)
                | K::MemberTransfer(_)
                | K::MemberMarks(_)
                | K::MemberSlot(..)
                | K::MemberSlotHistory(..)
                | K::MemberOwnerMap(_)
                | K::MemberOwnerHistory(_)
                | K::MemberOwnerExprKeys(_)
                | K::MemberOwnerFields(_)
                | K::Contrib(..)
                | K::OrdinaryParam(..)
                | K::CallbackParam(..)
                | K::RegistryPayload(..)
                | K::CallSiteFile(_)
                | K::CallSiteParam(_)
                | K::CallSiteCallbacks(_)
                | K::NetCall(_)
                | K::NetHelper(_)
                | K::NetFlows(_)
                | K::NetworkFile(_)
                | K::NetworkScan
                | K::NetSends(_)
                | K::NetReceives(_)
                | K::NetReadSite(_)
                | K::NetDynamicClientSend
                | K::NetDynamicClientSendIn(_)
                | K::NetPrimitiveRead(_)
                | K::NetOperationName(_)
                | K::NetDefinitionUses(_)
                | K::GmodRealm(_)
                | K::GmodLoadFile(_)
                | K::CallTarget(_)
                | K::CallTargetRole(_)
                | K::ReceiverAuthority(_)
                | K::CallbackParams(_)
        )
    }

    /// For a key that folds every writer's share, the key holding `writer`'s
    /// own share, which it writes alongside: the locations and super edges a
    /// derivation added to a type declaration (it only ever declares classes,
    /// so they are all it adds), and a file's entries in the gmod scan and its
    /// system registrations.
    pub fn writer_share(&self, writer: DerivationId) -> Option<FactKey> {
        use FactKey as K;
        match self {
            K::TypeDecl(_) | K::TypeDeclNonAuto(_) | K::TypeDeclLocations(_) | K::TypeSupers(_) => {
                Some(K::type_contrib(writer))
            }
            K::GmodInferScan | K::GmodSystem(..) | K::GmodHookAdds(_) => {
                Some(K::GmodInferFile(writer.file_id))
            }
            _ => None,
        }
    }

    /// Whether removing the owning file keeps what other files' derivations
    /// stored under the key: the member, dynamic-field and call-site indexes
    /// file each contribution under its contributing file, and the edit remap
    /// re-homes an owner or signature that moved, or reports its contributors
    /// when it is gone. A file's member fingerprint keeps the share of each
    /// owner another file's members still hold. The call-role fold keeps its
    /// entries until it runs again, which the re-indexed file's helper scan
    /// decides, and the load fold its realm and load facts, which the file's
    /// realm inputs and load scan decide.
    pub fn keeps_foreign_contributions(&self) -> bool {
        use FactKey as K;
        matches!(
            self,
            K::MemberSlot(..)
                | K::MemberSlotHistory(..)
                | K::MemberFile(_)
                | K::MemberOwnerMap(_)
                | K::MemberOwnerHistory(_)
                | K::MemberOwnerExprKeys(_)
                | K::MemberOwnerFields(_)
                | K::MemberOwnerPresence(_)
                | K::DynamicField(..)
                | K::DynamicFieldWildcards(_)
                | K::DynamicFieldFinite(_)
                | K::InstalledField(..)
                | K::Contrib(..)
                | K::OrdinaryParam(..)
                | K::CallbackParam(..)
                | K::RegistryPayload(..)
                | K::CallRole(_)
                | K::GmodRealm(_)
                | K::GmodLoadFile(_)
        )
    }

    /// Whether the key is a stage rule: only a stage barrier moves it, and the
    /// barrier queues the rule's readers itself.
    pub fn is_stage_rule(&self) -> bool {
        matches!(self, FactKey::StageRule(_))
    }

    /// The file whose positions the key names, which an edit of that file
    /// renames: the owning file, or the file of a positional property owner or
    /// of the derivation a contribution is filed under.
    pub fn positional_file(&self) -> Option<FileId> {
        match self {
            FactKey::PropertyMember(id) => Some(id.file_id()),
            FactKey::PropertyDecl(id) | FactKey::PropertyDeclMarks(id) => Some(id.file_id),
            FactKey::PropertySignature(id) | FactKey::PropertySignatureAttributes(id) => {
                Some(id.get_file_id())
            }
            FactKey::PropertyTypeDecl(_) => None,
            FactKey::NetDefinitionUses(site) | FactKey::NetReadSite(site) => Some(site.file_id),
            FactKey::TypeContrib(id)
            | FactKey::PathClassContrib(id)
            | FactKey::DeclContrib(id)
            | FactKey::ReferenceContrib(id)
            | FactKey::OperatorContrib(id) => {
                Some(id.to_id().file_id).filter(|file_id| *file_id != FileId::VIRTUAL)
            }
            _ => self.owning_file(),
        }
    }

    /// The type of the expression key a member slot or member-key entry is
    /// filed under, which can name other files' table literals.
    pub fn expr_key_type(&self) -> Option<&crate::LuaType> {
        match self {
            FactKey::MemberSlot(boxed) | FactKey::MemberSlotHistory(boxed) => match &boxed.1 {
                LuaMemberKey::ExprType(typ) => Some(typ),
                _ => None,
            },
            FactKey::MemberKey(boxed) => match boxed.as_ref() {
                LuaMemberKey::ExprType(typ) => Some(typ),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether keys are read out of this one ([`Self::base`]).
    pub fn is_base(&self) -> bool {
        matches!(
            self,
            FactKey::GmodRealm(_)
                | FactKey::GmodInferFile(_)
                | FactKey::DeclTree(_)
                | FactKey::Member(_)
                | FactKey::Signature(_)
                | FactKey::ReferencesByName(_)
                | FactKey::References(_)
                | FactKey::SpecialCallFile(_)
                | FactKey::CallTarget(_)
                | FactKey::GmodClassFile(_)
                | FactKey::TypeDeclLocations(_)
                | FactKey::TypeSupers(_)
                | FactKey::FunctionSummaries(_)
                | FactKey::PropertyDecl(_)
                | FactKey::PropertySignature(_)
        )
    }

    /// Whether this key is read out of another key ([`Self::base`] returns `Some`).
    #[inline]
    pub fn has_base(&self) -> bool {
        matches!(
            self,
            FactKey::GmodRealmAt(_, _)
                | FactKey::GmodMemberRealmAt(_, _)
                | FactKey::GmodRealmInputs(_)
                | FactKey::GmodHookEmits(_)
                | FactKey::SignatureCall(_)
                | FactKey::SignatureTypedParams(_)
                | FactKey::SignatureNarrowing(_)
                | FactKey::SignatureAccepts(..)
                | FactKey::MemberObject(_)
                | FactKey::MemberMarks(_)
                | FactKey::IndexReferenceFiles(_)
                | FactKey::DeclReferences(_)
                | FactKey::PropertyDeclMarks(_)
                | FactKey::PropertySignatureAttributes(_)
                | FactKey::SpecialCallForDecl(_, _)
                | FactKey::SpecialCallFor(_, _)
                | FactKey::CallTargetRole(_)
                | FactKey::GmodVguiRegistrations(_)
                | FactKey::TypeDeclFiles(_)
                | FactKey::TypeSuperTypes(_)
                | FactKey::TypeSuperEdges(_)
                | FactKey::TypeSuperRealms(_, _)
                | FactKey::InstallerSummary(_)
        )
    }

    /// The key this one is read out of: writing the base moves every key read
    /// out of it, so each reader re-checks its own part and re-runs only when
    /// that part changed.
    pub fn base(&self) -> Option<FactKey> {
        match self {
            FactKey::GmodRealmAt(file_id, _) => Some(FactKey::GmodRealm(*file_id)),
            FactKey::GmodMemberRealmAt(file_id, _) => Some(FactKey::DeclTree(*file_id)),
            FactKey::GmodRealmInputs(file_id) | FactKey::GmodHookEmits(file_id) => {
                Some(FactKey::GmodInferFile(*file_id))
            }
            FactKey::SignatureCall(signature_id)
            | FactKey::SignatureTypedParams(signature_id)
            | FactKey::SignatureNarrowing(signature_id)
            | FactKey::SignatureAccepts(signature_id, _) => Some(FactKey::Signature(*signature_id)),
            FactKey::MemberObject(member_id) | FactKey::MemberMarks(member_id) => {
                Some(FactKey::Member(*member_id))
            }
            FactKey::PropertyDeclMarks(decl_id) => Some(FactKey::PropertyDecl(*decl_id)),
            FactKey::PropertySignatureAttributes(signature_id) => {
                Some(FactKey::PropertySignature(*signature_id))
            }
            FactKey::IndexReferenceFiles(name) => Some(FactKey::ReferencesByName(name.clone())),
            FactKey::DeclReferences(decl_id) => Some(FactKey::References(decl_id.file_id)),
            FactKey::SpecialCallForDecl(file_id, _) | FactKey::SpecialCallFor(file_id, _) => {
                Some(FactKey::SpecialCallFile(*file_id))
            }
            FactKey::CallTargetRole(site) => Some(FactKey::CallTarget(site.clone())),
            FactKey::GmodVguiRegistrations(file_id) => Some(FactKey::GmodClassFile(*file_id)),
            FactKey::TypeDeclFiles(decl_id) => Some(FactKey::TypeDeclLocations(decl_id.clone())),
            FactKey::TypeSuperTypes(decl_id) | FactKey::TypeSuperEdges(decl_id) => {
                Some(FactKey::TypeSupers(decl_id.clone()))
            }
            FactKey::TypeSuperRealms(_, file_id) => Some(FactKey::GmodRealm(*file_id)),
            FactKey::InstallerSummary(signature_id) => {
                Some(FactKey::FunctionSummaries(signature_id.get_file_id()))
            }
            _ => None,
        }
    }

    /// One key for every key whose values can move together: a key, those read
    /// out of it ([`Self::base`]), and the parts its value is made of.
    pub(crate) fn moves_with(&self) -> FactKey {
        match self.base().unwrap_or_else(|| self.clone()) {
            FactKey::MemberHome(member_id) => FactKey::Member(member_id),
            FactKey::GmodRealm(file_id) => FactKey::GmodInferFile(file_id),
            key => key,
        }
    }

    /// The file whose slot the key names, or `None` for a workspace-wide key.
    /// Removing that file's facts removes whatever any derivation stored under
    /// the key.
    pub fn owning_file(&self) -> Option<FileId> {
        use FactKey as K;
        match self {
            K::TypeCacheDecl(id) | K::TypeFallbackDecl(id) => Some(id.file_id),
            K::TypeCacheMember(id) | K::TypeFallbackMember(id) => Some(id.file_id()),
            K::TypeCacheSyntax(id) | K::TypeFallbackSyntax(id) => Some(id.file_id()),
            K::DefinitionFact(id) => Some(id.file_id()),
            K::BoundDecls(_, file_id) => Some(*file_id),
            K::DeclClaim(decl_id) | K::Decl(decl_id) | K::DeclDefault(decl_id) => {
                Some(decl_id.file_id)
            }
            K::Member(member_id)
            | K::MemberCollection(member_id)
            | K::MemberObject(member_id)
            | K::MemberHome(member_id)
            | K::MemberTransfer(member_id)
            | K::MemberMarks(member_id) => Some(member_id.file_id()),
            K::NetCall(site) | K::NetHelper(site) => Some(site.file_id),
            K::NetFlows(file_id) => Some(*file_id),
            K::GmodRealmAt(file_id, _)
            | K::GmodMemberRealmAt(file_id, _)
            | K::GmodRealmInputs(file_id)
            | K::GmodHookEmits(file_id) => Some(*file_id),
            K::MemberSlot(boxed) | K::MemberSlotHistory(boxed) => match &boxed.0 {
                LuaMemberOwner::Element(site) => Some(site.file_id),
                _ => None,
            },
            K::MemberOwnerMap(owner)
            | K::MemberOwnerHistory(owner)
            | K::MemberOwnerExprKeys(owner)
            | K::MemberOwnerFields(owner)
            | K::MemberOwnerPresence(owner) => match owner.as_ref() {
                LuaMemberOwner::Element(site) => Some(site.file_id),
                _ => None,
            },
            K::DefinitionSite(site)
            | K::CallTarget(site)
            | K::CallTargetRole(site)
            | K::CallSiteParam(site)
            | K::Metatable(site)
            | K::TableClass(site)
            | K::DynamicFieldSite(site)
            | K::InstalledSite(site)
            | K::Syntax(site) => Some(site.file_id),
            K::Signature(signature_id)
            | K::SignatureDecl(signature_id)
            | K::SignatureReturnsNever(signature_id)
            | K::SignatureTraits(signature_id)
            | K::SignaturePerCall(signature_id)
            | K::SignatureCall(signature_id)
            | K::SignatureTypedParams(signature_id)
            | K::SignatureNarrowing(signature_id)
            | K::SignatureAccepts(signature_id, _)
            | K::ValidGuard(signature_id)
            | K::InferredGuard(signature_id)
            | K::Contrib(signature_id, _)
            | K::OrdinaryParam(signature_id, _)
            | K::CallbackParam(signature_id, _)
            | K::RegistryPayload(signature_id, _)
            | K::ReceiverAuthority(signature_id)
            | K::CallbackParams(signature_id)
            | K::InstallerSummary(signature_id) => Some(signature_id.get_file_id()),
            K::CallRole(boxed) => match boxed.as_ref() {
                CallRoleKey::Signature(signature_id) => Some(signature_id.get_file_id()),
                CallRoleKey::Path(_)
                | CallRoleKey::ClassLoader(_)
                | CallRoleKey::ReceiverMethod(_)
                | CallRoleKey::Global(_)
                | CallRoleKey::Method(_) => None,
            },
            K::SpecialCall(file_id, _)
            | K::SpecialCallFile(file_id)
            | K::SpecialCallForDecl(file_id, _)
            | K::SpecialCallFor(file_id, _)
            | K::ValidGuardFile(file_id)
            | K::TypeFile(file_id)
            | K::DeclTree(file_id)
            | K::MemberFile(file_id)
            | K::SignatureFile(file_id)
            | K::Module(file_id)
            | K::ModuleMeta(file_id)
            | K::FlowTree(file_id)
            | K::OperatorFile(file_id)
            | K::MetatableFactory(file_id)
            | K::GmodClassFile(file_id)
            | K::GmodVguiRegistrations(file_id)
            | K::VguiRelations(file_id)
            | K::VguiForwarding(file_id)
            | K::GmodInferFile(file_id)
            | K::GmodLoaderBindings(file_id)
            | K::GmodRealm(file_id)
            | K::GmodLoadFile(file_id)
            | K::LoadScan(file_id)
            | K::NetworkFile(file_id)
            | K::NetDynamicClientSendIn(file_id)
            | K::HelperScan(file_id)
            | K::RoleMentions(file_id)
            | K::FunctionSummaries(file_id)
            | K::References(file_id)
            | K::DeclReferences(LuaDeclId { file_id, .. })
            | K::FunctionScope(InFiled { file_id, .. })
            | K::AccessorCalls(file_id)
            | K::Dependency(file_id)
            | K::LoadSites(file_id)
            | K::DiagnosticFile(file_id)
            | K::CallSiteFile(file_id)
            | K::CallSiteCallbacks(file_id)
            | K::InferenceEvents(file_id)
            | K::CallTypes(file_id)
            | K::DerivedReferences(file_id)
            | K::FileText(file_id)
            | K::FilePath(file_id) => Some(*file_id),
            K::DynamicField(boxed) => match &boxed.0 {
                DynamicFieldOwner::Table(site) => Some(site.file_id),
                _ => None,
            },
            K::DynamicFieldWildcards(owner) | K::DynamicFieldFinite(owner) => {
                match owner.as_ref() {
                    DynamicFieldOwner::Table(site) => Some(site.file_id),
                    _ => None,
                }
            }
            K::InstalledField(boxed) => match &boxed.0 {
                DynamicFieldOwner::Table(site) => Some(site.file_id),
                _ => None,
            },
            K::OperatorOwner(owner) => match owner.as_ref() {
                LuaOperatorOwner::Table(site) => Some(site.file_id),
                _ => None,
            },
            K::TypeDecl(_)
            | K::TypeDeclNonAuto(_)
            | K::TypeDeclLocations(_)
            | K::TypeDeclFiles(_)
            | K::TypeSupers(_)
            | K::TypeSuperTypes(_)
            | K::TypeSuperEdges(_)
            | K::TypeSuperRealms(..)
            | K::TypeGenericParams(_)
            | K::SourceTypeDecl(_)
            | K::SubTypes(_)
            | K::HasSubTypes(_)
            | K::HasNominalSubtypeEvidence(_)
            | K::TypeDeclScan
            | K::MemberKey(_)
            | K::GlobalPath(_)
            | K::ReceiverOutParam(_)
            | K::ModuleName(_)
            | K::ModulePath(_)
            | K::ModuleNamespace(_)
            | K::ModuleFiles
            | K::DynamicFieldName(_)
            | K::UnattributedField(_)
            | K::GmodMeta(_)
            | K::VguiParentCallFiles
            | K::VguiPanelNames
            | K::VguiChain(_)
            | K::VguiForwardingParents
            | K::GmodInferScan
            | K::GmodSystem(..)
            | K::GmodHookAdds(_)
            | K::GmodLoaderClassPlan(_)
            | K::NetworkScan
            | K::NetSends(_)
            | K::NetReceives(_)
            | K::NetReadSite(_)
            | K::NetDynamicClientSend
            | K::NetPrimitiveRead(_)
            | K::NetOperationName(_)
            | K::NetDefinitionUses(_)
            | K::HelperRegistry
            | K::HelperScanFiles
            | K::LoadScanFiles
            | K::FileSet
            | K::PathFile(_)
            | K::StageRule(_)
            | K::ValidGuardFiles
            | K::ValidGuardName(_)
            | K::GlobalValidGuard(..)
            | K::GlobalValidGuardNull(..)
            | K::AssertingCalleeName(_)
            | K::NetHelperName(_)
            | K::NetOperationNames
            | K::PropertyTypeDecl(_)
            | K::PropertyMember(_)
            | K::PropertyDecl(_)
            | K::PropertyDeclMarks(_)
            | K::PropertySignature(_)
            | K::PropertySignatureAttributes(_)
            | K::Global(_)
            | K::GlobalScan
            | K::ReferencesByName(_)
            | K::IndexReferenceFiles(_)
            | K::NamedCallers
            | K::NumericPopulation(_)
            | K::AccessorFunc(_)
            | K::TypeContrib(_)
            | K::PathClassContrib(_)
            | K::DeclContrib(_)
            | K::ReferenceContrib(_)
            | K::OperatorContrib(_) => None,
        }
    }
}

/// What a derivation derives. The declaration order is the order a cold build
/// evaluates kinds in: each kind comes after the kinds whose facts it mostly
/// reads, so few evaluations read a fact before its producer ran.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum DerivationKind {
    /// A file's syntactic facts: declarations, docs, flow, references and
    /// gmod call-site metadata. Replaced only when the file's text changes.
    Source,
    /// A file's gmod helper scan.
    GmodHelperScan,
    /// The workspace gmod call roles and net-helper registry, folded from
    /// every file's helper scan.
    GmodCallRoles,
    /// The workspace net-helper names, folded from every file's references.
    NetHelperNames,
    /// A file's annotated `load`-style call sites.
    GmodLoadCallSites,
    /// A file's gmod hook, system, realm and scoped-class metadata, vgui
    /// registrations and network-var wrappers.
    GmodPre,
    /// The workspace load graph, execution environments and file realms.
    GmodLoad,
    /// A file's valid-guard signatures.
    ValidGuardScan,
    /// The workspace effective valid-guard signatures.
    ValidGuards,
    /// A closure's inferred positive guards.
    Guard,
    LocalStat,
    AssignStat,
    ForRangeStat,
    FuncStat,
    LocalFuncStat,
    TableField,
    Closure,
    Call,
    Setmetatable,
    /// A file's module export.
    ChunkReturn,
    /// A file's annotated scripted-class and vgui parent call sites.
    GmodClassCallSites,
    /// A file's synthesized scripted-class members, registrations and numeric
    /// populations.
    GmodPost,
    /// What a file's own vgui parent calls resolve to.
    VguiRelations,
    /// The workspace's vgui forwarding methods, folded from every file's
    /// parent calls.
    VguiForwardingParents,
    /// A query: what a file's calls to forwarding methods resolve to.
    VguiForwarding,
    /// The workspace vgui parent chains.
    VguiChains,
    /// A file's `AccessorFunc` getters and setters.
    AccessorFunc,
    /// The dynamic fields one write site files: an assignment or function
    /// statement with an indexed target, or a call with two or more
    /// arguments, which can set fields through `setmetatable` or a setter
    /// helper.
    DynamicFieldWrite,
    /// A file's setmetatable factory members.
    SetmetatableFactory,
    /// What the callee of one call resolves to.
    CallTarget,
    /// A query: whether a method's receiver is authoritative.
    ReceiverAuthority,
    /// A query: what a function passes to each callback parameter it calls.
    CallbackParams,
    /// What one call contributes to the parameters of the functions it calls
    /// and passes closures to.
    CallSiteParam,
    /// A file's callback receiver contributions: what its named vgui
    /// callbacks receive.
    CallSiteParams,
    /// What the calls directly in one function body, or in none, are in the
    /// net subsystem.
    NetCall,
    /// One function body's net summary.
    NetHelper,
    /// The net flows one call starts, receives or materializes.
    NetFlows,
    /// A file's local types guessed from their uses. Runs after the other
    /// closed-stage passes so dynamic fields, call-site params, and net flows
    /// have settled first.
    LocalFallbacks,
    /// What a file's local fallbacks guessed for one declaration: filed by the
    /// run of them that guessed it, never evaluated by itself.
    LocalGuess,
    /// A file's diagnostics: reads only, never evaluated by the engine.
    Diagnostics,
}

impl DerivationKind {
    pub(crate) fn from_u8(v: u8) -> Self {
        match v {
            0 => Self::Source,
            1 => Self::GmodHelperScan,
            2 => Self::GmodCallRoles,
            3 => Self::NetHelperNames,
            4 => Self::GmodLoadCallSites,
            5 => Self::GmodPre,
            6 => Self::GmodLoad,
            7 => Self::ValidGuardScan,
            8 => Self::ValidGuards,
            9 => Self::Guard,
            10 => Self::LocalStat,
            11 => Self::AssignStat,
            12 => Self::ForRangeStat,
            13 => Self::FuncStat,
            14 => Self::LocalFuncStat,
            15 => Self::TableField,
            16 => Self::Closure,
            17 => Self::Call,
            18 => Self::Setmetatable,
            19 => Self::ChunkReturn,
            20 => Self::GmodClassCallSites,
            21 => Self::GmodPost,
            22 => Self::VguiRelations,
            23 => Self::VguiForwardingParents,
            24 => Self::VguiForwarding,
            25 => Self::VguiChains,
            26 => Self::AccessorFunc,
            27 => Self::DynamicFieldWrite,
            28 => Self::SetmetatableFactory,
            29 => Self::CallTarget,
            30 => Self::ReceiverAuthority,
            31 => Self::CallbackParams,
            32 => Self::CallSiteParam,
            33 => Self::CallSiteParams,
            34 => Self::NetCall,
            35 => Self::NetHelper,
            36 => Self::NetFlows,
            37 => Self::LocalFallbacks,
            38 => Self::LocalGuess,
            39 => Self::Diagnostics,
            other => unreachable!("invalid DerivationKind discriminant {other}"),
        }
    }

    pub fn rank(self) -> u8 {
        match self {
            Self::GmodClassCallSites => Self::GmodLoadCallSites as u8,
            Self::LocalStat
            | Self::AssignStat
            | Self::ForRangeStat
            | Self::FuncStat
            | Self::LocalFuncStat
            | Self::TableField
            | Self::Closure
            | Self::Call
            | Self::Setmetatable => Self::LocalStat as u8,
            kind => kind as u8,
        }
    }

    /// The first stage a derivation of this kind runs at: work of the kind
    /// queued before it waits until the run reaches it.
    pub fn first_stage(self) -> AnalysisStage {
        match self {
            // Locals are guessed only once unsettled reads floor.
            Self::LocalFallbacks | Self::LocalGuess => StageRule::FloorUnsettled.holds_from(),
            // The passes that infer across a whole file, and the per-site
            // dynamic-field writes, call targets and net derivations, run once
            // the statements settled: run earlier, each runs again for every
            // read that settles after it.
            Self::DynamicFieldWrite
            | Self::CallTarget
            | Self::ReceiverAuthority
            | Self::CallbackParams
            | Self::CallSiteParam
            | Self::CallSiteParams
            | Self::NetCall
            | Self::NetHelper
            | Self::NetFlows => AnalysisStage::Closed,
            _ => AnalysisStage::Open,
        }
    }

    /// Whether derivations of this kind are statements.
    pub fn is_statement(self) -> bool {
        self.rank() == Self::LocalStat.rank()
    }

    /// Whether a loop of statements can close through derivations of this
    /// kind: statements, and the passes that run once the statements settle,
    /// which read what statements settled to and write facts statements read
    /// back. A cold build settles such a loop from the statements alone. A
    /// file's local fallbacks close one through the guess it rests on, not as
    /// a whole.
    pub fn closes_loops(self) -> bool {
        self != Self::LocalFallbacks
            && (self.is_statement()
                || (self.first_stage() == AnalysisStage::Closed && !self.is_query()))
    }

    /// Whether running a derivation of this kind settles one loops close
    /// through: itself, or the guesses local fallbacks make.
    pub fn settles_loops(self) -> bool {
        self == Self::LocalFallbacks || (self.closes_loops() && self != Self::LocalGuess)
    }

    /// Whether derivations of this kind write fields of the tables the types
    /// they read lead to.
    pub fn writes_found_fields(self) -> bool {
        matches!(self, Self::DynamicFieldWrite | Self::Setmetatable)
    }

    /// Whether derivations of this kind are queries: computed when first
    /// read rather than scheduled, and re-computed when a read of theirs moves.
    pub fn is_query(self) -> bool {
        matches!(
            self,
            Self::ReceiverAuthority | Self::CallbackParams | Self::VguiForwarding
        )
    }
}

/// One derivation: a recipe kind applied at a syntax site of a file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DerivationId {
    pub kind: DerivationKind,
    pub file_id: FileId,
    syntax_kind: LuaSyntaxKind,
    start: u32,
    end: u32,
}

const _: () = assert!(std::mem::size_of::<DerivationId>() == 16);

impl DerivationId {
    pub fn new(kind: DerivationKind, file_id: FileId, syntax: LuaSyntaxId) -> Self {
        let range = syntax.get_range();
        Self {
            kind,
            file_id,
            syntax_kind: syntax.get_kind(),
            start: range.start().into(),
            end: range.end().into(),
        }
    }

    /// A derivation over the whole workspace.
    pub fn workspace(kind: DerivationKind) -> Self {
        Self {
            kind,
            file_id: FileId::VIRTUAL,
            syntax_kind: LuaSyntaxKind::None,
            start: 0,
            end: 0,
        }
    }

    /// `file_id`'s diagnostics, whatever its text.
    pub fn diagnostics(file_id: FileId) -> Self {
        Self::of_file(DerivationKind::Diagnostics, file_id)
    }

    /// `file_id`'s local fallbacks, whatever its text.
    pub fn local_fallbacks(file_id: FileId) -> Self {
        Self::of_file(DerivationKind::LocalFallbacks, file_id)
    }

    /// The derivations of the statement or call this one derives, itself among
    /// them.
    pub(crate) fn same_statement(self) -> impl Iterator<Item = Self> {
        use DerivationKind as K;
        [
            K::AssignStat,
            K::FuncStat,
            K::Call,
            K::DynamicFieldWrite,
            K::Setmetatable,
        ]
        .into_iter()
        .map(move |kind| Self { kind, ..self })
    }

    pub(crate) fn of_file(kind: DerivationKind, file_id: FileId) -> Self {
        Self {
            kind,
            file_id,
            syntax_kind: LuaSyntaxKind::None,
            start: 0,
            end: 0,
        }
    }

    /// What `decl_id`'s file's local fallbacks guess for it.
    pub fn guess(decl_id: LuaDeclId) -> Self {
        let position = decl_id.position.into();
        Self {
            start: position,
            end: position,
            ..Self::of_file(DerivationKind::LocalGuess, decl_id.file_id)
        }
    }

    /// What `file_id`'s local fallbacks write for no one declaration.
    fn unclaimed_guess(file_id: FileId) -> Self {
        Self {
            end: u32::MAX,
            ..Self::of_file(DerivationKind::LocalGuess, file_id)
        }
    }

    /// This derivation once what `from` holds of its file stands at `to`, if
    /// that holds the syntax it is applied at.
    pub(crate) fn moved_with(self, from: TextRange, to: TextRange) -> Option<Self> {
        self.site().filter(|site| from.contains_range(*site))?;
        self.moved_by(|site| Some(site - from.start() + to.start()))
    }

    /// This derivation once `image` says where the syntax it is applied at
    /// stands: one of a whole file is itself.
    pub(crate) fn moved_by(
        self,
        image: impl FnOnce(TextRange) -> Option<TextRange>,
    ) -> Option<Self> {
        let Some(site) = self.site() else {
            return Some(self);
        };
        let moved = image(site)?;
        Some(Self {
            start: moved.start().into(),
            end: moved.end().into(),
            ..self
        })
    }

    /// The syntax this is applied at, if it is not of a whole file.
    fn site(self) -> Option<TextRange> {
        let applied_at_syntax = self.syntax_kind != LuaSyntaxKind::None
            || (self.kind == DerivationKind::LocalGuess && self.end != u32::MAX);
        applied_at_syntax.then(|| TextRange::new(self.start.into(), self.end.into()))
    }

    /// The derivation whose evaluation computes this one: a guess's file's
    /// local fallbacks, and any other itself.
    pub fn evaluator(self) -> Self {
        match self.kind {
            DerivationKind::LocalGuess => Self::local_fallbacks(self.file_id),
            _ => self,
        }
    }

    pub fn syntax_id(&self) -> LuaSyntaxId {
        LuaSyntaxId::new(
            self.syntax_kind.into(),
            TextRange::new(self.start.into(), self.end.into()),
        )
    }

    fn order_key(&self) -> (u8, FileId, u32, u32, DerivationKind, u16) {
        // Walk nodes of one file interleave in source order.
        (
            self.kind.rank(),
            self.file_id,
            self.start,
            self.end,
            self.kind,
            self.syntax_kind as u16,
        )
    }
}

impl Ord for DerivationId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order_key().cmp(&other.order_key())
    }
}

impl PartialOrd for DerivationId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// What one evaluation read and wrote.
#[derive(Debug)]
pub struct Evaluation {
    pub id: DerivationId,
    /// Reads interned in the lent [`KeyTable`], in order, once per open
    /// frame: a frame's reads are the log from where it opened.
    log: Vec<KeyIdx>,
    /// The slots of the log, each once.
    read: Vec<KeyIdx>,
    /// The open frames, innermost last; see [`frames`].
    frames: Vec<frames::Frame>,
    /// References the open frames read as walking from no keyed origin, once
    /// per frame; see [`frames::consult_unkeyed`].
    unkeyed: Vec<u64>,
    /// Under `GLUALS_CHECK_CACHE`, the reuses already checked.
    checks: FxHashSet<u64>,
    /// The log as memos outliving the evaluation see it.
    log_handle: std::sync::Arc<frames::LogHandle>,
    /// What it read for each declaration it guesses, of local fallbacks.
    guesses: Option<Box<guesses::GuessLog>>,
    /// The stamp the evaluation began under.
    stamp: u64,
    /// Reads made while no key table is lent, of keys the viewed graph (see
    /// [`view_graph`]) has no slot for.
    reads: FxHashSet<HashedKey>,
    /// The reads made while viewing a graph, if one was viewed.
    viewed: Option<Box<parts::PartLog>>,
    /// Keys already read that an owner identity and a name name, see
    /// [`note_named_read`].
    named_reads: hashbrown::HashTable<NamedRead>,
    /// Cheap identities of keys already in `reads`, see [`note_read_by`].
    read_identities: rustc_hash::FxHashMap<(u8, u128), KeyIdx>,
    /// The slots this evaluation already interned, by key hash: a repeat
    /// read probes them instead of the key table's index.
    seen_slots: hashbrown::HashTable<(u64, KeyIdx)>,
    /// The keys the evaluation wrote, pushed once per write.
    outputs: Vec<HashedKey>,
    /// Keys the evaluation re-filed without producing them, see [`rehoming`].
    moved: FxHashSet<HashedKey>,
    /// Fingerprints taken when an earlier stage of a staged evaluation ended:
    /// other evaluations write between its stages.
    staged: rustc_hash::FxHashMap<HashedKey, Fingerprint>,
    /// Set while the evaluation runs nested in one it suspended on the same
    /// lent table; see [`SharedTable`].
    shared: Option<SharedTable>,
}

/// What an evaluation nested in another on one lent [`KeyTable`] owes it: a
/// slot's log stamp says which evaluation logged it since when, so the
/// stamps it overwrote go back once the suspended one resumes, and a write
/// of a key either read counts as read here.
#[derive(Debug)]
struct SharedTable {
    /// The stamp of the outermost evaluation sharing the table.
    since: u64,
    /// The log stamps it overwrote, oldest first.
    overwritten: Vec<(KeyIdx, u64)>,
}

/// An evaluation a superstep task ended, kept until the barrier files it: its
/// results without the lookups it needed only while it recorded, and with the
/// sets a task's evaluation rarely fills boxed apart.
pub(crate) struct EndedEvaluation {
    pub id: DerivationId,
    /// The part of the read log its memos point into.
    log: Vec<KeyIdx>,
    /// Where that part starts in the log.
    log_start: u32,
    /// The length of the whole log.
    log_len: u32,
    #[cfg(test)]
    whole_log: Vec<KeyIdx>,
    read_start: u32,
    read_len: u32,
    log_handle: Option<std::sync::Arc<frames::LogHandle>>,
    #[cfg(test)]
    stamp: u64,
    outputs: Vec<HashedKey>,
    rare: Option<Box<RareResults>>,
}

/// The results of an [`EndedEvaluation`] that are empty for most.
#[derive(Default)]
struct RareResults {
    guesses: Vec<guesses::Guess>,
    #[cfg(test)]
    checks: FxHashSet<u64>,
    reads: FxHashSet<HashedKey>,
    moved: FxHashSet<HashedKey>,
    #[cfg(test)]
    staged: rustc_hash::FxHashMap<HashedKey, Fingerprint>,
}

impl EndedEvaluation {
    /// The keys the evaluation wrote, each once.
    pub fn outputs(&self) -> impl Iterator<Item = &HashedKey> {
        self.outputs.iter()
    }

    /// The keys the evaluation re-filed without producing them.
    pub fn moved(&self) -> impl Iterator<Item = &HashedKey> {
        self.rare.iter().flat_map(|rare| rare.moved.iter())
    }

    /// The reads `range` of the whole log, where the kept part holds them.
    pub(crate) fn logged(&self, range: std::ops::Range<usize>) -> Option<&[KeyIdx]> {
        let kept_from = self.log_start as usize;
        let (start, end) = (
            range.start.checked_sub(kept_from)?,
            range.end.checked_sub(kept_from)?,
        );
        self.log.get(start..end)
    }

    pub(crate) fn read_range(&self) -> std::ops::Range<usize> {
        let start = self.read_start as usize;
        start..start + self.read_len as usize
    }

    pub(crate) fn read_slots<'a>(&self, read_pool: &'a [KeyIdx]) -> &'a [KeyIdx] {
        &read_pool[self.read_range()]
    }

    fn into_recorded_raw(
        self,
    ) -> (
        DerivationId,
        std::ops::Range<usize>,
        Vec<HashedKey>,
        Vec<guesses::Guess>,
    ) {
        let read_range = self.read_range();
        let guesses = self.rare.map(|rare| rare.guesses).unwrap_or_default();
        (self.id, read_range, self.outputs, guesses)
    }

    /// The evaluation as it ended, to file.
    #[cfg(test)]
    pub(crate) fn into_evaluation(self, read_pool: &[KeyIdx]) -> Evaluation {
        let read = self.read_slots(read_pool).to_vec();
        let rare = self.rare.map(|rare| *rare).unwrap_or_default();
        Evaluation {
            id: self.id,
            log: self.whole_log,
            read,
            frames: Vec::new(),
            unkeyed: Vec::new(),
            checks: rare.checks,
            log_handle: self
                .log_handle
                .unwrap_or_else(|| std::sync::Arc::new(frames::LogHandle::default())),
            stamp: self.stamp,
            reads: rare.reads,
            viewed: None,
            named_reads: hashbrown::HashTable::new(),
            read_identities: rustc_hash::FxHashMap::default(),
            seen_slots: hashbrown::HashTable::new(),
            outputs: self.outputs,
            moved: rare.moved,
            staged: rare.staged,
            shared: None,
            guesses: None,
        }
    }
}

impl Evaluation {
    /// The evaluation as a task keeps it once it ended: its buffers and
    /// lookups are left to the next evaluation on this thread.
    pub(crate) fn into_ended(
        mut self: Box<Self>,
        read_start: u32,
        read_len: u32,
        keep_log: bool,
    ) -> EndedEvaluation {
        self.outputs.sort_unstable_by_key(|key| key.hash);
        self.outputs.dedup();
        let log_len = u32::try_from(self.log.len()).expect("fewer than 2^32 reads");
        let mut log_start = 0;
        let (log, log_handle) = if keep_log {
            let (start, end) = self.log_handle.window_bounds(self.log.len());
            log_start = start as u32;
            let handle = std::sync::Arc::clone(&self.log_handle);
            (self.log[start..end].to_vec(), Some(handle))
        } else {
            (Vec::new(), None)
        };
        let guesses = self.take_guesses();
        let has_rare = !self.reads.is_empty()
            || !self.moved.is_empty()
            || !guesses.is_empty()
            || cfg!(test) && (!self.checks.is_empty() || !self.staged.is_empty());
        let rare = has_rare.then(|| {
            Box::new(RareResults {
                guesses,
                #[cfg(test)]
                checks: std::mem::take(&mut self.checks),
                reads: std::mem::take(&mut self.reads),
                moved: std::mem::take(&mut self.moved),
                #[cfg(test)]
                staged: std::mem::take(&mut self.staged),
            })
        });
        let ended = EndedEvaluation {
            id: self.id,
            log,
            log_start,
            log_len,
            #[cfg(test)]
            whole_log: self.log.clone(),
            read_start,
            read_len,
            log_handle,
            #[cfg(test)]
            stamp: self.stamp,
            outputs: self.outputs.split_off(0),
            rare,
        };
        self.park();
        ended
    }

    /// The keys the evaluation wrote, once per write.
    pub fn outputs(&self) -> impl Iterator<Item = &HashedKey> {
        self.outputs.iter()
    }

    /// The keys the evaluation read while no key table was lent.
    pub fn unlent_reads(&self) -> impl Iterator<Item = &HashedKey> {
        self.reads.iter()
    }

    /// Takes the fingerprint of each read made while no key table was lent
    /// into its slot's cache in `graph`, where it has one: an evaluation
    /// computed off the root's thread fingerprints its reads where it ran.
    /// Query outputs are left to the root, where fingerprinting may compute
    /// them.
    pub fn fingerprint_unlent_reads(
        &self,
        graph: &ReaderGraph,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
    ) {
        for key in &self.reads {
            if let Some(slot) = graph.find_slot(key)
                && !graph.keys().is_query(slot)
            {
                graph.slot_fingerprint(slot, &fingerprint);
            }
        }
    }

    /// The keys the evaluation re-filed without producing them: their readers
    /// are re-checked, but the evaluation is not one of their producers.
    pub fn moved(&self) -> impl Iterator<Item = &HashedKey> {
        self.moved.iter()
    }

    /// Fingerprints the reads made so far, for an evaluation suspended while
    /// other evaluations run: what it read is compared with what it saw, not
    /// with what they wrote afterwards. Reads [`records_read`] drops are not
    /// fingerprinted: they are dropped either way.
    pub fn fingerprint_stage(&mut self, fingerprint: impl Fn(&FactKey) -> Fingerprint) {
        let id = self.id;
        self.outputs.sort_unstable_by_key(|key| key.hash);
        self.outputs.dedup();
        self.outputs.shrink_to_fit();
        if id.kind == DerivationKind::Source {
            self.reads
                .retain(|key| key.owning_file() != Some(id.file_id));
            self.reads.shrink_to_fit();
        }
        for key in &self.reads {
            if self.staged.contains_key(key) {
                continue;
            }
            if !records_read(id, key, |_| contains_hashed(&self.outputs, key)) {
                continue;
            }
            self.staged.insert(key.clone(), fingerprint(key));
        }
    }

    /// Takes the outputs [`is_own_source_output`] keeps out of the record, as
    /// the hashes [`ReaderGraph::replace_batch`] files them by.
    pub(crate) fn take_own_source_outputs(&mut self) -> Vec<u32> {
        let id = self.id;
        let mut own = Vec::with_capacity(self.outputs.len());
        self.outputs.retain(|key| {
            let is_own = is_own_source_output(id, key);
            if is_own {
                own.push(key.hash as u32);
            }
            !is_own
        });
        self.outputs.shrink_to_fit();
        own.shrink_to_fit();
        own
    }

    /// The evaluation's reads, fingerprinted by `fingerprint` as they stand
    /// now, and its outputs. A primary fact it produced itself is not a read;
    /// a shared one still is, since other writers can move it.
    ///
    /// Fingerprints are taken when the evaluation ends: nothing but the
    /// evaluation itself writes while it runs, so any difference from what a
    /// read saw is the evaluation's own contribution, which must not make it
    /// its own reader.
    pub fn into_parts(
        self,
        fingerprint: impl Fn(&HashedKey) -> Fingerprint,
    ) -> (DerivationId, Vec<(HashedKey, Fingerprint)>, Vec<HashedKey>) {
        let (id, reads, outputs) = self.into_unfingerprinted_parts();
        let reads = reads
            .into_iter()
            .map(|(key, seen)| {
                let seen = seen.unwrap_or_else(|| fingerprint(&key));
                (key, seen)
            })
            .collect();
        (id, reads, outputs)
    }

    /// The evaluation's interned reads, its reads made while no key table
    /// was lent, and its outputs.
    #[allow(clippy::type_complexity)]
    pub fn into_recorded(mut self) -> (DerivationId, Vec<KeyIdx>, Vec<HashedKey>, Vec<HashedKey>) {
        // A resumed evaluation logs again what it read before it resumed.
        let mut slots = std::mem::take(&mut self.read);
        slots.sort_unstable();
        slots.dedup();
        debug_assert!({
            let mut logged = self.log.clone();
            logged.sort_unstable();
            logged.dedup();
            logged == slots
        });
        self.outputs.sort_unstable_by_key(|key| key.hash);
        self.outputs.dedup();
        let id = self.id;
        let reads = self.reads.drain().collect();
        let outputs = std::mem::take(&mut self.outputs);
        Box::new(self).park();
        (id, slots, reads, outputs)
    }

    /// The reads of the evaluation of a file's diagnostics, which viewed
    /// `graph` (see [`view_graph`]), each fingerprinted as it stands, with the
    /// parts that made it, added to what the parts left unchecked read when
    /// they last were. The reads of the file's own facts are only named: what
    /// moves one tells the parts that read it (see
    /// [`ReaderGraph::own_facts_moved`]).
    pub(crate) fn into_diagnostic_reads(
        self,
        graph: &ReaderGraph,
        kept: KeptReads,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
    ) -> ViewedReads {
        let (id, viewed) = self.into_part_log(graph);
        let KeptReads {
            mut slots,
            mut keys,
            mut own,
        } = kept;
        let merges = !slots.is_empty() || !keys.is_empty();
        let mut own_read = |key: &FactKey, hash: u64, parts| {
            if !is_own_fact(id.file_id, key) {
                return false;
            }
            own.push((parts::own_hash(hash), parts));
            // A write of the base moves what is read out of it.
            if let Some(base) = key.base() {
                own.push((parts::own_hash(HashedKey::hash_fact(&base)), parts));
            }
            true
        };
        for (read, parts) in viewed.into_readers() {
            match read {
                parts::Read::Slot(slot) => {
                    let key = graph.key(slot);
                    if !own_read(key, HashedKey::hash_fact(key), parts)
                        && records_read(id, key, |_| false)
                    {
                        slots.push((slot, graph.slot_fingerprint(slot, &fingerprint), parts));
                    }
                }
                parts::Read::Absent(key) => {
                    if !own_read(&key, key.hash, parts) && records_read(id, &key, |_| false) {
                        let seen = fingerprint(&key);
                        keys.push((key, seen, parts));
                    }
                }
            }
        }
        slots.sort_unstable_by_key(|(slot, ..)| *slot);
        if merges {
            slots.dedup_by(|next, kept| {
                let same = next.0 == kept.0;
                if same {
                    kept.2 |= next.2;
                }
                same
            });
            keys.sort_unstable_by_key(|(key, ..)| key.hash);
            keys.dedup_by(|next, kept| {
                let same = next.0 == kept.0;
                if same {
                    kept.2 |= next.2;
                }
                same
            });
        }
        let mut names = parts::PartSets::default();
        let reads = slots
            .iter()
            .map(|(.., parts)| *parts)
            .chain(keys.iter().map(|(.., parts)| *parts))
            .map(|parts| names.name(parts))
            .collect();
        ViewedReads {
            seen: slots.iter().map(|(_, seen, _)| *seen).collect(),
            slots: slots.iter().map(|(slot, ..)| *slot).collect(),
            keys: keys.into_iter().map(|(key, seen, _)| (key, seen)).collect(),
            parts: Some(ReadParts::new(names, reads, own)),
            file_revision: None,
        }
    }

    fn into_part_log(mut self, graph: &ReaderGraph) -> (DerivationId, Box<parts::PartLog>) {
        let id = self.id;
        let mut viewed = self.viewed.take().unwrap_or_default();
        viewed.charge(Parts::ALL);
        for key in self.reads.drain() {
            viewed.log_key(graph.find_slot(&key), key, 0);
        }
        Box::new(self).park();
        (id, viewed)
    }

    /// [`Self::into_parts`] with each read's fingerprint left to the caller,
    /// except those an earlier stage already took.
    #[allow(clippy::type_complexity)]
    pub fn into_unfingerprinted_parts(
        mut self,
    ) -> (
        DerivationId,
        Vec<(HashedKey, Option<Fingerprint>)>,
        Vec<HashedKey>,
    ) {
        debug_assert!(self.log.is_empty(), "interned reads need the key table");
        self.outputs.sort_unstable_by_key(|key| key.hash);
        self.outputs.dedup();
        let id = self.id;
        let mut reads = Vec::with_capacity(self.reads.len());
        for key in self.reads.drain() {
            if records_read(id, &key, |_| contains_hashed(&self.outputs, &key)) {
                let seen = self
                    .staged
                    .get(&key)
                    .filter(|_| !contains_hashed(&self.outputs, &key))
                    .copied();
                reads.push((key, seen));
            }
        }
        let outputs = std::mem::take(&mut self.outputs);
        Box::new(self).park();
        (id, reads, outputs)
    }

    /// The kept read keys of an evaluation whose outputs and staged
    /// fingerprints are not needed by the caller.
    fn into_read_keys(mut self) -> Vec<HashedKey> {
        debug_assert!(self.log.is_empty(), "interned reads need the key table");
        if !self.outputs.is_empty() {
            self.outputs.sort_unstable_by_key(|key| key.hash);
            self.outputs.dedup();
        }
        let id = self.id;
        let mut reads = Vec::with_capacity(self.reads.len());
        for key in self.reads.drain() {
            let kept = if self.outputs.is_empty() {
                records_read(id, &key, |_| false)
            } else {
                records_read(id, &key, |_| contains_hashed(&self.outputs, &key))
            };
            if kept {
                reads.push(key);
            }
        }
        Box::new(self).park();
        reads
    }
}

/// What an evaluation that viewed the reader graph read, with the
/// fingerprints it saw: slots of the graph as it stood, which hold only until
/// the graph next changes, each beside the fingerprint at its position in
/// `seen`, and the keys it had no slot for.
#[derive(Debug, Clone, Default)]
pub struct ViewedReads {
    slots: Box<[KeyIdx]>,
    seen: Box<[Fingerprint]>,
    keys: Box<[(HashedKey, Fingerprint)]>,
    /// For a file's diagnostics, the parts that made each read of `slots` and
    /// then of `keys`.
    parts: Option<ReadParts>,
    pub(crate) file_revision: Option<u64>,
}

impl ViewedReads {
    /// Reads made with no graph viewed, each with the fingerprint it saw.
    pub fn from_keys(keys: Vec<(HashedKey, Fingerprint)>) -> Self {
        Self {
            slots: Box::default(),
            seen: Box::default(),
            keys: keys.into_boxed_slice(),
            parts: None,
            file_revision: None,
        }
    }

    fn part_reads(&self) -> Option<impl Iterator<Item = (Read<'_>, Fingerprint, Parts)>> {
        let parts = self.parts.as_ref()?;
        let slots = self.slots.iter().map(|slot| Read::Slot(*slot));
        let slots = slots.zip(self.seen.iter().copied());
        let keys = self.keys.iter().map(|(key, seen)| (Read::Key(key), *seen));
        Some(
            slots
                .chain(keys)
                .zip(parts.reads())
                .map(|((read, seen), parts)| (read, seen, parts)),
        )
    }

    /// The parts that read a fact of another file that holds another value
    /// now, or `None` if the reads were not told apart by part.
    pub(crate) fn moved_parts(
        &self,
        graph: &ReaderGraph,
        fingerprint: impl Fn(&FactKey) -> Fingerprint,
    ) -> Option<Parts> {
        let mut moved = Parts::NONE;
        for (read, seen, parts) in self.part_reads()? {
            if parts.without(moved).is_empty() {
                continue;
            }
            let now = match read {
                Read::Slot(slot) => graph.slot_fingerprint(slot, &fingerprint),
                Read::Key(key) => fingerprint(key),
            };
            if now != seen {
                moved |= parts;
            }
        }
        Some(moved)
    }

    /// What the parts other than `checked` read.
    pub(crate) fn kept(&self, checked: Parts) -> KeptReads {
        let mut kept = KeptReads::default();
        let Some(reads) = self.part_reads() else {
            return kept;
        };
        for (read, seen, parts) in reads {
            let parts = parts.without(checked);
            match read {
                _ if parts.is_empty() => {}
                Read::Slot(slot) => kept.slots.push((slot, seen, parts)),
                Read::Key(key) => kept.keys.push((key.clone(), seen, parts)),
            }
        }
        kept.keep_own(self.parts.as_ref(), checked);
        kept
    }

    /// The slot reads, each with the fingerprint it saw, the key reads, and
    /// the parts that made both.
    #[allow(clippy::type_complexity)]
    pub(crate) fn into_parts(
        self,
    ) -> (
        Vec<(KeyIdx, Fingerprint)>,
        Vec<(HashedKey, Fingerprint)>,
        Option<ReadParts>,
    ) {
        let slots = self
            .slots
            .iter()
            .copied()
            .zip(self.seen.iter().copied())
            .collect();
        (slots, self.keys.into_vec(), self.parts)
    }

    /// The heap bytes the reads hold, their keys' own heap aside.
    pub(crate) fn heap_bytes(&self) -> usize {
        use std::mem::size_of;
        self.slots.len() * size_of::<KeyIdx>()
            + self.seen.len() * size_of::<Fingerprint>()
            + self.keys.len() * size_of::<(HashedKey, Fingerprint)>()
            + self.parts.as_ref().map_or(0, ReadParts::heap_bytes)
    }

    /// Every key read, for tests.
    #[cfg(test)]
    pub fn keys<'a>(&'a self, graph: &'a ReaderGraph) -> impl Iterator<Item = &'a FactKey> {
        self.slots
            .iter()
            .map(|slot| graph.key(*slot))
            .chain(self.keys.iter().map(|(key, _)| key.key()))
    }
}

/// What a read of [`ViewedReads`] names.
enum Read<'a> {
    Slot(KeyIdx),
    Key(&'a HashedKey),
}

/// Whether `key` names a fact only `file_id`'s own text and derivations place:
/// no edit of another file renames it, and what it is read out of is the
/// file's too.
fn is_own_fact(file_id: FileId, key: &FactKey) -> bool {
    key.owning_file() == Some(file_id)
        && !matches!(key, FactKey::FilePath(_))
        && key
            .base()
            .is_none_or(|base| base.owning_file() == Some(file_id))
        && graph::positional_files(key).all(|named| named == file_id)
}

/// Whether evaluation `id` records its read of `key`. A primary fact it
/// produced itself is not a read, nor is a source fact of its own file: a
/// change replaces all of that file's derivations, and a source layer runs
/// before any of its file's derivations.
#[inline]
pub(crate) fn records_read(
    id: DerivationId,
    key: &FactKey,
    is_output: impl Fn(&FactKey) -> bool,
) -> bool {
    if is_output(key) && key.is_primary() {
        return false;
    }
    if (id.kind == DerivationKind::Source || key.is_file_source())
        && key.owning_file() == Some(id.file_id)
    {
        return false;
    }
    true
}

/// Whether `key` is an output of source layer `id` in its own file that the
/// reader graph files by hash alone, not in the source layer's record.
fn is_own_source_output(id: DerivationId, key: &FactKey) -> bool {
    id.kind == DerivationKind::Source
        && key.owning_file() == Some(id.file_id)
        && !key.is_file_source()
}

/// Whether `key` is one of `sorted`, a vec sorted by [`HashedKey`]'s stored
/// hash and deduplicated.
fn contains_hashed(sorted: &[HashedKey], key: &HashedKey) -> bool {
    contains_fact(sorted, key.key(), key.hash)
}

fn contains_fact(sorted: &[HashedKey], key: &FactKey, hash: u64) -> bool {
    let start = sorted.partition_point(|probe| probe.hash < hash);
    sorted[start..]
        .iter()
        .take_while(|probe| probe.hash == hash)
        .any(|probe| probe.key() == key)
}

const FLAG_CURRENT: u8 = 1 << 0;
const FLAG_WORKER: u8 = 1 << 1;
const FLAG_KEYS: u8 = 1 << 2;
const FLAG_VIEW: u8 = 1 << 3;
const FLAG_CAPTURED: u8 = 1 << 4;

/// Hot thread-local recording state consolidated into a single TLS slot so
/// read/frame hooks perform one TLS lookup and fast bit-flag checks instead
/// of querying 3-5 separate `LocalKey`s.
struct RecordingTls {
    untracked: std::cell::Cell<u32>,
    rehoming: std::cell::Cell<u32>,
    write_generation: std::cell::Cell<u64>,
    noted_reads: std::cell::Cell<u64>,
    rhs_read_fallback: std::cell::Cell<Option<bool>>,
    flags: std::cell::Cell<u8>,
    current: RefCell<Option<Box<Evaluation>>>,
    worker: RefCell<Option<transport::WorkerContext>>,
    keys: RefCell<Option<KeyTable>>,
    view: RefCell<Option<std::sync::Arc<ReaderGraph>>>,
}

impl RecordingTls {
    const fn new() -> Self {
        Self {
            untracked: std::cell::Cell::new(0),
            rehoming: std::cell::Cell::new(0),
            write_generation: std::cell::Cell::new(0),
            noted_reads: std::cell::Cell::new(0),
            rhs_read_fallback: std::cell::Cell::new(None),
            flags: std::cell::Cell::new(0),
            current: RefCell::new(None),
            worker: RefCell::new(None),
            keys: RefCell::new(None),
            view: RefCell::new(None),
        }
    }

    #[inline]
    fn set_flag(&self, bit: u8, on: bool) {
        let flags = self.flags.get();
        self.flags.set(if on { flags | bit } else { flags & !bit });
    }

    #[inline]
    fn set_current(&self, value: Option<Box<Evaluation>>) -> Option<Box<Evaluation>> {
        self.set_flag(FLAG_CURRENT, value.is_some());
        self.current.replace(value)
    }

    #[inline]
    fn set_worker(
        &self,
        value: Option<transport::WorkerContext>,
    ) -> Option<transport::WorkerContext> {
        self.set_flag(FLAG_WORKER, value.is_some());
        self.worker.replace(value)
    }

    #[inline]
    fn set_keys(&self, value: Option<KeyTable>) -> Option<KeyTable> {
        self.set_flag(FLAG_KEYS, value.is_some());
        self.keys.replace(value)
    }

    #[inline]
    fn set_view(
        &self,
        value: Option<std::sync::Arc<ReaderGraph>>,
    ) -> Option<std::sync::Arc<ReaderGraph>> {
        self.set_flag(FLAG_VIEW, value.is_some());
        self.view.replace(value)
    }
}

thread_local! {
    static RECORDER: RecordingTls = const { RecordingTls::new() };
    /// Evaluations suspended on this thread by one begun inside them.
    #[expect(clippy::vec_box, reason = "a box moves in from `RECORDER.current` and back uncopied")]
    static SUSPENDED: RefCell<Vec<Box<Evaluation>>> = const { RefCell::new(Vec::new()) };
    static CAPTURED: RefCell<Option<FxHashSet<HashedKey>>> = const { RefCell::new(None) };
    /// The positions among the current evaluation's outputs of the writes
    /// noted since [`noting_writes_once`] began, with the evaluation's stamp.
    static NOTED_ONCE: RefCell<Option<(u64, Vec<usize>)>> = const { RefCell::new(None) };
    /// An evaluation that ended, emptied, for the next one to record in.
    static SPARE: RefCell<Option<Box<Evaluation>>> = const { RefCell::new(None) };
    /// The evaluations to run again; see [`rerun_current`].
    static RERUNS: RefCell<Vec<DerivationId>> = const { RefCell::new(Vec::new()) };
}

/// Starts tracking fallback reads for one right-hand side.
pub fn set_rhs_read_fallback() -> RhsReadFallbackGuard {
    RhsReadFallbackGuard(RECORDER.with(|r| r.rhs_read_fallback.replace(Some(false))))
}

/// Whether a fallback read has a consumer on this thread.
#[inline]
pub(super) fn tracks_fallback_reads() -> bool {
    RECORDER.with(|r| r.rhs_read_fallback.get().is_some() || (r.flags.get() & FLAG_CURRENT) != 0)
}

/// Notes that the right-hand side being evaluated read a local fallback.
pub fn note_fallback_read() {
    RECORDER.with(|r| {
        if r.rhs_read_fallback.get().is_some() {
            r.rhs_read_fallback.set(Some(true));
        }
        if (r.flags.get() & FLAG_CURRENT) != 0
            && let Some(evaluation) = r.current.borrow_mut().as_mut()
        {
            frames::note_fallback_read(evaluation);
        }
    });
}

/// Whether the right-hand side being evaluated read a local fallback.
pub fn rhs_read_fallback() -> bool {
    RECORDER.with(|r| r.rhs_read_fallback.get().unwrap_or(false))
}

/// Restores the previous right-hand-side fallback-read state on drop.
pub struct RhsReadFallbackGuard(Option<bool>);

impl Drop for RhsReadFallbackGuard {
    fn drop(&mut self) {
        RECORDER.with(|r| r.rhs_read_fallback.set(self.0));
    }
}

/// Lets evaluations on this thread reuse memoised values against `graph`
/// without a lent table, until the returned guard drops.
pub fn view_graph(graph: std::sync::Arc<ReaderGraph>) -> ViewedGraph {
    RECORDER.with(|r| {
        r.set_view(Some(graph));
        if let Some(evaluation) = r.current.borrow_mut().as_mut() {
            evaluation.viewed = Some(Box::default());
        }
    });
    ViewedGraph
}

/// Ends [`view_graph`] when dropped, unwinding included.
#[must_use]
pub struct ViewedGraph;

impl Drop for ViewedGraph {
    fn drop(&mut self) {
        RECORDER.with(|r| {
            r.set_view(None);
        });
    }
}

/// Runs `f` outside any evaluation and returns every key it wrote: a reset
/// moves facts other derivations produced, whose readers must be re-checked.
pub fn capture_writes(f: impl FnOnce()) -> FxHashSet<HashedKey> {
    debug_assert!(
        RECORDER.with(|r| (r.flags.get() & FLAG_CURRENT) == 0),
        "writes captured inside an evaluation"
    );
    let mut previous = Some(CAPTURED.with(|captured| captured.replace(Some(FxHashSet::default()))));
    RECORDER.with(|r| r.set_flag(FLAG_CAPTURED, true));
    let _restore = OnDrop(move || {
        let prev = previous.take().flatten();
        RECORDER.with(|r| r.set_flag(FLAG_CAPTURED, prev.is_some()));
        CAPTURED.with(|captured| *captured.borrow_mut() = prev);
    });
    f();
    CAPTURED
        .with(|captured| captured.borrow_mut().take())
        .unwrap_or_default()
}

/// Advances whenever an evaluation writes a fact, so inference memoised
/// before the write can tell it is stale.
#[inline]
pub fn write_generation() -> u64 {
    RECORDER.with(|r| r.write_generation.get())
}

/// Advances the write generation for a change of the index made outside an
/// evaluation, such as a switch to another view of it.
#[inline]
pub(crate) fn advance_write_generation() {
    RECORDER.with(|r| r.write_generation.set(r.write_generation.get() + 1));
}

/// Runs its function when dropped, unwinding included.
pub(crate) struct OnDrop<F: FnMut()>(pub(crate) F);

impl<F: FnMut()> Drop for OnDrop<F> {
    fn drop(&mut self) {
        (self.0)();
    }
}

/// Runs `f` without recording its reads. For an index's own bookkeeping: a
/// lookup that only decides where a write is stored, when the index keeps
/// that placement consistent itself whatever the order of writes.
#[inline]
pub fn untracked<T>(f: impl FnOnce() -> T) -> T {
    RECORDER.with(|r| r.untracked.set(r.untracked.get() + 1));
    let _depth = OnDrop(|| RECORDER.with(|r| r.untracked.set(r.untracked.get() - 1)));
    f()
}

/// Runs `f` noting each output it writes once: a write of a key `f` already
/// noted as an output adds nothing to the evaluation's outputs, which are a
/// set, and is skipped.
pub fn noting_writes_once<T>(f: impl FnOnce() -> T) -> T {
    struct Scope;
    impl Drop for Scope {
        fn drop(&mut self) {
            NOTED_ONCE.with(|noted| noted.borrow_mut().take());
        }
    }
    if NOTED_ONCE.with(|noted| noted.borrow().is_some()) {
        return f();
    }
    let stamp = RECORDER.with(|r| {
        if (r.flags.get() & FLAG_CURRENT) == 0 {
            return None;
        }
        r.current
            .borrow()
            .as_ref()
            .map(|evaluation| evaluation.stamp)
    });
    let Some(stamp) = stamp else {
        return f();
    };
    NOTED_ONCE.with(|noted| *noted.borrow_mut() = Some((stamp, Vec::new())));
    let _scope = Scope;
    f()
}

/// Runs `f` with its writes recorded as moves, not outputs. For an index
/// re-filing facts other derivations produced, when the index keeps that
/// placement consistent itself whatever the order of writes: the moved facts'
/// readers are re-checked, but the current derivation does not become one of
/// their producers.
pub fn rehoming<T>(f: impl FnOnce() -> T) -> T {
    RECORDER.with(|r| r.rehoming.set(r.rehoming.get() + 1));
    let _depth = OnDrop(|| RECORDER.with(|r| r.rehoming.set(r.rehoming.get() - 1)));
    f()
}

/// Lends `table` to this thread: evaluations begun until [`take_keys`]
/// intern their reads as they make them.
pub fn lend_keys(table: KeyTable) {
    RECORDER.with(|r| {
        r.set_keys(Some(table));
    });
}

/// Takes back the table [`lend_keys`] lent.
pub fn take_keys() -> KeyTable {
    RECORDER
        .with(|r| r.set_keys(None))
        .expect("take_keys without lend_keys")
}

/// Drops a lent table left behind by an evaluation that unwound, so later
/// evaluations on this thread do not intern into it.
pub fn forget_lent_keys() {
    RECORDER.with(|r| {
        r.set_keys(None);
    });
}

/// An evaluation [`begin`] or [`resume`] started on this thread. Dropped while
/// the evaluation unwinds before it ends, it discards the evaluation and
/// whatever began inside it, and the evaluation it suspended records again:
/// the thread records as it did before it began.
#[must_use = "held until the evaluation ends, so an unwind restores the thread's recording"]
pub struct Recording {
    stamp: u64,
    /// How many evaluations were suspended when it started.
    suspended: usize,
    /// Whether it suspended one that was recording.
    suspends: bool,
}

impl Drop for Recording {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            return;
        }
        let started = |evaluation: &Evaluation| evaluation.stamp == self.stamp;
        let live = RECORDER.with(|r| r.current.borrow().as_deref().is_some_and(started))
            || SUSPENDED.with(|suspended| {
                suspended
                    .borrow()
                    .get(self.suspended..)
                    .is_some_and(|above| above.iter().any(|evaluation| started(evaluation)))
            });
        if !live {
            return;
        }
        let above = SUSPENDED.with(|suspended| suspended.borrow_mut().split_off(self.suspended));
        let previous = self.suspends.then(|| above.into_iter().next()).flatten();
        let discarded = RECORDER.with(|r| r.set_current(previous));
        drop(discarded);
    }
}

/// Starts recording the evaluation of `id` on this thread.
pub fn begin(id: DerivationId) -> Recording {
    let mut evaluation = SPARE
        .with(|spare| spare.borrow_mut().take())
        .unwrap_or_default();
    evaluation.id = id;
    evaluation.stamp = next_stamp();
    start(evaluation)
}

/// The most entries a kept buffer may have room for: emptying one costs its
/// room, which a rare large evaluation must not make every later one pay.
const SPARE_ROOM: usize = 1 << 12;

impl Default for Evaluation {
    /// An evaluation to [`begin`].
    fn default() -> Self {
        Self {
            id: DerivationId::workspace(DerivationKind::Source),
            log: Vec::new(),
            read: Vec::new(),
            frames: Vec::new(),
            unkeyed: Vec::new(),
            checks: FxHashSet::default(),
            log_handle: std::sync::Arc::default(),
            stamp: 0,
            reads: FxHashSet::default(),
            viewed: None,
            named_reads: hashbrown::HashTable::new(),
            read_identities: rustc_hash::FxHashMap::default(),
            seen_slots: hashbrown::HashTable::new(),
            outputs: Vec::new(),
            moved: FxHashSet::default(),
            staged: rustc_hash::FxHashMap::default(),
            shared: None,
            guesses: None,
        }
    }
}

impl Evaluation {
    /// Takes what the evaluation recorded, leaving the lookups it needed only
    /// while it did.
    fn take_recorded(&mut self) -> Self {
        Self {
            id: self.id,
            log: std::mem::take(&mut self.log),
            read: std::mem::take(&mut self.read),
            frames: Vec::new(),
            unkeyed: Vec::new(),
            checks: std::mem::take(&mut self.checks),
            log_handle: std::mem::take(&mut self.log_handle),
            stamp: self.stamp,
            reads: std::mem::take(&mut self.reads),
            viewed: self.viewed.take(),
            named_reads: hashbrown::HashTable::new(),
            read_identities: rustc_hash::FxHashMap::default(),
            seen_slots: hashbrown::HashTable::new(),
            outputs: std::mem::take(&mut self.outputs),
            moved: std::mem::take(&mut self.moved),
            staged: std::mem::take(&mut self.staged),
            shared: self.shared.take(),
            guesses: self.guesses.take(),
        }
    }

    /// Keeps the evaluation, emptied, for the next one on this thread to
    /// record in; beside one kept already, only the roomier of each buffer.
    fn park(mut self: Box<Self>) {
        self.settle();
        SPARE.with(|kept| {
            let mut kept = kept.borrow_mut();
            match kept.as_mut() {
                Some(kept) => kept.absorb(&mut self),
                None => *kept = Some(self),
            }
        });
    }

    /// Empties every buffer, dropping the ones that outgrew [`SPARE_ROOM`].
    fn settle(&mut self) {
        macro_rules! settle {
            ($($field:ident),*) => {$(
                if self.$field.capacity() > SPARE_ROOM {
                    self.$field = Default::default();
                }
                self.$field.clear();
            )*};
        }
        settle!(
            read_identities,
            named_reads,
            seen_slots,
            frames,
            unkeyed,
            checks,
            log,
            read,
            reads,
            outputs,
            moved,
            staged
        );
        if !frames::LogHandle::try_reset(&mut self.log_handle) {
            self.log_handle = Default::default();
        }
        self.shared = None;
        self.viewed = None;
        self.guesses = None;
    }

    /// Takes each buffer of `other` that is the roomier.
    fn absorb(&mut self, other: &mut Self) {
        macro_rules! absorb {
            ($($field:ident),*) => {$(
                if other.$field.capacity() > self.$field.capacity() {
                    std::mem::swap(&mut self.$field, &mut other.$field);
                }
            )*};
        }
        absorb!(
            read_identities,
            named_reads,
            seen_slots,
            frames,
            unkeyed,
            checks,
            log,
            read,
            reads,
            outputs,
            moved,
            staged
        );
    }
}

/// Makes `evaluation` the one recording on this thread. One already recording
/// is suspended until `evaluation` ends: a thread waiting in the pool runs
/// other work, which may record its own evaluation.
fn start(mut evaluation: Box<Evaluation>) -> Recording {
    let stamp = evaluation.stamp;
    let suspended = SUSPENDED.with(|suspended| suspended.borrow().len());
    let previous = RECORDER.with(|r| {
        let previous = r.set_current(None);
        evaluation.shared = previous
            .as_ref()
            .filter(|_| (r.flags.get() & FLAG_KEYS) != 0)
            .map(|previous| SharedTable {
                since: previous
                    .shared
                    .as_ref()
                    .map_or(previous.stamp, |shared| shared.since),
                overwritten: Vec::new(),
            });
        r.set_current(Some(evaluation));
        previous
    });
    let suspends = previous.is_some();
    if let Some(previous) = previous {
        SUSPENDED.with(|suspended| suspended.borrow_mut().push(previous));
    }
    Recording {
        stamp,
        suspended,
        suspends,
    }
}

/// Runs `f` as the evaluation of `id`, nested in whatever this thread is
/// recording, and returns what it read, as keys. Its reads are its own: the
/// suspended evaluation's key table, view and untracked or re-homing regions
/// do not apply to it, so what it read can be filed whatever it ran inside.
pub fn detached<T>(id: DerivationId, f: impl FnOnce() -> T) -> (T, Vec<HashedKey>) {
    let saved = transport::SavedRecording::take();
    let _recording = begin(id);
    let result = f();
    let evaluation = end();
    drop(saved);
    (result, evaluation.into_read_keys())
}

/// Continues recording an evaluation that [`end`] handed back, for a
/// derivation evaluated in stages.
pub fn resume(mut evaluation: Evaluation) -> Recording {
    // Slots other evaluations logged since it began would read as logged by
    // it.
    evaluation.stamp = next_stamp();
    // Identities noted without this thread's key table name no slot in it.
    evaluation.read_identities.clear();
    evaluation.named_reads.clear();
    evaluation.seen_slots.clear();
    start(Box::new(evaluation))
}

/// Stops recording and hands back what the evaluation read and wrote.
pub fn suspend() -> Evaluation {
    *take_current()
}

/// Takes the evaluation recording on this thread off it, and has the one it
/// suspended record again.
fn take_current() -> Box<Evaluation> {
    RECORDER.with(|r| {
        let mut evaluation = r
            .set_current(None)
            .expect("derivation::suspend without begin");
        if let Some(shared) = evaluation.shared.take()
            && let Some(table) = r.keys.borrow_mut().as_mut()
        {
            for (slot, stamp) in shared.overwritten.into_iter().rev() {
                table.restore_log_stamp(slot, stamp);
            }
        }
        let next = SUSPENDED.with(|suspended| suspended.borrow_mut().pop());
        r.set_current(next);
        evaluation
    })
}

pub fn end() -> Evaluation {
    let mut evaluation = take_current();
    if std::sync::Arc::strong_count(&evaluation.log_handle) > 1 {
        evaluation.log_handle.freeze(&evaluation.log);
    }
    let recorded = evaluation.take_recorded();
    evaluation.park();
    recorded
}

/// [`end`] with the log left unfrozen: a task's evaluation logs entries of
/// its own until the barrier canonicalises them.
pub(super) fn end_unfrozen() -> Box<Evaluation> {
    take_current()
}

/// Whether a key table is lent to this thread.
#[cfg(test)]
pub fn keys_lent() -> bool {
    RECORDER.with(|r| (r.flags.get() & FLAG_KEYS) != 0)
}

/// Whether an evaluation is recording on this thread. Callers building a
/// costly key check this first.
#[inline]
pub fn recording() -> bool {
    RECORDER.with(|r| (r.flags.get() & (FLAG_CURRENT | FLAG_CAPTURED)) != 0)
}

/// Records a read of `key` by the current evaluation.
#[inline]
pub fn note_read(key: impl FnOnce() -> FactKey) {
    RECORDER.with(|r| {
        if r.untracked.get() > 0 || (r.flags.get() & FLAG_CURRENT) == 0 {
            return;
        }
        if let Some(evaluation) = r.current.borrow_mut().as_mut() {
            r.noted_reads.set(r.noted_reads.get() + 1);
            record_read_in(r, evaluation, HashedKey::new(key()));
        }
    });
}

/// Records reads of `keys`, made elsewhere for the evaluation recording on
/// this thread, as that evaluation's own.
pub fn note_reads(keys: impl IntoIterator<Item = HashedKey>) {
    RECORDER.with(|r| {
        if r.untracked.get() > 0 || (r.flags.get() & FLAG_CURRENT) == 0 {
            return;
        }
        if let Some(evaluation) = r.current.borrow_mut().as_mut() {
            for key in keys {
                r.noted_reads.set(r.noted_reads.get() + 1);
                record_read_in(r, evaluation, key);
            }
        }
    });
}

/// Orders every evaluation, frame and write on every thread: a key table keeps
/// the stamps its slots were logged and written at from one re-analysis to the
/// next, and the next may run on another thread.
static STAMP: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn next_stamp() -> u64 {
    STAMP.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1
}

fn latest_stamp() -> u64 {
    STAMP.load(std::sync::atomic::Ordering::Relaxed)
}

impl Evaluation {
    /// The stamp of the innermost open frame, or of the evaluation.
    fn frame_stamp(&self) -> u64 {
        self.frames.last().map_or(self.stamp, |frame| frame.stamp)
    }

    /// Where the reads of the innermost open frame begin in the log.
    fn frame_start(&self) -> u32 {
        self.frames.last().map_or(0, |frame| frame.start)
    }

    /// Logs a read made while viewing a graph: a slot of it, or what
    /// [`parts::PartLog::log_key`] gave for a key without one.
    fn log_viewed(&mut self, read: KeyIdx) {
        let start = self.frame_start();
        if let Some(viewed) = &mut self.viewed {
            viewed.log(read, start);
        }
    }

    fn log_slot(&mut self, table: &mut KeyTable, slot: KeyIdx) {
        let overwritten = self.shared.as_ref().map(|_| table.log_stamp(slot));
        let (first, is_query) = table.log(slot, self.frame_stamp(), self.stamp);
        if let (Some(shared), Some(stamp), Some(_)) = (&mut self.shared, overwritten, first) {
            shared.overwritten.push((slot, stamp));
        }
        if is_query && let Some(frame) = self.frames.last_mut() {
            frame.has_query = true;
        }
        if let Some(first) = first {
            self.log.push(slot);
            if first {
                self.read.push(slot);
            }
        }
    }
}

/// Records a read of `key`, interned if a key table is lent, else as its
/// slot in the viewed graph if it has one. Returns its slot in the lent table.
fn record_read_in(r: &RecordingTls, evaluation: &mut Evaluation, key: HashedKey) -> Option<KeyIdx> {
    let flags = r.flags.get();
    if (flags & FLAG_WORKER) != 0
        && let Some(worker) = r.worker.borrow_mut().as_mut()
    {
        return Some(worker.record(evaluation, key));
    }
    if (flags & FLAG_KEYS) != 0
        && let Some(table) = r.keys.borrow_mut().as_mut()
    {
        // A slot the evaluation interned stays live while it records, so
        // its key hash names it again without probing the table's index.
        let seen = evaluation
            .seen_slots
            .find(key.hash, |entry| table.live_key(entry.1) == Some(key.key()))
            .map(|entry| entry.1);
        let slot = match seen {
            Some(slot) => slot,
            None => {
                let hash = key.hash;
                let slot = table.intern_read(key, evaluation.stamp);
                evaluation
                    .seen_slots
                    .insert_unique(hash, (hash, slot), |entry| entry.0);
                slot
            }
        };
        evaluation.log_slot(table, slot);
        if table.taints(slot) {
            frames::taint_evaluation(evaluation);
        }
        return Some(slot);
    }
    if (flags & FLAG_VIEW) != 0 {
        let start = evaluation.frame_start();
        if let Some(viewed) = &mut evaluation.viewed {
            let view = r.view.borrow();
            let slot = view.as_deref().and_then(|graph| graph.find_slot(&key));
            return Some(viewed.log_key(slot, key, start));
        }
    }
    evaluation.reads.insert(key);
    None
}

fn log_recorded_in(r: &RecordingTls, evaluation: &mut Evaluation, slot: KeyIdx) {
    if slot == KeyIdx::MAX {
        return;
    }
    let flags = r.flags.get();
    if (flags & FLAG_WORKER) != 0
        && let Some(worker) = r.worker.borrow_mut().as_mut()
    {
        worker.log(evaluation, slot);
        return;
    }
    if (flags & FLAG_KEYS) != 0
        && let Some(table) = r.keys.borrow_mut().as_mut()
    {
        evaluation.log_slot(table, slot);
        if table.taints(slot) {
            frames::taint_evaluation(evaluation);
        }
        return;
    }
    if (flags & FLAG_VIEW) != 0 {
        evaluation.log_viewed(slot);
    }
}

/// Records a read of `key`, which `identity` names exactly: a repeat within
/// the evaluation, or the task running it, is one small-set probe instead of
/// building and hashing the key. The identity must be unique to the key for as
/// long as the recorded key lives.
#[inline]
fn note_read_by(identity: (u8, u128), key: impl FnOnce() -> FactKey) {
    with_reader(|r, evaluation| record_read_by(r, evaluation, identity, key));
}

/// Runs `f` on the evaluation recording on this thread, where its reads are
/// tracked.
#[inline]
fn with_reader(f: impl FnOnce(&RecordingTls, &mut Evaluation)) {
    RECORDER.with(|r| {
        if r.untracked.get() > 0 || (r.flags.get() & FLAG_CURRENT) == 0 {
            return;
        }
        if let Some(evaluation) = r.current.borrow_mut().as_mut() {
            f(r, evaluation);
        }
    });
}

/// [`note_read_by`] by `evaluation`.
fn record_read_by(
    r: &RecordingTls,
    evaluation: &mut Evaluation,
    identity: (u8, u128),
    key: impl FnOnce() -> FactKey,
) {
    r.noted_reads.set(r.noted_reads.get() + 1);
    if (r.flags.get() & FLAG_WORKER) != 0
        && let Some(worker) = r.worker.borrow_mut().as_mut()
    {
        worker.record_identity(evaluation, identity, key);
        return;
    }
    match evaluation.read_identities.get(&identity).copied() {
        Some(slot) => log_recorded_in(r, evaluation, slot),
        None => {
            let slot = record_read_in(r, evaluation, HashedKey::new(key())).unwrap_or(KeyIdx::MAX);
            evaluation.read_identities.insert(identity, slot);
        }
    }
}

/// A read [`note_named_read`] recorded: the owner identity and name that
/// name the key, and its slot ([`KeyIdx::MAX`]: none, no table lent).
#[derive(Debug)]
struct NamedRead {
    tag: u8,
    owner: u128,
    name: Option<SmolStr>,
    slot: KeyIdx,
}

impl NamedRead {
    fn new(tag: u8, owner: u128, name: Option<&str>, slot: KeyIdx) -> Self {
        Self {
            tag,
            owner,
            name: name.map(SmolStr::new),
            slot,
        }
    }

    fn names(&self, tag: u8, owner: u128, name: Option<&str>) -> bool {
        self.tag == tag && self.owner == owner && self.name.as_deref() == name
    }

    fn hash(&self) -> u64 {
        named_read_hash(self.tag, self.owner, self.name.as_deref())
    }
}

fn named_read_hash(tag: u8, owner: u128, name: Option<&str>) -> u64 {
    use std::hash::BuildHasher;
    rustc_hash::FxBuildHasher.hash_one((tag, owner, name))
}

/// Records a read of the key `key` builds, which the owner identity `owner`
/// and `name` name exactly under `tag`: a repeat within the evaluation, or the
/// task running it, is one probe of a small table, without building the key or
/// its name.
fn note_named_read(tag: u8, owner: u128, name: Option<&str>, key: impl FnOnce() -> FactKey) {
    RECORDER.with(|r| {
        if r.untracked.get() > 0 || (r.flags.get() & FLAG_CURRENT) == 0 {
            return;
        }
        let mut current = r.current.borrow_mut();
        let Some(evaluation) = current.as_mut() else {
            return;
        };
        r.noted_reads.set(r.noted_reads.get() + 1);
        if (r.flags.get() & FLAG_WORKER) != 0
            && let Some(worker) = r.worker.borrow_mut().as_mut()
        {
            worker.record_named(evaluation, (tag, owner, name), key);
            return;
        }
        let hash = named_read_hash(tag, owner, name);
        let found = evaluation
            .named_reads
            .find(hash, |read| read.names(tag, owner, name))
            .map(|read| read.slot);
        match found {
            Some(slot) => log_recorded_in(r, evaluation, slot),
            None => {
                let slot =
                    record_read_in(r, evaluation, HashedKey::new(key())).unwrap_or(KeyIdx::MAX);
                let read = NamedRead::new(tag, owner, name, slot);
                evaluation
                    .named_reads
                    .insert_unique(hash, read, NamedRead::hash);
            }
        }
    });
}

/// A member or dynamic-field owner's identity for [`note_named_read`]:
/// interned ids by address, table literals by position, each variant tagged.
fn owner_identity(kind: u128, address_or_site: u128) -> u128 {
    kind << 120 | address_or_site
}

fn site_identity(site: &InFiled<TextRange>) -> u128 {
    u128::from(site.file_id.id) << 64
        | u128::from(u32::from(site.value.start())) << 32
        | u128::from(u32::from(site.value.end()))
}

#[inline]
fn member_owner_identity(owner: &LuaMemberOwner) -> u128 {
    match owner {
        LuaMemberOwner::Type(id) => owner_identity(1, u128::from(id.interned_address())),
        LuaMemberOwner::GlobalPath(path) => owner_identity(2, u128::from(path.interned_address())),
        LuaMemberOwner::Element(site) => owner_identity(3, site_identity(site)),
        LuaMemberOwner::LocalUnresolve => owner_identity(4, 0),
    }
}

#[inline]
fn dynamic_field_owner_identity(owner: &DynamicFieldOwner) -> u128 {
    match owner {
        DynamicFieldOwner::Type(id) => owner_identity(1, u128::from(id.interned_address())),
        DynamicFieldOwner::GlobalPath(path) => {
            owner_identity(2, u128::from(path.interned_address()))
        }
        DynamicFieldOwner::Table(site) => owner_identity(3, site_identity(site)),
    }
}

#[inline]
fn member_key_matches_name(key: &LuaMemberKey, name: Option<&str>) -> bool {
    match (key, name) {
        (LuaMemberKey::Name(k), Some(n)) => k.as_str() == n,
        (LuaMemberKey::None, None) => true,
        _ => false,
    }
}

impl FactKey {
    /// Whether `self` is the exact fact named by `(tag, identity)` in
    /// [`note_read_by`]. Because `self` is live in `KeyTable`, interned
    /// addresses cannot collide with any other live interned value.
    #[inline]
    pub(super) fn matches_identity(&self, tag: u8, identity: u128) -> bool {
        const FILE_GMOD_REALM: u8 = FileFact::GmodRealm as u8;
        const FILE_GMOD_INFER: u8 = FileFact::GmodInferFile as u8;
        const FILE_GMOD_HOOK_EMITS: u8 = FileFact::GmodHookEmits as u8;
        const FILE_MODULE_META: u8 = FileFact::ModuleMeta as u8;
        const FILE_REFERENCES: u8 = FileFact::References as u8;
        const FILE_FLOW_TREE: u8 = FileFact::FlowTree as u8;
        const FILE_DECL_TREE: u8 = FileFact::DeclTree as u8;
        const FILE_FUNC_SUMMARIES: u8 = FileFact::FunctionSummaries as u8;
        const FILE_PATH: u8 = FileFact::FilePath as u8;
        const FILE_LOADER_BINDINGS: u8 = FileFact::GmodLoaderBindings as u8;
        const FILE_CALL_TYPES: u8 = FileFact::CallTypes as u8;
        const T_TYPE_DECL: u8 = u8::MAX;
        const T_MEMBER_HOME: u8 = u8::MAX - 1;
        const T_DECL: u8 = u8::MAX - 2;
        const T_SPECIAL_CALL: u8 = u8::MAX - 3;
        const T_SIGNATURE: u8 = u8::MAX - 4;
        const T_TYPE_CACHE_DECL: u8 = u8::MAX - 5;
        const T_TYPE_CACHE_MEMBER: u8 = u8::MAX - 6;
        const T_TYPE_SUPER_EDGES: u8 = u8::MAX - 7;
        const T_TYPE_GENERIC_PARAMS: u8 = u8::MAX - 8;
        const T_GMOD_REALM_AT: u8 = u8::MAX - 9;
        const T_GMOD_MEMBER_REALM_AT: u8 = u8::MAX - 10;
        const T_TYPE_DECL_LOCATIONS: u8 = u8::MAX - 11;
        const T_SIGNATURE_DECL: u8 = u8::MAX - 12;
        const T_GMOD_REALM_INPUTS: u8 = u8::MAX - 13;
        const T_GLOBAL_PATH: u8 = u8::MAX - 14;
        const T_DEFINITION_SITE: u8 = u8::MAX - 15;
        const T_TYPE_CACHE_SYNTAX: u8 = u8::MAX - 16;
        const T_SIGNATURE_TRAITS: u8 = u8::MAX - 19;
        const T_MEMBER_OBJECT: u8 = u8::MAX - 20;
        const T_SIG_RETURNS_NEVER: u8 = u8::MAX - 21;
        const T_MEMBER_MARKS: u8 = u8::MAX - 22;
        const T_TYPE_DECL_FILES: u8 = u8::MAX - 23;
        const T_TYPE_SUPER_TYPES: u8 = u8::MAX - 24;
        const T_TYPE_SUPER_REALMS: u8 = u8::MAX - 25;
        const T_SIGNATURE_CALL: u8 = u8::MAX - 27;

        match (tag, self) {
            (FILE_GMOD_REALM, Self::GmodRealm(f))
            | (FILE_GMOD_INFER, Self::GmodInferFile(f))
            | (FILE_GMOD_HOOK_EMITS, Self::GmodHookEmits(f))
            | (FILE_MODULE_META, Self::ModuleMeta(f))
            | (FILE_REFERENCES, Self::References(f))
            | (FILE_FLOW_TREE, Self::FlowTree(f))
            | (FILE_DECL_TREE, Self::DeclTree(f))
            | (FILE_FUNC_SUMMARIES, Self::FunctionSummaries(f))
            | (FILE_PATH, Self::FilePath(f))
            | (FILE_LOADER_BINDINGS, Self::GmodLoaderBindings(f))
            | (FILE_CALL_TYPES, Self::CallTypes(f))
            | (T_GMOD_REALM_INPUTS, Self::GmodRealmInputs(f)) => u128::from(f.id) == identity,
            (T_TYPE_DECL, Self::TypeDecl(id))
            | (T_TYPE_DECL_LOCATIONS, Self::TypeDeclLocations(id))
            | (T_TYPE_DECL_FILES, Self::TypeDeclFiles(id))
            | (T_TYPE_SUPER_EDGES, Self::TypeSuperEdges(id))
            | (T_TYPE_SUPER_TYPES, Self::TypeSuperTypes(id))
            | (T_TYPE_GENERIC_PARAMS, Self::TypeGenericParams(id)) => {
                u128::from(id.interned_address()) == identity
            }
            (T_TYPE_SUPER_REALMS, Self::TypeSuperRealms(id, f)) => {
                (u128::from(id.interned_address()) << 32 | u128::from(f.id)) == identity
            }
            (T_GLOBAL_PATH, Self::GlobalPath(path)) => {
                u128::from(path.interned_address()) == identity
            }
            (T_DEFINITION_SITE, Self::DefinitionSite(site)) => site_identity(site) == identity,
            (T_MEMBER_HOME, Self::MemberHome(m))
            | (T_MEMBER_MARKS, Self::MemberMarks(m))
            | (T_MEMBER_OBJECT, Self::MemberObject(m))
            | (T_TYPE_CACHE_MEMBER, Self::TypeCacheMember(m)) => {
                let id = m.to_id();
                id.get_slot() == 0 && member_identity(&id) == identity
            }
            (T_DECL, Self::Decl(id)) | (T_TYPE_CACHE_DECL, Self::TypeCacheDecl(id)) => {
                file_position(id.file_id, id.position) == identity
            }
            (T_SPECIAL_CALL, Self::SpecialCall(f, pos))
            | (T_GMOD_REALM_AT, Self::GmodRealmAt(f, pos))
            | (T_GMOD_MEMBER_REALM_AT, Self::GmodMemberRealmAt(f, pos)) => {
                file_position(*f, *pos) == identity
            }
            (T_SIGNATURE, Self::Signature(id))
            | (T_SIGNATURE_DECL, Self::SignatureDecl(id))
            | (T_SIG_RETURNS_NEVER, Self::SignatureReturnsNever(id))
            | (T_SIGNATURE_TRAITS, Self::SignatureTraits(id))
            | (T_SIGNATURE_CALL, Self::SignatureCall(id)) => {
                file_position(id.get_file_id(), id.get_position()) == identity
            }
            (T_TYPE_CACHE_SYNTAX, Self::TypeCacheSyntax(s)) => {
                let id = s.to_in_filed();
                let range = id.value.get_range();
                let syn_id = u128::from(id.file_id.id) << 80
                    | u128::from(id.value.get_kind() as u16) << 64
                    | u128::from(u32::from(range.start())) << 32
                    | u128::from(u32::from(range.end()));
                syn_id == identity
            }
            _ => false,
        }
    }

    /// Whether `self` is the exact fact named by `(tag, owner, name)` in
    /// [`note_named_read`].
    #[inline]
    pub(super) fn matches_named(&self, tag: u8, owner: u128, name: Option<&str>) -> bool {
        const T_MEMBER_SLOT: u8 = u8::MAX - 17;
        const T_DYNAMIC_FIELD: u8 = u8::MAX - 18;
        const T_MEMBER_SLOT_HISTORY: u8 = u8::MAX - 19;
        const T_INSTALLED_FIELD: u8 = u8::MAX - 26;
        match (tag, self) {
            (T_MEMBER_SLOT, Self::MemberSlot(b)) => {
                member_owner_identity(&b.0) == owner && member_key_matches_name(&b.1, name)
            }
            (T_MEMBER_SLOT_HISTORY, Self::MemberSlotHistory(b)) => {
                member_owner_identity(&b.0) == owner && member_key_matches_name(&b.1, name)
            }
            (T_DYNAMIC_FIELD, Self::DynamicField(b)) => {
                dynamic_field_owner_identity(&b.0) == owner && b.1.as_deref() == name
            }
            (T_INSTALLED_FIELD, Self::InstalledField(b)) => {
                dynamic_field_owner_identity(&b.0) == owner && Some(b.1.as_str()) == name
            }
            _ => false,
        }
    }
}

/// Records a read of the members of `owner` under `key`.
pub fn note_member_slot_read(owner: &LuaMemberOwner, key: &LuaMemberKey) {
    let name = match key {
        LuaMemberKey::Name(name) => Some(name.as_str()),
        LuaMemberKey::None => None,
        LuaMemberKey::Integer(_) | LuaMemberKey::ExprType(_) => {
            note_read(|| FactKey::member_slot(owner.clone(), key.clone()));
            return;
        }
    };
    let owner_id = match owner {
        LuaMemberOwner::Type(id) => owner_identity(1, u128::from(id.interned_address())),
        LuaMemberOwner::GlobalPath(path) => owner_identity(2, u128::from(path.interned_address())),
        LuaMemberOwner::Element(site) => owner_identity(3, site_identity(site)),
        LuaMemberOwner::LocalUnresolve => owner_identity(4, 0),
    };
    note_named_read(u8::MAX - 17, owner_id, name, || {
        FactKey::member_slot(owner.clone(), key.clone())
    });
}

pub fn note_member_slot_history_read(owner: &LuaMemberOwner, key: &LuaMemberKey) {
    let name = match key {
        LuaMemberKey::Name(name) => Some(name.as_str()),
        LuaMemberKey::None => None,
        LuaMemberKey::Integer(_) | LuaMemberKey::ExprType(_) => {
            note_read(|| FactKey::member_slot_history(owner.clone(), key.clone()));
            return;
        }
    };
    let owner_id = match owner {
        LuaMemberOwner::Type(id) => owner_identity(1, u128::from(id.interned_address())),
        LuaMemberOwner::GlobalPath(path) => owner_identity(2, u128::from(path.interned_address())),
        LuaMemberOwner::Element(site) => owner_identity(3, site_identity(site)),
        LuaMemberOwner::LocalUnresolve => owner_identity(4, 0),
    };
    note_named_read(u8::MAX - 19, owner_id, name, || {
        FactKey::member_slot_history(owner.clone(), key.clone())
    });
}

/// Records a read of `owner`'s dynamic field `name` (`None`: its named
/// fields as a whole).
pub fn note_dynamic_field_read(owner: &DynamicFieldOwner, name: Option<&str>) {
    let owner_id = match owner {
        DynamicFieldOwner::Type(id) => owner_identity(1, u128::from(id.interned_address())),
        DynamicFieldOwner::GlobalPath(path) => {
            owner_identity(2, u128::from(path.interned_address()))
        }
        DynamicFieldOwner::Table(site) => owner_identity(3, site_identity(site)),
    };
    note_named_read(u8::MAX - 18, owner_id, name, || {
        FactKey::dynamic_field(owner.clone(), name.map(FactName::new))
    });
}

/// Records a read of the installed registry bindings of `owner`'s named
/// slot, alone.
pub fn note_installed_field_read(owner: &DynamicFieldOwner, name: &str) {
    let owner_id = match owner {
        DynamicFieldOwner::Type(id) => owner_identity(1, u128::from(id.interned_address())),
        DynamicFieldOwner::GlobalPath(path) => {
            owner_identity(2, u128::from(path.interned_address()))
        }
        DynamicFieldOwner::Table(site) => owner_identity(3, site_identity(site)),
    };
    note_named_read(u8::MAX - 26, owner_id, Some(name), || {
        FactKey::installed_field(owner.clone(), FactName::new(name))
    });
}

/// A per-file fact read often enough to be worth [`note_read_by`].
#[derive(Debug, Clone, Copy)]
pub enum FileFact {
    GmodRealm,
    GmodInferFile,
    GmodHookEmits,
    ModuleMeta,
    References,
    FlowTree,
    DeclTree,
    FunctionSummaries,
    FilePath,
    GmodLoaderBindings,
    CallTypes,
}

impl FileFact {
    /// Whether the file's own derivations read the fact without a record; see
    /// [`FactKey::is_file_source`].
    fn is_file_source(self) -> bool {
        matches!(
            self,
            Self::ModuleMeta | Self::References | Self::FlowTree | Self::DeclTree
        )
    }
}

/// Whether the evaluation recording on this thread belongs to `file_id`. What
/// that file's source layer alone writes is then not a read: a change of it
/// replaces the file's derivations.
pub(crate) fn evaluates_file(file_id: FileId) -> bool {
    current().is_some_and(|id| id.file_id == file_id)
}

/// Records a read of `file_id`'s `fact`.
pub fn note_file_fact_read(fact: FileFact, file_id: FileId) {
    with_reader(|r, evaluation| {
        if !fact.is_file_source() || evaluation.id.file_id != file_id {
            record_file_fact_read(r, evaluation, fact, file_id);
        }
    });
}

fn record_file_fact_read(
    r: &RecordingTls,
    evaluation: &mut Evaluation,
    fact: FileFact,
    file_id: FileId,
) {
    let identity = (fact as u8, u128::from(file_id.id));
    record_read_by(r, evaluation, identity, || match fact {
        FileFact::GmodRealm => FactKey::GmodRealm(file_id),
        FileFact::GmodInferFile => FactKey::GmodInferFile(file_id),
        FileFact::GmodHookEmits => FactKey::GmodHookEmits(file_id),
        FileFact::ModuleMeta => FactKey::ModuleMeta(file_id),
        FileFact::References => FactKey::References(file_id),
        FileFact::FlowTree => FactKey::FlowTree(file_id),
        FileFact::DeclTree => FactKey::DeclTree(file_id),
        FileFact::FunctionSummaries => FactKey::FunctionSummaries(file_id),
        FileFact::FilePath => FactKey::FilePath(file_id),
        FileFact::GmodLoaderBindings => FactKey::GmodLoaderBindings(file_id),
        FileFact::CallTypes => FactKey::CallTypes(file_id),
    });
}

/// Records a read of `file_id`'s path, its own file's included: a move keeps
/// a file's derivations, and re-runs those that read where it is.
pub fn note_file_path_read(file_id: FileId) {
    note_file_fact_read(FileFact::FilePath, file_id);
}

/// Records a read of the global path `path`; see [`note_type_decl_read`].
pub fn note_global_path_read(path: &GlobalId) {
    note_read_by((u8::MAX - 14, u128::from(path.interned_address())), || {
        FactKey::GlobalPath(path.clone())
    });
}

/// Records a read of the owner the table literal `site` initialises.
pub fn note_definition_site_read(site: &InFiled<TextRange>) {
    note_read_by((u8::MAX - 15, site_identity(site)), || {
        FactKey::DefinitionSite(site.clone())
    });
}

/// Records a read of the type declaration `decl_id`. Interned ids compare by
/// address, which the recorded key keeps alive for the evaluation.
pub fn note_type_decl_read(decl_id: &LuaTypeDeclId) {
    note_read_by((u8::MAX, u128::from(decl_id.interned_address())), || {
        FactKey::TypeDecl(decl_id.clone())
    });
}

/// Records a read of where `decl_id` is declared.
pub fn note_type_decl_locations_read(decl_id: &LuaTypeDeclId) {
    note_read_by(
        (u8::MAX - 11, u128::from(decl_id.interned_address())),
        || FactKey::TypeDeclLocations(decl_id.clone()),
    );
}

/// Records a read of the files `decl_id` is declared in and the flags each
/// location carries.
pub fn note_type_decl_files_read(decl_id: &LuaTypeDeclId) {
    note_read_by(
        (u8::MAX - 23, u128::from(decl_id.interned_address())),
        || FactKey::TypeDeclFiles(decl_id.clone()),
    );
}

/// Records a read of `decl_id`'s super edges as the file and type of each.
pub fn note_type_super_edges_read(decl_id: &LuaTypeDeclId) {
    note_read_by(
        (u8::MAX - 7, u128::from(decl_id.interned_address())),
        || FactKey::TypeSuperEdges(decl_id.clone()),
    );
}

/// Records a read of the gmod realm at each of `decl_id`'s super edges in
/// `file_id`.
pub fn note_type_super_realms_read(decl_id: &LuaTypeDeclId, file_id: FileId) {
    note_read_by(
        (
            u8::MAX - 25,
            u128::from(decl_id.interned_address()) << 32 | u128::from(file_id.id),
        ),
        || FactKey::TypeSuperRealms(decl_id.clone(), file_id),
    );
}

/// Records a read of `decl_id`'s distinct supertypes in order.
pub fn note_type_super_types_read(decl_id: &LuaTypeDeclId) {
    note_read_by(
        (u8::MAX - 24, u128::from(decl_id.interned_address())),
        || FactKey::TypeSuperTypes(decl_id.clone()),
    );
}

/// Records a read of `decl_id`'s generic parameters.
pub fn note_type_generic_params_read(decl_id: &LuaTypeDeclId) {
    note_read_by(
        (u8::MAX - 8, u128::from(decl_id.interned_address())),
        || FactKey::TypeGenericParams(decl_id.clone()),
    );
}

/// An exact identity for a position in a file.
fn file_position(file_id: FileId, position: TextSize) -> u128 {
    u128::from(file_id.id) << 32 | u128::from(u32::from(position))
}

/// Records a read of the realm at `offset` in `file_id`.
pub fn note_realm_at_read(file_id: FileId, offset: TextSize) {
    with_reader(|r, evaluation| {
        // A derivation's own file's realm moves as a whole for it: an edit of
        // the file replaces its derivations, and the load graph moves every
        // offset.
        if evaluation.id.file_id == file_id {
            record_file_fact_read(r, evaluation, FileFact::GmodRealm, file_id);
            return;
        }
        let identity = (u8::MAX - 9, file_position(file_id, offset));
        record_read_by(r, evaluation, identity, || {
            FactKey::GmodRealmAt(file_id, offset)
        });
    });
}

/// Records a read of `file_id`'s own realm evidence.
pub fn note_realm_inputs_read(file_id: FileId) {
    note_read_by((u8::MAX - 13, u128::from(file_id.id)), || {
        FactKey::GmodRealmInputs(file_id)
    });
}

/// Records a read of the `---@realm` annotation covering `offset` in
/// `file_id`.
pub fn note_member_realm_at_read(file_id: FileId, offset: TextSize) {
    with_reader(|r, evaluation| {
        if evaluation.id.file_id != file_id {
            let identity = (u8::MAX - 10, file_position(file_id, offset));
            record_read_by(r, evaluation, identity, || {
                FactKey::GmodMemberRealmAt(file_id, offset)
            });
        }
    });
}

/// An exact identity for the member a node declares, slot 0.
fn member_identity(id: &LuaMemberId) -> u128 {
    let syntax = id.get_syntax_id();
    let range = syntax.get_range();
    u128::from(id.file_id.id) << 80
        | u128::from(syntax.get_kind() as u16) << 64
        | u128::from(u32::from(range.start())) << 32
        | u128::from(u32::from(range.end()))
}

/// Records a read of the fact `key` names about the member `id`: deduplicated by
/// its exact identity for the member a node declares, and by the fact itself for
/// the further members one node makes in other slots, which share that identity.
fn note_member_read(kind: u8, id: &LuaMemberId, key: impl FnOnce() -> FactKey) {
    if id.get_slot() == 0 {
        note_read_by((kind, member_identity(id)), key);
    } else {
        note_read(key);
    }
}

/// Records a read of the current owner of the member `id`.
pub fn note_member_home_read(id: LuaMemberId) {
    note_member_read(u8::MAX - 1, &id, || FactKey::member_home(id));
}

/// Records a read of the path provenance, flags and function scope of the
/// member `id`.
pub fn note_member_marks_read(id: LuaMemberId) {
    note_member_read(u8::MAX - 22, &id, || FactKey::member_marks(id));
}

/// Records a read of the member object `id` alone: its key, feature and
/// global id, with what its docs and realm annotation tell inference.
pub fn note_member_object_read(id: LuaMemberId) {
    note_member_read(u8::MAX - 20, &id, || FactKey::member_object(id));
}

/// Records a read of the declaration object `id`.
pub fn note_decl_read(id: LuaDeclId) {
    note_read_by(
        (u8::MAX - 2, file_position(id.file_id, id.position)),
        || FactKey::Decl(id),
    );
}

/// Records a read of the special-call facts at `position` in `file_id`.
pub fn note_special_call_read(file_id: FileId, position: TextSize) {
    note_read_by((u8::MAX - 3, file_position(file_id, position)), || {
        FactKey::SpecialCall(file_id, position)
    });
}

/// Records a read of the signature `id` as declared.
pub fn note_signature_decl_read(id: LuaSignatureId) {
    note_read_by(
        (
            u8::MAX - 12,
            file_position(id.get_file_id(), id.get_position()),
        ),
        || FactKey::SignatureDecl(id),
    );
}

/// Records a read of whether the signature `id` returns `never`.
pub fn note_signature_returns_never_read(id: LuaSignatureId) {
    note_read_by(
        (
            u8::MAX - 21,
            file_position(id.get_file_id(), id.get_position()),
        ),
        || FactKey::SignatureReturnsNever(id),
    );
}

/// Records a read of the traits of the signature `id`.
pub fn note_signature_traits_read(id: LuaSignatureId) {
    note_read_by(
        (
            u8::MAX - 19,
            file_position(id.get_file_id(), id.get_position()),
        ),
        || FactKey::SignatureTraits(id),
    );
}

/// Records a read of what calling the signature `id` yields.
pub fn note_signature_call_read(id: LuaSignatureId) {
    note_read_by(
        (
            u8::MAX - 27,
            file_position(id.get_file_id(), id.get_position()),
        ),
        || FactKey::SignatureCall(id),
    );
}

/// Records a read of the signature object `id`.
pub fn note_signature_read(id: LuaSignatureId) {
    note_read_by(
        (
            u8::MAX - 4,
            file_position(id.get_file_id(), id.get_position()),
        ),
        || FactKey::Signature(id),
    );
}

#[derive(Debug, Default)]
pub(crate) struct FactRead(std::sync::atomic::AtomicU32);

impl Clone for FactRead {
    fn clone(&self) -> Self {
        Self(std::sync::atomic::AtomicU32::new(
            self.0.load(std::sync::atomic::Ordering::Relaxed),
        ))
    }
}

/// A read handle only caches where its key sits, so it never tells two
/// values apart.
impl PartialEq for FactRead {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl FactRead {
    pub(crate) fn recomputes(&self, owner: &LuaTypeOwner) -> bool {
        use std::sync::atomic::Ordering;
        RECORDER.with(|r| {
            let flags = r.flags.get();
            if (flags & (FLAG_WORKER | FLAG_KEYS)) == 0 {
                return false;
            }
            let target = FactKey::type_cache(owner);
            if (flags & FLAG_WORKER) != 0
                && let Some(worker) = r.worker.borrow().as_ref()
            {
                return worker.windowed(&HashedKey::new(target));
            }
            r.keys.borrow().as_ref().is_some_and(|table| {
                table
                    .matching_slot(self.0.load(Ordering::Relaxed), |fact| *fact == target)
                    .or_else(|| table.find(&HashedKey::new(target.clone())))
                    .is_some_and(|slot| table.windowed(slot))
            })
        })
    }

    pub(crate) fn note(
        &self,
        key: impl FnOnce() -> FactKey,
        matches: impl Fn(&FactKey) -> bool,
    ) -> bool {
        use std::sync::atomic::Ordering;
        RECORDER.with(|r| {
            if r.untracked.get() > 0 || (r.flags.get() & FLAG_CURRENT) == 0 {
                return true;
            }
            let mut current = r.current.borrow_mut();
            let Some(evaluation) = current.as_mut() else {
                return true;
            };
            let flags = r.flags.get();
            if (flags & FLAG_WORKER) != 0
                && let Some(worker) = r.worker.borrow_mut().as_mut()
            {
                let hint = self.0.load(Ordering::Relaxed);
                if let Some(global) = worker.graph().keys().matching_slot(hint, &matches) {
                    worker
                        .record_known(evaluation, global)
                        .expect("snapshot hint is live");
                } else {
                    let local = worker.record(evaluation, HashedKey::new(key()));
                    if let Some(global) = worker.snapshot_slot(local) {
                        self.0.store(global, Ordering::Relaxed);
                    }
                }
                r.noted_reads.set(r.noted_reads.get() + 1);
                return true;
            }
            if (flags & (FLAG_KEYS | FLAG_VIEW)) == 0 {
                return false;
            }
            r.noted_reads.set(r.noted_reads.get() + 1);
            let slot = self.0.load(Ordering::Relaxed);
            if (flags & FLAG_KEYS) != 0
                && let Some(table) = r.keys.borrow_mut().as_mut()
            {
                let slot = table.matching_slot(slot, &matches).unwrap_or_else(|| {
                    let slot = table.intern_read(HashedKey::new(key()), evaluation.stamp);
                    self.0.store(slot, Ordering::Relaxed);
                    slot
                });
                evaluation.log_slot(table, slot);
                if table.taints(slot) {
                    frames::taint_evaluation(evaluation);
                }
                return true;
            }
            let known = r
                .view
                .borrow()
                .as_ref()
                .and_then(|graph| graph.keys().matching_slot(slot, &matches));
            if let Some(slot) = known {
                evaluation.log_viewed(slot);
            } else if let Some(slot) = record_read_in(r, evaluation, HashedKey::new(key()))
                && !parts::is_absent(slot)
            {
                self.0.store(slot, Ordering::Relaxed);
            }
            true
        })
    }
}

/// Records a read of `owner`'s stored type.
pub fn note_type_cache_read(owner: &LuaTypeOwner) {
    match owner {
        LuaTypeOwner::Decl(id) => note_read_by(
            (u8::MAX - 5, file_position(id.file_id, id.position)),
            || FactKey::type_cache(owner),
        ),
        LuaTypeOwner::Member(id) => {
            note_member_read(u8::MAX - 6, id, || FactKey::type_cache(owner))
        }
        LuaTypeOwner::SyntaxId(id) => {
            let range = id.value.get_range();
            let identity = u128::from(id.file_id.id) << 80
                | u128::from(id.value.get_kind() as u16) << 64
                | u128::from(u32::from(range.start())) << 32
                | u128::from(u32::from(range.end()));
            note_read_by((u8::MAX - 16, identity), || FactKey::type_cache(owner));
        }
    }
}

/// How many reads evaluations on this thread noted, duplicates included,
/// since the last call.
pub fn take_noted_reads() -> u64 {
    RECORDER.with(|r| r.noted_reads.replace(0))
}

/// Records a read of the top-level statement `statement` of `file_id`. A
/// derivation's own file is not a read, as for [`note_file_read`].
pub fn note_syntax_read(file_id: FileId, statement: TextRange) {
    note_read_of_file(file_id, || {
        FactKey::Syntax(InFiled::new(file_id, statement))
    });
}

/// Records a read of `file_id`'s text. A derivation's own file is not a
/// read: its derivations are replaced whenever that text changes.
pub fn note_file_read(file_id: FileId) {
    note_read_of_file(file_id, || FactKey::FileText(file_id));
}

/// Records a read of the innermost function scope of `file_id` around
/// `position`. A derivation's own file is not a read, as for
/// [`note_file_read`].
pub fn note_function_scope_read(file_id: FileId, position: TextSize) {
    note_read_of_file(file_id, || {
        FactKey::FunctionScope(InFiled::new(file_id, position))
    });
}

fn note_read_of_file(file_id: FileId, key: impl FnOnce() -> FactKey) {
    RECORDER.with(|r| {
        if r.untracked.get() > 0 || (r.flags.get() & FLAG_CURRENT) == 0 {
            return;
        }
        if let Some(evaluation) = r.current.borrow_mut().as_mut()
            && evaluation.id.file_id != file_id
        {
            record_read_in(r, evaluation, HashedKey::new(key()));
        }
    });
}

/// Records that the current evaluation produced `key`.
pub fn note_write(key: impl FnOnce() -> FactKey) {
    if recording() {
        note_hashed_write(HashedKey::new(key()));
    }
}

/// [`note_write`] of each of `keys`.
pub(crate) fn note_hashed_writes(keys: Vec<HashedKey>) {
    for key in keys {
        note_hashed_write(key);
    }
}

fn note_hashed_write(key: HashedKey) {
    RECORDER.with(|r| {
        let flags = r.flags.get();
        if (flags & FLAG_CURRENT) != 0
            && let Some(evaluation) = r.current.borrow_mut().as_mut()
        {
            let rehoming = r.rehoming.get() > 0;
            let noted = !rehoming
                && NOTED_ONCE.with(|noted| {
                    noted.borrow().as_ref().is_some_and(|(stamp, at)| {
                        *stamp == evaluation.stamp
                            && at
                                .iter()
                                .any(|at| evaluation.outputs.get(*at) == Some(&key))
                    })
                });
            if noted {
                return;
            }
            let written = next_stamp();
            // Inference memoised during an evaluation read only keys the
            // evaluation recorded, so a write it did not read leaves it valid.
            let since = evaluation
                .shared
                .as_ref()
                .map_or(evaluation.stamp, |shared| shared.since);
            let read_here = if (flags & FLAG_WORKER) != 0
                && let Some(worker) = r.worker.borrow_mut().as_mut()
            {
                worker.note_write(&key, since, written)
            } else if (flags & FLAG_KEYS) != 0
                && let Some(table) = r.keys.borrow_mut().as_mut()
            {
                table.mark_written_logged(&key, since, written)
            } else {
                true
            };
            if read_here {
                r.write_generation.set(r.write_generation.get() + 1);
            }
            if rehoming {
                evaluation.moved.insert(key);
            } else {
                NOTED_ONCE.with(|noted| {
                    if let Some((stamp, at)) = noted.borrow_mut().as_mut()
                        && *stamp == evaluation.stamp
                    {
                        at.push(evaluation.outputs.len());
                    }
                });
                evaluation.outputs.push(key);
            }
        } else if (flags & FLAG_CAPTURED) != 0 {
            CAPTURED.with(|captured| {
                if let Some(captured) = captured.borrow_mut().as_mut() {
                    captured.insert(key);
                }
            });
        }
    });
}

/// Whether a write happening now belongs to the source layer: outside any
/// evaluation, or inside a file's [`DerivationKind::Source`] derivation.
/// Indexes keep a source write so a reset can restore it.
pub fn writes_source() -> bool {
    RECORDER.with(|r| {
        (r.flags.get() & FLAG_CURRENT) == 0
            || r.current
                .borrow()
                .as_ref()
                .is_none_or(|evaluation| evaluation.id.kind == DerivationKind::Source)
    })
}

/// Whether a write of a type `file_id` owns belongs to that file's local
/// fallbacks: the types it guesses for what its statements left untyped or
/// only as a base class, which readers see over what the statements left.
pub fn writes_fallback_of(file_id: FileId) -> bool {
    RECORDER.with(|r| {
        (r.flags.get() & FLAG_CURRENT) != 0
            && r.current.borrow().as_ref().is_some_and(|evaluation| {
                evaluation.id.kind == DerivationKind::LocalFallbacks
                    && evaluation.id.file_id == file_id
            })
    })
}

/// Whether the evaluation recording on this thread computes `key` again: it
/// produced it before, and the engine reset it for this run.
pub fn recomputes(key: FactKey) -> bool {
    RECORDER.with(|r| {
        let flags = r.flags.get();
        if (flags & (FLAG_WORKER | FLAG_KEYS)) == 0 {
            return false;
        }
        let hashed = HashedKey::new(key);
        if (flags & FLAG_WORKER) != 0
            && let Some(worker) = r.worker.borrow().as_ref()
        {
            return worker.windowed(&hashed);
        }
        r.keys
            .borrow()
            .as_ref()
            .is_some_and(|table| table.find(&hashed).is_some_and(|slot| table.windowed(slot)))
    })
}

/// Marks the evaluation recording on this thread to run again: it wrote a
/// fact that, the first time it produced it, it may have read with another
/// layer over it.
pub fn rerun_current() {
    if let Some(id) = current() {
        RERUNS.with(|reruns| reruns.borrow_mut().push(id));
    }
}

/// The evaluations [`rerun_current`] marked on this thread, emptied.
pub fn take_reruns() -> Vec<DerivationId> {
    RERUNS.with(|reruns| std::mem::take(&mut *reruns.borrow_mut()))
}

/// Whether member listings on this thread include dynamic fields: everywhere
/// but in the pass that collects them, which must not read what it builds.
/// The open frames consult the view's dynamic-field gate, so a memo answered
/// either way holds only under a view that answers the same.
pub fn dynamic_fields_visible() -> bool {
    consult_gates(DYNAMIC_FIELDS_GATE);
    current().is_none_or(|id| id.kind != DerivationKind::DynamicFieldWrite)
}

/// The derivation being evaluated on this thread, if any.
#[inline]
pub fn current() -> Option<DerivationId> {
    RECORDER.with(|r| {
        if (r.flags.get() & FLAG_CURRENT) == 0 {
            return None;
        }
        r.current.borrow().as_ref().map(|evaluation| evaluation.id)
    })
}

#[cfg(test)]
mod noting_tests {
    use super::*;

    fn noted(evaluation: &Evaluation, key: &FactKey) -> usize {
        evaluation
            .outputs
            .iter()
            .filter(|output| output.key() == key)
            .count()
    }

    #[test]
    fn a_scope_notes_each_output_once_and_leaves_writes_outside_it_alone() {
        let file = FileId::new(1);
        let _recording = begin(DerivationId::workspace(DerivationKind::GmodLoad));
        noting_writes_once(|| {
            note_write(|| FactKey::MemberFile(file));
            note_write(|| FactKey::NetworkScan);
            note_write(|| FactKey::MemberFile(file));
        });
        note_write(|| FactKey::NetworkScan);
        let evaluation = end();

        assert_eq!(
            (
                noted(&evaluation, &FactKey::MemberFile(file)),
                noted(&evaluation, &FactKey::NetworkScan)
            ),
            (1, 2)
        );
    }
}

#[cfg(test)]
mod member_read_tests {
    use super::*;

    /// The members one node makes in different slots are read as different facts.
    #[test]
    fn reads_of_members_one_node_makes_are_recorded_for_each_slot() {
        let file = FileId::new(1);
        let call = glua_parser::LuaSyntaxId::new(
            glua_parser::LuaSyntaxKind::CallExpr.into(),
            rowan::TextRange::new(0.into(), 6.into()),
        );
        let owners =
            [0, 1, 2].map(|slot| LuaTypeOwner::Member(LuaMemberId::new_in_slot(call, file, slot)));
        let _recording = begin(DerivationId::workspace(DerivationKind::GmodLoad));
        for owner in &owners {
            note_type_cache_read(owner);
            note_type_cache_read(owner);
        }
        let (_, reads, _) = end().into_unfingerprinted_parts();
        let mut read_keys = reads.into_iter().map(|(key, _)| key).collect::<Vec<_>>();
        let mut expected = owners
            .iter()
            .map(|owner| HashedKey::new(FactKey::type_cache(owner)))
            .collect::<Vec<_>>();
        read_keys.sort_by_key(|key| format!("{key:?}"));
        expected.sort_by_key(|key| format!("{key:?}"));
        assert_eq!(read_keys, expected);
    }
}

#[cfg(test)]
mod unwind_tests {
    use super::*;

    fn reads(evaluation: Evaluation) -> Vec<HashedKey> {
        let (_, reads, _) = evaluation.into_unfingerprinted_parts();
        reads.into_iter().map(|(key, _)| key).collect()
    }

    /// An evaluation that panics leaves the thread recording as it did before
    /// it began: the one it suspended records again, and the next evaluation
    /// records only its own reads.
    #[test]
    fn an_evaluation_that_unwinds_leaves_the_thread_recording_as_before() {
        let unwound = std::panic::catch_unwind(|| capture_writes(|| panic!("a reset panics")));
        assert!(unwound.is_err());
        let outer_id = DerivationId::workspace(DerivationKind::GmodLoad);
        let _outer = begin(outer_id);
        let unwound = std::panic::catch_unwind(|| {
            let _inner = begin(DerivationId::workspace(DerivationKind::ValidGuards));
            let _nested = begin(DerivationId::workspace(DerivationKind::NetHelperNames));
            rehoming(|| untracked(|| panic!("an evaluation panics")));
        });
        assert!(unwound.is_err());

        assert_eq!(current(), Some(outer_id));
        assert_eq!(SUSPENDED.with(|suspended| suspended.borrow().len()), 0);
        assert_eq!(
            (
                RECORDER.with(|r| r.untracked.get()),
                RECORDER.with(|r| r.rehoming.get()),
                CAPTURED.with(|captured| captured.borrow().is_some()),
            ),
            (0, 0, false)
        );
        note_read(|| FactKey::NetworkScan);
        assert_eq!(reads(end()), vec![HashedKey::new(FactKey::NetworkScan)]);
        assert!(!recording());

        let _next = begin(DerivationId::workspace(DerivationKind::ValidGuards));
        note_read(|| FactKey::MemberFile(FileId::new(1)));
        assert_eq!(
            reads(end()),
            vec![HashedKey::new(FactKey::MemberFile(FileId::new(1)))]
        );
    }
}
