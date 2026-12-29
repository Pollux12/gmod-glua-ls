use std::{
    hash::{Hash, Hasher},
    ops::Deref,
};

use glua_parser::{LuaAstNode, LuaCallExpr, LuaExpr, LuaLiteralToken, LuaSyntaxKind, PathTrait};
use internment::ArcIntern;
use rowan::TextSize;
use smol_str::SmolStr;

use crate::{
    DbIndex, FileId, LuaAliasCallKind, LuaDeclExtra, LuaDeclId, LuaDeclOrMemberId, LuaInferCache,
    LuaMemberId, LuaType, infer_expr,
    semantic::infer::{
        infer_index::{decl_rooted_index_ref, get_index_expr_var_ref_id},
        infer_name::get_name_expr_var_ref_id,
    },
};

/// Returns whether this reference is an immutable direct lexical binding.
///
/// This deliberately excludes roots whose identity can outlive or differ from
/// one local binding. Missing reference metadata also fails closed.
pub(super) fn is_immutable_direct_lexical_decl(db: &DbIndex, var_ref_id: &VarRefId) -> bool {
    let VarRefId::VarRef(decl_id) = var_ref_id else {
        return false;
    };
    let Some(decl) = db.get_decl_index().get_decl(decl_id) else {
        return false;
    };
    if !matches!(
        &decl.extra,
        LuaDeclExtra::Local { .. } | LuaDeclExtra::Param { .. }
    ) {
        return false;
    }

    db.get_reference_index()
        .get_decl_references(&decl_id.file_id, decl_id)
        .is_some_and(|references| !references.mutable)
}

/// The binding `decl_id` is another name for: a local that is never reassigned,
/// carries no type annotation, and is declared as a bare name of a local or
/// parameter that is never reassigned either (`local tr = trace`). Chains of
/// such locals resolve to the first binding.
fn local_alias_source(db: &DbIndex, decl_id: &LuaDeclId) -> Option<LuaDeclId> {
    let mut source = None;
    let mut current = *decl_id;
    while let Some(next) = direct_local_alias_source(db, &current) {
        source = Some(next);
        current = next;
    }
    source
}

fn direct_local_alias_source(db: &DbIndex, decl_id: &LuaDeclId) -> Option<LuaDeclId> {
    let decl = db.get_decl_index().get_decl(decl_id)?;
    if !matches!(&decl.extra, LuaDeclExtra::Local { .. }) {
        return None;
    }
    let initializer = decl.get_initializer()?;
    let initializer_id = initializer.get_expr_syntax_id();
    if initializer.get_ret_idx() != 0 || initializer_id.get_kind() != LuaSyntaxKind::NameExpr {
        return None;
    }
    if db
        .get_type_index()
        .get_type_cache(&(*decl_id).into())
        .is_some_and(|type_cache| type_cache.is_doc())
    {
        return None;
    }
    let source_id = db
        .get_reference_index()
        .get_local_reference(&decl_id.file_id)?
        .get_decl_id(&initializer_id.get_range())?;
    (is_immutable_direct_lexical_decl(db, &VarRefId::VarRef(*decl_id))
        && is_immutable_direct_lexical_decl(db, &VarRefId::VarRef(source_id)))
    .then_some(source_id)
}

/// The binding a narrowing reference rooted at `decl_id` is keyed by, so a
/// path read through an alias and through its source narrow together.
pub(crate) fn narrowing_root_decl(db: &DbIndex, decl_id: LuaDeclId) -> LuaDeclId {
    local_alias_source(db, &decl_id).unwrap_or(decl_id)
}

/// `path` with its root spelled `root_name`, when it is written from another name.
pub(crate) fn respell_path_root(path: &str, root_name: &str) -> Option<String> {
    let root_end = path.find(['.', ':', '[']).unwrap_or(path.len());
    (path[..root_end] != *root_name).then(|| format!("{root_name}{}", &path[root_end..]))
}

/// Returns true when a successfully-indexed `Unknown` prefix is authoritative
/// and may widen to `Any`.
pub fn unknown_prefix_should_widen_to_any(db: &DbIndex, var_ref_id: &VarRefId) -> bool {
    // Only authoritative unknowns should be promoted after successful indexing:
    // unresolved globals and locals explicitly documented as `unknown` are truly
    // opaque to the analyzer. Inferred unknown aliases can still have concrete
    // dynamic member origins (for example `local sounds = self.sounds`), so
    // widening those aliases to `any` would erase the guarded member type.
    if matches!(var_ref_id, VarRefId::GlobalName(_, _)) {
        return true;
    }

    var_ref_id
        .get_decl_id_ref()
        .and_then(|decl_id| db.get_type_index().get_type_cache(&decl_id.into()))
        .is_some_and(|type_cache| type_cache.is_doc())
}

/// Identifies member refs rooted in unannotated parameters, where nil cleanup
/// writes are not authoritative typed member facts.
pub fn is_untyped_param_rooted_index(db: &DbIndex, var_ref_id: &VarRefId) -> bool {
    let VarRefId::IndexRef(root, _) = var_ref_id else {
        return false;
    };
    let Some(decl_id) = root.as_decl_id() else {
        return false;
    };

    db.get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.is_param())
        && db
            .get_type_index()
            .get_type_cache(&decl_id.into())
            .is_none_or(|type_cache| !type_cache.is_doc())
}

/// Identity for an implicit `self` reference inside a colon method.
///
/// `self_decl_id` is the method's implicit `self` declaration, which is unique
/// per method body. It is used as the flow-cache / `VarRefId` identity so that
/// two methods of the *same* reused local (e.g. `local PANEL` reassigned and
/// redefined per region) do NOT share a `SelfRef` key and poison each other's
/// flow narrowing.
///
/// `receiver` is the colon-method prefix owner (decl or member) and is used
/// only for base/member type lookup, never for identity.
#[derive(Debug, Clone)]
pub struct SelfRefId {
    pub self_decl_id: LuaDeclId,
    pub receiver: LuaDeclOrMemberId,
}

impl PartialEq for SelfRefId {
    fn eq(&self, other: &Self) -> bool {
        // Identity is keyed on the unique implicit-self decl, NOT the receiver.
        self.self_decl_id == other.self_decl_id
    }
}

impl Eq for SelfRefId {}

impl Hash for SelfRefId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.self_decl_id.hash(state);
    }
}

/// Root identity for [`VarRefId::IndexRef`].
///
/// An index expression like `self.value` or `tbl.field` has two parts: the root
/// (what is being indexed) and the access path (`"value"`). This enum captures
/// the root identity with enough precision so that two index expressions from
/// *different* regions of a reused local (e.g. `local PANEL` reassigned and
/// redefined per `vgui.Register` region) do NOT share a flow-cache key.
///
/// - `Decl` / `Member` preserve the old behaviour for ordinary table/variable
///   index refs.
/// - `SelfRef` carries the full [`SelfRefId`] (method-aware identity) so that
///   `self.field` inside different colon-methods of the *same* reused local
///   keeps distinct var-ref identity.  This prevents flow narrowing from one
///   region poisoning another.
/// - `Global` is a global nothing declares, known only by its name, with the
///   position it is read at. As in [`VarRefId::GlobalName`], the position is not
///   part of the identity.
#[derive(Debug, Clone)]
pub enum VarRefRootId {
    Decl(LuaDeclId),
    Member(LuaMemberId),
    SelfRef(SelfRefId),
    Global(ArcIntern<SmolStr>, TextSize),
}

impl PartialEq for VarRefRootId {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Decl(l), Self::Decl(r)) => l == r,
            (Self::Member(l), Self::Member(r)) => l == r,
            (Self::SelfRef(l), Self::SelfRef(r)) => l == r,
            (Self::Global(l, _), Self::Global(r, _)) => l == r,
            _ => false,
        }
    }
}

impl Eq for VarRefRootId {}

impl Hash for VarRefRootId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Decl(d) => d.hash(state),
            Self::Member(m) => m.hash(state),
            Self::SelfRef(s) => s.hash(state),
            Self::Global(name, _) => hash_name(name, state),
        }
    }
}

impl VarRefRootId {
    /// Returns the underlying decl id, if any.
    ///
    /// For `SelfRef` roots this resolves through the receiver.
    pub fn as_decl_id(&self) -> Option<LuaDeclId> {
        match self {
            Self::Decl(d) => Some(*d),
            Self::SelfRef(s) => s.receiver.as_decl_id(),
            Self::Member(_) | Self::Global(..) => None,
        }
    }

    /// Returns the underlying member id, if any.
    pub fn as_member_id(&self) -> Option<LuaMemberId> {
        match self {
            Self::Member(m) => Some(*m),
            Self::SelfRef(s) => s.receiver.as_member_id(),
            Self::Decl(_) | Self::Global(..) => None,
        }
    }

    /// Source position used for realm resolution.
    pub fn get_position(&self) -> TextSize {
        match self {
            Self::Decl(d) => d.position,
            Self::Member(m) => m.get_position(),
            // Use the implicit-self decl position so the flow query resolves the
            // realm at the method body, consistent with the self identity.
            Self::SelfRef(s) => s.self_decl_id.position,
            Self::Global(_, position) => *position,
        }
    }

    /// The file [`Self::get_position`] is in, for a root read in `file_id`.
    fn position_file_id(&self, file_id: FileId) -> FileId {
        match self {
            Self::Decl(d) => d.file_id,
            Self::Member(m) => m.file_id,
            Self::SelfRef(s) => s.self_decl_id.file_id,
            Self::Global(..) => file_id,
        }
    }

    /// Returns true when this root represents the same *receiver object* as the
    /// given [`LuaDeclOrMemberId`].
    ///
    /// For `Decl` / `Member` roots the comparison is direct.  For `SelfRef`
    /// roots the comparison goes through `SelfRefId::receiver`, so that effects
    /// targeting `self` (as a `SelfRef`) correctly match index refs rooted in
    /// the same receiver even across different method bodies.
    pub fn receiver_eq(&self, other: &LuaDeclOrMemberId) -> bool {
        match self {
            Self::Decl(d) => LuaDeclOrMemberId::Decl(*d) == *other,
            Self::Member(m) => LuaDeclOrMemberId::Member(*m) == *other,
            Self::SelfRef(s) => s.receiver == *other,
            Self::Global(..) => false,
        }
    }
}

/// An interned name hashes its pointer, which a name freed and interned
/// again does not keep, so a fingerprint hashes its text.
fn hash_name<H: Hasher>(name: &ArcIntern<SmolStr>, state: &mut H) {
    if crate::db_index::derivation::fingerprinting() {
        name.as_str().hash(state);
    } else {
        name.hash(state);
    }
}

#[allow(clippy::enum_variant_names)]
#[derive(Debug, Clone)]
pub enum VarRefId {
    VarRef(LuaDeclId),
    SelfRef(SelfRefId),
    IndexRef(VarRefRootId, ArcIntern<SmolStr>),
    GlobalName(ArcIntern<SmolStr>, TextSize),
}

impl PartialEq for VarRefId {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (VarRefId::VarRef(left), VarRefId::VarRef(right)) => left == right,
            (VarRefId::SelfRef(left), VarRefId::SelfRef(right)) => left == right,
            (
                VarRefId::IndexRef(left_root, left_path),
                VarRefId::IndexRef(right_root, right_path),
            ) => left_root == right_root && left_path == right_path,
            (VarRefId::GlobalName(left_name, _), VarRefId::GlobalName(right_name, _)) => {
                left_name == right_name
            }
            _ => false,
        }
    }
}

impl Eq for VarRefId {}

impl Hash for VarRefId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            VarRefId::VarRef(decl_id) => decl_id.hash(state),
            VarRefId::SelfRef(self_ref_id) => self_ref_id.hash(state),
            VarRefId::IndexRef(root, path) => {
                root.hash(state);
                hash_name(path, state);
            }
            VarRefId::GlobalName(name, _) => hash_name(name, state),
        }
    }
}

impl VarRefId {
    pub fn get_decl_id_ref(&self) -> Option<LuaDeclId> {
        match self {
            VarRefId::VarRef(decl_id) => Some(*decl_id),
            VarRefId::SelfRef(self_ref_id) => self_ref_id.receiver.as_decl_id(),
            _ => None,
        }
    }

    pub fn get_member_id_ref(&self) -> Option<LuaMemberId> {
        match self {
            VarRefId::SelfRef(self_ref_id) => self_ref_id.receiver.as_member_id(),
            _ => None,
        }
    }

    pub fn get_position(&self) -> TextSize {
        match self {
            VarRefId::VarRef(decl_id) => decl_id.position,
            // Use the implicit-self decl position so the flow query resolves the
            // realm at the method body, consistent with the self identity.
            VarRefId::SelfRef(self_ref_id) => self_ref_id.self_decl_id.position,
            VarRefId::IndexRef(root, _) => root.get_position(),
            VarRefId::GlobalName(_, position) => *position,
        }
    }

    /// [`Self::get_position`] when that position is in `file_id`: nothing in
    /// the file comes before or after a variable another file declares.
    pub fn position_in(&self, file_id: FileId) -> Option<TextSize> {
        let declared_in = match self {
            VarRefId::VarRef(decl_id) => decl_id.file_id,
            VarRefId::SelfRef(self_ref_id) => self_ref_id.self_decl_id.file_id,
            VarRefId::IndexRef(root, _) => root.position_file_id(file_id),
            VarRefId::GlobalName(..) => file_id,
        };
        (declared_in == file_id).then(|| self.get_position())
    }

    pub fn start_with(&self, prefix: &VarRefId) -> bool {
        let (root, path) = match self {
            VarRefId::IndexRef(root, path) => (root, path.clone()),
            _ => return false,
        };

        match prefix {
            VarRefId::VarRef(decl_id) => root.as_decl_id() == Some(*decl_id),
            VarRefId::SelfRef(self_ref_id) => root.receiver_eq(&self_ref_id.receiver),
            VarRefId::IndexRef(prefix_root, prefix_path) => {
                *prefix_root == *root
                    && (path == *prefix_path
                        || path
                            .strip_prefix(prefix_path.deref().as_str())
                            .is_some_and(|rest| rest.starts_with('.')))
            }
            VarRefId::GlobalName(name, _) => {
                matches!(root, VarRefRootId::Global(root_name, _) if root_name == name)
            }
        }
    }

    pub fn is_self_ref(&self) -> bool {
        matches!(self, VarRefId::SelfRef(_))
    }
}

/// The root of a call's own reference, given its first argument's: a call
/// names an entry of the variable it is passed first (`rawget(obj, key)`).
pub(crate) fn call_var_ref_root(first_arg_ref: VarRefId) -> Option<VarRefRootId> {
    match first_arg_ref {
        VarRefId::SelfRef(self_ref_id) => Some(VarRefRootId::SelfRef(self_ref_id)),
        VarRefId::VarRef(decl_id) => Some(VarRefRootId::Decl(decl_id)),
        _ => None,
    }
}

fn get_call_expr_var_ref_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    call_expr: &LuaCallExpr,
) -> Option<VarRefId> {
    let prefix_expr = call_expr.get_prefix_expr()?;
    let maybe_func = infer_expr(db, cache, prefix_expr.clone()).ok()?;

    if call_expr.is_colon_call() && call_expr.get_args_list()?.get_args().next().is_none() {
        if crate::db_index::callee_signature_ids(&maybe_func)
            .into_iter()
            .any(|id| crate::signature_has_fresh_result(db, id))
        {
            return None;
        }
        let LuaExpr::IndexExpr(method) = prefix_expr else {
            return None;
        };
        let receiver = method.get_prefix_expr()?;
        let receiver_ref = get_var_expr_var_ref_id(db, cache, receiver.clone())?;
        let (root, path) = match receiver_ref {
            VarRefId::IndexRef(root, path) => (root, path.to_string()),
            reference => (
                call_var_ref_root(reference)?,
                getter_access_path(&receiver)?,
            ),
        };
        let name = method
            .get_index_key()?
            .get_name()?
            .get_name_text()
            .to_string();
        let path = crate::db_index::intern_smol_str(&format!("{path}.[:{name}()]"));
        return Some(match root {
            VarRefRootId::Decl(decl_id) => decl_rooted_index_ref(db, decl_id, path),
            root => VarRefId::IndexRef(root, path),
        });
    }

    let ret = match maybe_func {
        LuaType::DocFunction(f) => Some(f.get_ret().clone()),
        LuaType::Signature(signature_id) => db
            .get_signature_index()
            .narrowing(&signature_id)?
            .guard_return(),
        _ => return None,
    };
    let Some(LuaType::Call(alias_call_type)) = ret else {
        return None;
    };

    match alias_call_type.get_call_kind() {
        LuaAliasCallKind::RawGet => {
            let obj_expr = call_expr.get_args_list()?.get_args().next()?;
            let root = call_var_ref_root(get_var_expr_var_ref_id(db, cache, obj_expr)?)?;
            let access_path = raw_get_access_path(call_expr)?;
            Some(VarRefId::IndexRef(
                root,
                crate::db_index::intern_smol_str(&access_path),
            ))
        }
        _ => None,
    }
}

/// The access path a `rawget(obj, key)`-style call names, read off its
/// syntax: the object's text, which need not be exact, and the key.
pub(crate) fn raw_get_access_path(call_expr: &LuaCallExpr) -> Option<String> {
    let mut args = call_expr.get_args_list()?.get_args();
    let mut access_path = args.next()?.syntax().text().to_string();
    access_path.push('.');
    match args.next()? {
        LuaExpr::LiteralExpr(literal_expr) => match literal_expr.get_literal()? {
            LuaLiteralToken::String(string_token) => {
                access_path.push_str(&glua_parser::path_segment(&string_token.get_value()));
            }
            LuaLiteralToken::Number(number_token) => {
                access_path.push_str(number_token.get_number_value().to_string().as_str());
            }
            _ => return None,
        },
        LuaExpr::NameExpr(name_expr) => {
            access_path.push_str(name_expr.get_access_path()?.as_str());
        }
        LuaExpr::IndexExpr(index_expr) => {
            access_path.push_str(index_expr.get_access_path()?.as_str());
        }
        _ => return None,
    }
    Some(access_path)
}

pub fn get_var_expr_var_ref_id(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    var_expr: LuaExpr,
) -> Option<VarRefId> {
    let call_expr = match &var_expr {
        LuaExpr::NameExpr(name_expr) => return get_name_expr_var_ref_id(db, cache, name_expr),
        LuaExpr::IndexExpr(index_expr) => return get_index_expr_var_ref_id(db, cache, index_expr),
        LuaExpr::CallExpr(call_expr) => call_expr,
        _ => return None,
    };
    let syntax_id = call_expr.get_syntax_id();
    if let Some(var_ref_id) =
        cache.tracked_get(|cache| &mut cache.expr_var_ref_id_cache, &syntax_id)
    {
        return var_ref_id;
    }

    let frame = crate::db_index::derivation::open_frame();
    let var_ref_id = get_call_expr_var_ref_id(db, cache, call_expr);
    cache.insert_expr_var_ref(syntax_id, var_ref_id.clone(), frame);
    var_ref_id
}

pub(crate) fn getter_access_path(expr: &LuaExpr) -> Option<String> {
    match expr {
        LuaExpr::NameExpr(name) => Some(name.get_name_text()?.to_string()),
        LuaExpr::IndexExpr(index) => {
            let prefix = getter_access_path(&index.get_prefix_expr()?)?;
            let path = index.get_access_path()?;
            let key = glua_parser::path_segments(&path).last()?;
            Some(format!("{prefix}.{key}"))
        }
        LuaExpr::CallExpr(call)
            if call.is_colon_call() && call.get_args_list()?.get_args().next().is_none() =>
        {
            let LuaExpr::IndexExpr(method) = call.get_prefix_expr()? else {
                return None;
            };
            let prefix = getter_access_path(&method.get_prefix_expr()?)?;
            let name = method
                .get_index_key()?
                .get_name()?
                .get_name_text()
                .to_string();
            Some(format!("{prefix}.[:{name}()]"))
        }
        _ => None,
    }
}
