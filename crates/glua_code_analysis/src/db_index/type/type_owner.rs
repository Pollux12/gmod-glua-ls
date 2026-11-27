use std::cmp::Ordering;

use glua_parser::LuaSyntaxId;
use rowan::TextSize;

use crate::{FileId, InFiled, LuaDeclId, LuaMemberId};

use super::LuaType;

#[derive(Debug, Eq, PartialEq, Hash, Clone)]
pub enum LuaTypeOwner {
    Decl(LuaDeclId),
    Member(LuaMemberId),
    SyntaxId(InFiled<LuaSyntaxId>),
}

impl From<LuaDeclId> for LuaTypeOwner {
    fn from(decl_id: LuaDeclId) -> Self {
        Self::Decl(decl_id)
    }
}

impl From<LuaMemberId> for LuaTypeOwner {
    fn from(member_id: LuaMemberId) -> Self {
        Self::Member(member_id)
    }
}

impl From<InFiled<LuaSyntaxId>> for LuaTypeOwner {
    fn from(syntax_id: InFiled<LuaSyntaxId>) -> Self {
        Self::SyntaxId(syntax_id)
    }
}

impl LuaTypeOwner {
    pub fn get_file_id(&self) -> FileId {
        match self {
            LuaTypeOwner::Decl(id) => id.file_id,
            LuaTypeOwner::Member(id) => id.file_id,
            LuaTypeOwner::SyntaxId(id) => id.file_id,
        }
    }

    pub fn get_position(&self) -> TextSize {
        match self {
            LuaTypeOwner::Decl(id) => id.position,
            LuaTypeOwner::Member(id) => id.get_position(),
            LuaTypeOwner::SyntaxId(id) => id.value.get_range().start(),
        }
    }

    /// Total order over owners, so index writes ordered by it do not depend on
    /// hash-map iteration order. Mirrors the field order `Debug` prints, but
    /// through real keys rather than a formatted string.
    pub fn stable_cmp(&self, other: &Self) -> Ordering {
        let tag = |owner: &Self| match owner {
            LuaTypeOwner::Decl(_) => 0,
            LuaTypeOwner::Member(_) => 1,
            LuaTypeOwner::SyntaxId(_) => 2,
        };

        tag(self)
            .cmp(&tag(other))
            .then_with(|| match (self, other) {
                (LuaTypeOwner::Decl(left), LuaTypeOwner::Decl(right)) => left
                    .file_id
                    .cmp(&right.file_id)
                    .then_with(|| left.position.cmp(&right.position)),
                (LuaTypeOwner::Member(left), LuaTypeOwner::Member(right)) => left
                    .file_id
                    .cmp(&right.file_id)
                    .then_with(|| syntax_id_cmp(&left.get_syntax_id(), &right.get_syntax_id()))
                    .then_with(|| left.get_slot().cmp(&right.get_slot())),
                (LuaTypeOwner::SyntaxId(left), LuaTypeOwner::SyntaxId(right)) => left
                    .file_id
                    .cmp(&right.file_id)
                    .then_with(|| syntax_id_cmp(&left.value, &right.value)),
                _ => Ordering::Equal,
            })
    }
}

fn syntax_id_cmp(left: &LuaSyntaxId, right: &LuaSyntaxId) -> Ordering {
    left.get_range()
        .start()
        .cmp(&right.get_range().start())
        .then_with(|| left.get_range().end().cmp(&right.get_range().end()))
        .then_with(|| (left.get_kind() as u16).cmp(&(right.get_kind() as u16)))
}

#[derive(Debug, Clone, PartialEq, Hash)]
pub enum LuaTypeCache {
    DocType(LuaType),
    InferType(LuaType),
}

impl LuaTypeCache {
    pub fn as_type(&self) -> &LuaType {
        match self {
            LuaTypeCache::DocType(ty) => ty,
            LuaTypeCache::InferType(ty) => ty,
        }
    }

    pub fn is_infer(&self) -> bool {
        matches!(self, LuaTypeCache::InferType(_))
    }

    pub fn is_doc(&self) -> bool {
        matches!(self, LuaTypeCache::DocType(_))
    }

    /// Whether a write of `self` should displace `existing`.
    pub fn supersedes(&self, existing: &LuaTypeCache) -> bool {
        // A real type always beats a "no value found" placeholder. Declared
        // types may do this too — an annotation outranks a stale inference.
        // `any`/`unknown` are authoritative statements that a value is
        // unconstrained, so they do not count as informative here.
        if matches!(existing, LuaTypeCache::InferType(typ) if is_bottom_type(typ))
            && is_informative_type(self.as_type())
        {
            return true;
        }

        let (LuaTypeCache::InferType(existing_type), LuaTypeCache::InferType(new_type)) =
            (existing, self)
        else {
            return false;
        };

        // Two answers that both carry no type information: keep the one that
        // admits more values. Racing `nil` against `unknown` (or `never`
        // against `any`) otherwise left the owner holding whichever round
        // happened to arrive first, and `nil` vs `unknown` is the difference
        // between reporting a nil-check and not.
        if let (Some(existing_key), Some(new_key)) = (
            uninformative_key(existing_type),
            uninformative_key(new_type),
        ) {
            return new_key > existing_key;
        }

        // A literal and its widened primitive describe the same value at
        // different precision. Keeping the widened form is the join, and stops
        // the stored type depending on whether the widening pass or the literal
        // inference reached the owner first.
        widens_primitive(new_type, existing_type)
    }
}

const NIL_RANK: u8 = 1;
const UNKNOWN_RANK: u8 = 2;

/// Rank within the "carries no type information" band, ordered by how much
/// the value could be: `never` (nothing) through `any` (anything). `None`
/// means the type carries information, i.e. it names an actual type and so
/// sits outside this band entirely.
pub(crate) fn uninformative_rank(typ: &LuaType) -> Option<u8> {
    match typ {
        LuaType::Never => Some(0),
        LuaType::Nil => Some(NIL_RANK),
        LuaType::Unknown => Some(UNKNOWN_RANK),
        LuaType::Any => Some(3),
        LuaType::Union(union) => union
            .types()
            .try_fold(0, |rank: u8, typ| Some(rank.max(uninformative_rank(typ)?))),
        LuaType::MultiLineUnion(union) => {
            union.get_unions().iter().try_fold(0, |rank: u8, (typ, _)| {
                Some(rank.max(uninformative_rank(typ)?))
            })
        }
        _ => None,
    }
}

/// Whether `typ` carries a template parameter in value position — on its own or
/// as a union arm.
///
/// Such a parameter is not a type: it records that the generic call it came out
/// of was never instantiated, so an answer carrying one is a placeholder rather
/// than an inference. Deliberately kept out of [`is_informative_type`], which
/// the checkers read — the arms beside the leak are real, so narrowing and
/// nil-checking against them stay sound.
///
/// Only value positions are checked, containers' elements among them: a
/// function type that is generic *over* a parameter is a real type, but a
/// table of an uninstantiated parameter (`V[]`) is still a placeholder.
pub fn leaks_unsubstituted_tpl(typ: &LuaType) -> bool {
    match typ {
        LuaType::TplRef(_) | LuaType::StrTplRef(_) | LuaType::ConstTplRef(_) => true,
        LuaType::Union(union) => union.types().any(leaks_unsubstituted_tpl),
        LuaType::MultiLineUnion(union) => union
            .get_unions()
            .iter()
            .any(|(typ, _)| leaks_unsubstituted_tpl(typ)),
        LuaType::Array(array) => leaks_unsubstituted_tpl(array.get_base()),
        LuaType::Tuple(tuple) => tuple.get_types().iter().any(leaks_unsubstituted_tpl),
        LuaType::TableGeneric(params) => params.iter().any(leaks_unsubstituted_tpl),
        LuaType::Generic(generic) => generic.get_params().iter().any(leaks_unsubstituted_tpl),
        LuaType::Object(object) => {
            object.get_fields().values().any(leaks_unsubstituted_tpl)
                || object.get_index_access().iter().any(|(key, value)| {
                    leaks_unsubstituted_tpl(key) || leaks_unsubstituted_tpl(value)
                })
        }
        _ => false,
    }
}

/// Total order over the "carries no type information" band:
/// [`uninformative_rank`] first, then the nullable variant ahead of the
/// bare one.
fn uninformative_key(typ: &LuaType) -> Option<(u8, u8)> {
    Some((uninformative_rank(typ)?, typ.is_nullable() as u8))
}

/// Whether `wider` is the widened primitive of `narrower` — a literal folding
/// into its primitive, or a narrower primitive folding into its supertype
/// (`integer` into `number`).
pub(crate) fn widens_primitive(wider: &LuaType, narrower: &LuaType) -> bool {
    matches!(
        (wider, narrower),
        (
            LuaType::String,
            LuaType::StringConst(_) | LuaType::DocStringConst(_)
        ) | (
            LuaType::Integer,
            LuaType::IntegerConst(_) | LuaType::DocIntegerConst(_)
        ) | (
            LuaType::Number,
            LuaType::Integer
                | LuaType::FloatConst(_)
                | LuaType::IntegerConst(_)
                | LuaType::DocIntegerConst(_)
        ) | (
            LuaType::Boolean,
            LuaType::BooleanConst(_) | LuaType::DocBooleanConst(_)
        )
    )
}

/// The bottom of the lattice — `nil`/`never`, or a union of only those. Records
/// "no value was found" rather than "any value is allowed".
pub(crate) fn is_bottom_type(typ: &LuaType) -> bool {
    uninformative_rank(typ).is_some_and(|rank| rank <= NIL_RANK)
}

/// Whether `typ` is a value inference could not resolve — `unknown`, alone or
/// beside `nil` — rather than a known absence of value or `any`.
pub(crate) fn is_unresolved_type(typ: &LuaType) -> bool {
    uninformative_rank(typ) == Some(UNKNOWN_RANK)
}

/// Whether `typ` records that no value could be determined — `never`, `nil` or
/// `unknown` — as opposed to `any`, which states that any value is allowed.
pub(crate) fn is_undetermined_type(typ: &LuaType) -> bool {
    uninformative_rank(typ).is_some_and(|rank| rank <= UNKNOWN_RANK)
}

/// Whether `typ` says anything about the value. The single authoritative
/// definition of "informative"; everything else derives from
/// [`uninformative_rank`].
pub fn is_informative_type(typ: &LuaType) -> bool {
    uninformative_rank(typ).is_none()
}

impl std::ops::Deref for LuaTypeCache {
    type Target = LuaType;

    fn deref(&self) -> &Self::Target {
        self.as_type()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LuaUnionType;

    /// The members one node makes in different slots are different owners, so a
    /// sort by this order groups each one's writes together.
    #[test]
    fn stable_cmp_tells_apart_the_slots_of_one_node() {
        let call = LuaSyntaxId::new(
            glua_parser::LuaSyntaxKind::CallExpr.into(),
            rowan::TextRange::new(0.into(), 6.into()),
        );
        let member = |slot| {
            LuaTypeOwner::Member(crate::LuaMemberId::new_in_slot(call, FileId::new(1), slot))
        };
        let mut owners = vec![member(0), member(1), member(0)];
        owners.sort_by(LuaTypeOwner::stable_cmp);
        assert_eq!(owners, vec![member(0), member(0), member(1)]);
    }

    fn union(types: Vec<LuaType>) -> LuaType {
        LuaType::from_vec(types)
    }

    #[test]
    fn union_of_uninformative_members_ranks_with_its_widest_member() {
        // `any|nil` says exactly as little as `any`. Ranking it `None` let a
        // deferred round freeze a local against every later real inference.
        assert_eq!(
            uninformative_rank(&union(vec![LuaType::Any, LuaType::Nil])),
            Some(3)
        );
        assert_eq!(
            uninformative_rank(&union(vec![LuaType::Any, LuaType::Nil, LuaType::Never])),
            Some(3)
        );
        assert!(!is_informative_type(&union(vec![
            LuaType::Any,
            LuaType::Nil
        ])));

        // One informative member makes the whole union informative.
        assert_eq!(
            uninformative_rank(&union(vec![LuaType::String, LuaType::Nil])),
            None
        );
        assert!(is_informative_type(&union(vec![
            LuaType::String,
            LuaType::Nil
        ])));

        // `any|nil` is not bottom: it admits every value, not none.
        assert!(!is_bottom_type(&union(vec![LuaType::Any, LuaType::Nil])));
        assert!(is_bottom_type(&union(vec![LuaType::Nil, LuaType::Never])));
    }

    /// Every ordered pair inside the uninformative band must get exactly one
    /// verdict, so the slot converges on the same join no matter which write
    /// lands first. Rank alone tied `unknown` with `unknown|nil` (and `any`
    /// with `any|nil`), which left write order deciding whether the slot was
    /// sticky or displaceable.
    #[test]
    fn supersedes_is_a_total_order_inside_the_uninformative_band() {
        // `unknown|nil` survives construction now that an `unknown` arm is kept,
        // so it is a real member of the band and ties with bare `unknown` on
        // rank — exactly the tie `uninformative_key` breaks with `is_nullable`.
        assert_eq!(
            union(vec![LuaType::Unknown, LuaType::Nil]),
            LuaType::from(LuaUnionType::Nullable(LuaType::Unknown))
        );

        let band = [
            ("never", LuaType::Never),
            ("nil", LuaType::Nil),
            ("unknown", LuaType::Unknown),
            ("unknown|nil", union(vec![LuaType::Unknown, LuaType::Nil])),
            ("any", LuaType::Any),
            ("any|nil", union(vec![LuaType::Any, LuaType::Nil])),
        ];

        for (i, (a_name, a)) in band.iter().enumerate() {
            let a_cache = LuaTypeCache::InferType(a.clone());
            assert!(
                !a_cache.supersedes(&a_cache),
                "{a_name} superseded itself, so repeating a write is not a no-op"
            );

            for (b_name, b) in band.iter().skip(i + 1) {
                let b_cache = LuaTypeCache::InferType(b.clone());
                // Listed widest-last, so the later entry always wins.
                assert!(
                    b_cache.supersedes(&a_cache),
                    "{b_name} must supersede {a_name}"
                );
                assert!(
                    !a_cache.supersedes(&b_cache),
                    "{a_name} must not supersede {b_name}"
                );
            }
        }
    }
}
