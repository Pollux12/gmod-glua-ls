//! What a file's derivations left of one member over its source layer, taken
//! out before the file is rebuilt and filed again where the edit moved it.

use rowan::TextRange;

use super::{LuaMemberId, LuaMemberIndex, LuaMemberOwner, MemberState, member_id_sort_key};
use crate::db_index::derivation::{self, FactKey};
use crate::db_index::net_site::carried_range;
use crate::db_index::site_list::SiteList;
use crate::{FileRemap, LuaMemberIndexItem};

/// Where one owner lists a member under the member's key.
#[derive(Debug, Clone, PartialEq)]
struct Listing {
    owner: LuaMemberOwner,
    in_item: bool,
    in_visible: bool,
    in_displaced: bool,
}

/// A member as its own writers left it, with every owner that lists it.
#[derive(Debug)]
struct FiledMember {
    state: MemberState,
    listings: Vec<Listing>,
}

impl FiledMember {
    fn is_filed_as(&self, other: &Self) -> bool {
        self.state == other.state
            && self.listings.len() == other.listings.len()
            && self.listings.iter().all(|it| other.listings.contains(it))
    }
}

/// A member as its file's statements left it, and as the source layer had left
/// it to them.
#[derive(Debug)]
pub(crate) struct LayeredMember {
    id: LuaMemberId,
    /// `None` for a member no layer has.
    filed: Option<FiledMember>,
    source: Option<MemberState>,
    derived_owners: Vec<LuaMemberOwner>,
    /// Where a write to each owner the member was homed through is filed: a
    /// class or literal bound to a global path decides it, which no writer of
    /// the member reads.
    landings: Vec<(LuaMemberOwner, LuaMemberOwner)>,
}

impl LayeredMember {
    /// The member with its place and every position it names moved, if all of
    /// them stand.
    pub(crate) fn carried(self, remap: &FileRemap) -> Option<Self> {
        Some(Self {
            id: remap.carry_written_member(self.id)?,
            filed: match self.filed {
                Some(filed) => Some(FiledMember {
                    state: filed.state.carried(remap)?,
                    listings: filed
                        .listings
                        .into_iter()
                        .map(|listing| {
                            Some(Listing {
                                owner: carry_owner(listing.owner, remap)?,
                                ..listing
                            })
                        })
                        .collect::<Option<_>>()?,
                }),
                None => None,
            },
            source: match self.source {
                Some(state) => Some(state.carried(remap)?),
                None => None,
            },
            derived_owners: self
                .derived_owners
                .into_iter()
                .map(|owner| carry_owner(owner, remap))
                .collect::<Option<_>>()?,
            landings: self
                .landings
                .into_iter()
                .map(|(owner, landed)| {
                    Some((carry_owner(owner, remap)?, carry_owner(landed, remap)?))
                })
                .collect::<Option<_>>()?,
        })
    }
}

impl MemberState {
    fn carried(self, remap: &FileRemap) -> Option<Self> {
        let file_id = self.member.get_file_id();
        let carry_scope = |range: TextRange| carried_range(remap, file_id, range);
        Some(Self {
            member: self.member.carried(remap)?,
            owner: match self.owner {
                Some(owner) => Some(carry_owner(owner, remap)?),
                None => None,
            },
            function_scope: match self.function_scope {
                Some(range) => Some(carry_scope(range)?),
                None => None,
            },
            ..self
        })
    }
}

fn carry_owner(owner: LuaMemberOwner, remap: &FileRemap) -> Option<LuaMemberOwner> {
    match owner {
        LuaMemberOwner::Element(site) => remap.table_range(&site).carry(site).map(Into::into),
        owner => Some(owner),
    }
}

impl LuaMemberIndex {
    /// What each layer left of `id`, unless an owner lists it under a key it
    /// no longer has.
    pub(crate) fn layered_member(&self, id: LuaMemberId) -> Option<LayeredMember> {
        let source = self.source_state(id);
        let filed = self.filed_member(id, source.as_ref());
        let key = |state: &MemberState| state.member.get_key().clone();
        let filed_key = filed.as_ref().map(|filed| key(&filed.state));
        if source.is_some() && source.as_ref().map(key) != filed_key {
            return None;
        }
        let provenance = filed
            .as_ref()
            .and_then(|filed| filed.state.provenance.as_ref());
        let derived_owners = self
            .source_members
            .get(&id)
            .map(|source| source.derived_owners.to_vec())
            .unwrap_or_default();
        let path = provenance.cloned().map(LuaMemberOwner::GlobalPath);
        let home = filed.as_ref().and_then(|filed| filed.state.owner.clone());
        let mut landings = Vec::<(LuaMemberOwner, LuaMemberOwner)>::new();
        for owner in derived_owners.iter().cloned().chain(path).chain(home) {
            if !landings.iter().any(|(named, _)| *named == owner) {
                let landed = self.landing(provenance, &owner);
                landings.push((owner, landed));
            }
        }
        Some(LayeredMember {
            id,
            filed,
            source,
            derived_owners,
            landings,
        })
    }

    /// Whether the source layer leaves `layered` as it left it there, and a
    /// write to an owner it was homed through is filed where it was.
    pub(crate) fn stands_on_source(&self, layered: &LayeredMember) -> bool {
        let provenance = layered
            .filed
            .as_ref()
            .and_then(|filed| filed.state.provenance.as_ref());
        self.source_state(layered.id) == layered.source
            && layered
                .landings
                .iter()
                .all(|(owner, landed)| self.landing(provenance, owner) == *landed)
    }

    /// Files what the statements left of `layered` over the source layer's
    /// member, which it [`Self::stands_on_source`] with.
    pub(crate) fn restore_layered_member(&mut self, layered: LayeredMember) {
        let LayeredMember {
            id,
            filed,
            derived_owners,
            ..
        } = layered;
        if let Some(filed) = filed {
            self.write_filed(id, |index| {
                index.restore_filed_member(id, filed, derived_owners);
            });
        }
    }

    fn restore_filed_member(
        &mut self,
        id: LuaMemberId,
        filed: FiledMember,
        derived_owners: Vec<LuaMemberOwner>,
    ) {
        let source = self.filed_member(id, None);
        if source.as_ref().is_some_and(|it| it.is_filed_as(&filed)) {
            return;
        }
        self.snapshot_member(id);
        if let Some(source) = self.source_members.get_mut(&id) {
            source.derived_owners = SiteList::from(derived_owners);
        }
        self.note_member_home_write(id);
        let FiledMember { state, listings } = filed;
        let mut standing = Vec::new();
        if let Some(source) = source {
            for listing in source.listings {
                if listings.contains(&listing) {
                    standing.push(listing);
                } else {
                    self.remove_member_from_all_owner_key_indexes(&listing.owner, id);
                    self.remove_member_from_owner_item(&listing.owner, id);
                }
            }
            if let Some(owner) = source.state.owner
                && state.owner.as_ref() != Some(&owner)
            {
                self.remove_current_owner_member(&owner, id);
                self.remove_current_member_key(id);
                self.member_current_owner.remove(&id);
            }
        }

        let key = state.member.get_key().clone();
        if self.members.insert(id, state.member).is_none() {
            self.fold_file_fingerprint(id.file_id, super::file_member_element(id), true);
        }
        if let Some(owner) = state.owner {
            self.member_current_owner.insert(id, owner.clone());
            self.add_current_member_key(id);
            self.insert_current_owner_member(&owner, id);
            self.add_file_owner(id.file_id, owner);
        }
        for listing in listings.into_iter().filter(|it| !standing.contains(it)) {
            let Listing {
                owner,
                in_item,
                in_visible,
                in_displaced,
            } = listing;
            self.add_file_owner(id.file_id, owner.clone());
            if in_visible || in_displaced {
                self.add_member_to_owner_key_indexes(owner.clone(), id);
            }
            if in_displaced {
                self.remove_member_from_visible_owner_key_index(&owner, id);
            }
            if in_item {
                self.merge_member_into_owner_item(owner, key.clone(), id);
            }
        }

        for (marked, is_marked) in [
            (&mut self.owner_only_members, state.owner_only),
            (
                &mut self.non_overwriting_assignment_members,
                state.non_overwriting,
            ),
            (
                &mut self.deferred_index_expr_members,
                state.deferred_index_expr,
            ),
        ] {
            if is_marked {
                marked.insert(id);
            } else {
                marked.remove(&id);
            }
        }
        match state.provenance {
            Some(path) => {
                self.member_path_provenance.insert(id, path);
            }
            None => {
                self.member_path_provenance.remove(&id);
            }
        }
        self.set_member_function_scope_range(id, state.function_scope);
        derivation::note_write(|| FactKey::member_object(id));
        self.note_member_home_write(id);
    }

    /// `id` as the source layer left it. One homed through a global path is
    /// filed under the path, whichever class that resolves to.
    fn source_state(&self, id: LuaMemberId) -> Option<MemberState> {
        let mut state = match self.source_members.get(&id) {
            Some(source) => source.state.as_deref().cloned(),
            None => self.filed_state(id),
        }?;
        if let Some(path) = &state.provenance {
            state.owner = Some(LuaMemberOwner::GlobalPath(path.clone()));
        }
        Some(state)
    }

    /// `id` as its own writers left it, before the transfer applied to it, if
    /// one is, over the `source` they found.
    fn filed_member(&self, id: LuaMemberId, source: Option<&MemberState>) -> Option<FiledMember> {
        let state = self.filed_state(id)?;
        let transferred_to = self
            .filed_homes
            .get(&id)
            .and_then(|_| self.member_current_owner.get(&id))
            .filter(|owner| Some(*owner) != state.owner.as_ref());
        let paths = [Some(&state), source]
            .into_iter()
            .flatten()
            .filter_map(|state| state.provenance.clone())
            .map(LuaMemberOwner::GlobalPath)
            .collect::<Vec<_>>();
        let derived_owners = self
            .source_members
            .get(&id)
            .map_or(&[][..], |source| &source.derived_owners);
        let owners = derived_owners
            .iter()
            .chain(&state.owner)
            .chain(source.and_then(|source| source.owner.as_ref()))
            .chain(paths.iter().map(|path| self.canonical(path)))
            .chain(&paths);
        let mut listings = Vec::<Listing>::new();
        for owner in owners {
            if Some(owner) == transferred_to || listings.iter().any(|it| it.owner == *owner) {
                continue;
            }
            let mut listing = self.listing(owner, id, &state);
            // A transfer displaces the listing of the home it moves from.
            if transferred_to.is_some() && Some(owner) == state.owner.as_ref() {
                listing.in_visible |= listing.in_displaced;
                listing.in_displaced = false;
            }
            if listing.in_item || listing.in_visible || listing.in_displaced {
                listings.push(listing);
            }
        }
        Some(FiledMember { state, listings })
    }

    fn listing(&self, owner: &LuaMemberOwner, id: LuaMemberId, state: &MemberState) -> Listing {
        let key = state.member.get_key();
        let holds = |index: &super::OwnerKeyMap| {
            index
                .get(owner)
                .and_then(|slots| slots.get(key))
                .is_some_and(|ids| ids.holds_sorted(id))
        };
        Listing {
            owner: owner.clone(),
            in_item: self
                .owner_members
                .get(owner)
                .and_then(|members| members.get_member(key))
                .map(LuaMemberIndexItem::member_ids_slice)
                .is_some_and(|ids| {
                    ids.binary_search_by_key(&member_id_sort_key(id), |it| member_id_sort_key(*it))
                        .is_ok()
                }),
            in_visible: holds(&self.member_owner_key_index),
            in_displaced: holds(&self.member_owner_key_displaced),
        }
    }
}
