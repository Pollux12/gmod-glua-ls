use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::tpl_pattern::constant_decay;
use crate::db_index::{hold_in_call, holds_by_value};
use crate::{GenericTplId, LuaMemberOwner, LuaType, LuaTypeDeclId};

#[derive(Debug, Clone)]
pub struct TypeSubstitutor {
    tpl_replace_map: HashMap<GenericTplId, SubstitutorValue>,
    alias_type_ids: HashSet<LuaTypeDeclId>,
    self_type: Option<LuaType>,
}

impl Default for TypeSubstitutor {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeSubstitutor {
    pub fn new() -> Self {
        Self {
            tpl_replace_map: HashMap::default(),
            alias_type_ids: HashSet::default(),
            self_type: None,
        }
    }

    pub fn from_type_array(type_array: Vec<LuaType>) -> Self {
        let mut tpl_replace_map = HashMap::default();
        for (i, ty) in type_array.into_iter().enumerate() {
            tpl_replace_map.insert(
                GenericTplId::Type(i as u32),
                SubstitutorValue::Type(SubstitutorTypeValue::new(ty, true)),
            );
        }
        Self {
            tpl_replace_map,
            alias_type_ids: HashSet::default(),
            self_type: None,
        }
    }

    pub fn from_alias(type_array: Vec<LuaType>, alias_type_id: LuaTypeDeclId) -> Self {
        Self::from_alias_with_parent(type_array, alias_type_id, None)
    }

    pub fn from_alias_with_parent(
        type_array: Vec<LuaType>,
        alias_type_id: LuaTypeDeclId,
        parent: Option<&TypeSubstitutor>,
    ) -> Self {
        let mut tpl_replace_map = HashMap::default();
        for (i, ty) in type_array.into_iter().enumerate() {
            tpl_replace_map.insert(
                GenericTplId::Type(i as u32),
                SubstitutorValue::Type(SubstitutorTypeValue::new(ty, true)),
            );
        }

        let mut alias_type_ids = parent
            .map(|substitutor| substitutor.alias_type_ids.clone())
            .unwrap_or_default();
        alias_type_ids.insert(alias_type_id);

        Self {
            tpl_replace_map,
            alias_type_ids,
            self_type: None,
        }
    }

    pub fn add_need_infer_tpls(&mut self, tpl_ids: HashSet<GenericTplId>) {
        for tpl_id in tpl_ids {
            self.tpl_replace_map
                .entry(tpl_id)
                .or_insert(SubstitutorValue::None);
        }
    }

    pub fn is_infer_all_tpl(&self) -> bool {
        for value in self.tpl_replace_map.values() {
            if let SubstitutorValue::None = value {
                return false;
            }
        }
        true
    }

    pub fn insert_type(&mut self, tpl_id: GenericTplId, replace_type: LuaType, decay: bool) {
        self.insert_type_value(tpl_id, SubstitutorTypeValue::new(replace_type, decay));
    }

    fn insert_type_value(&mut self, tpl_id: GenericTplId, value: SubstitutorTypeValue) {
        if !self.can_insert_type(tpl_id) {
            return;
        }

        self.tpl_replace_map
            .insert(tpl_id, SubstitutorValue::Type(value));
    }

    /// Takes the bindings each union arm made in its own copy of `self`: a
    /// template the arms bind alike takes that binding, a type they bind
    /// differently takes the union of those types, and parameter or result
    /// lists they bind differently stay unbound, since no one instantiation
    /// stands for every arm. An arm that leaves a list unbound bound it empty.
    pub fn merge_union_arm_bindings(&mut self, arms: Vec<TypeSubstitutor>) {
        let arm_count = arms.len();
        let mut bound: HashMap<GenericTplId, Vec<SubstitutorValue>> = HashMap::default();
        for arm in arms {
            for (tpl_id, value) in arm.tpl_replace_map {
                if !value.is_none() && self.can_insert_type(tpl_id) {
                    bound.entry(tpl_id).or_default().push(value);
                }
            }
        }
        for (tpl_id, values) in bound {
            let first = &values[0];
            let is_list = !matches!(first, SubstitutorValue::Type(_));
            if is_list && values.len() < arm_count {
                continue;
            }
            if values.iter().all(|value| value == first) {
                self.tpl_replace_map.insert(tpl_id, first.clone());
                continue;
            }
            let types = values
                .iter()
                .map(|value| match value {
                    SubstitutorValue::Type(value) => Some(value),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>();
            if let Some(types) = types {
                let raw = LuaType::from_vec(types.iter().map(|value| value.raw.clone()).collect());
                let default =
                    LuaType::from_vec(types.iter().map(|value| value.default.clone()).collect());
                self.tpl_replace_map.insert(
                    tpl_id,
                    SubstitutorValue::Type(SubstitutorTypeValue { raw, default }),
                );
            }
        }
    }

    fn can_insert_type(&self, tpl_id: GenericTplId) -> bool {
        if let Some(value) = self.tpl_replace_map.get(&tpl_id) {
            return value.is_none();
        }

        true
    }

    pub fn insert_params(&mut self, tpl_id: GenericTplId, params: Vec<(String, Option<LuaType>)>) {
        if !self.can_insert_type(tpl_id) {
            return;
        }

        let params = params
            .into_iter()
            .map(|(name, ty)| (name, ty.map(into_ref_type)))
            .collect();

        self.tpl_replace_map
            .insert(tpl_id, SubstitutorValue::Params(params));
    }

    pub fn insert_multi_types(&mut self, tpl_id: GenericTplId, types: Vec<LuaType>) {
        if !self.can_insert_type(tpl_id) {
            return;
        }

        self.tpl_replace_map
            .insert(tpl_id, SubstitutorValue::MultiTypes(types));
    }

    pub fn insert_multi_base(&mut self, tpl_id: GenericTplId, type_base: LuaType) {
        if !self.can_insert_type(tpl_id) {
            return;
        }

        self.tpl_replace_map
            .insert(tpl_id, SubstitutorValue::MultiBase(type_base));
    }

    pub fn get(&self, tpl_id: GenericTplId) -> Option<&SubstitutorValue> {
        self.tpl_replace_map.get(&tpl_id)
    }

    pub fn get_raw_type(&self, tpl_id: GenericTplId) -> Option<&LuaType> {
        match self.tpl_replace_map.get(&tpl_id) {
            Some(SubstitutorValue::Type(ty)) => Some(ty.raw()),
            _ => None,
        }
    }

    /// What a type the call at `site` makes holds the templates as, if a value
    /// they stand for holds others itself.
    pub(super) fn held_in_call(&self, site: &LuaMemberOwner) -> Option<HeldTypes> {
        let given = self.tpl_replace_map.values().flat_map(|value| match value {
            SubstitutorValue::None => Vec::new(),
            SubstitutorValue::Type(value) => vec![&value.raw],
            SubstitutorValue::Params(params) => {
                params.iter().filter_map(|(_, typ)| typ.as_ref()).collect()
            }
            SubstitutorValue::MultiTypes(types) => types.iter().collect(),
            SubstitutorValue::MultiBase(base) => vec![base],
        });
        if !given.chain(&self.self_type).any(holds_by_value) {
            return None;
        }
        let mut holders = vec![site.clone()];
        let mut hold = |typ: &mut LuaType| *typ = hold_in_call(typ, site, &mut holders);
        let mut substitutor = self.clone();
        for value in substitutor.tpl_replace_map.values_mut() {
            match value {
                SubstitutorValue::None => {}
                SubstitutorValue::Type(value) => {
                    hold(&mut value.raw);
                    hold(&mut value.default);
                }
                SubstitutorValue::Params(params) => {
                    params
                        .iter_mut()
                        .filter_map(|(_, typ)| typ.as_mut())
                        .for_each(&mut hold);
                }
                SubstitutorValue::MultiTypes(types) => types.iter_mut().for_each(&mut hold),
                SubstitutorValue::MultiBase(base) => hold(base),
            }
        }
        if let Some(self_type) = &mut substitutor.self_type {
            hold(self_type);
        }
        Some(HeldTypes {
            substitutor,
            holders,
        })
    }

    pub fn check_recursion(&self, type_id: &LuaTypeDeclId) -> bool {
        self.alias_type_ids.contains(type_id)
    }

    pub fn add_self_type(&mut self, self_type: LuaType) {
        self.self_type = Some(self_type);
    }

    pub fn get_self_type(&self) -> Option<&LuaType> {
        self.self_type.as_ref()
    }
}

/// What the templates of a call stand for inside the types the call makes, and
/// what those types were copied from.
pub(super) struct HeldTypes {
    pub(super) substitutor: TypeSubstitutor,
    pub(super) holders: Vec<LuaMemberOwner>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SubstitutorTypeValue {
    raw: LuaType,
    default: LuaType,
}

impl SubstitutorTypeValue {
    pub fn new(raw: LuaType, decay: bool) -> Self {
        let raw = into_ref_type(raw);
        let default = if decay {
            into_ref_type(constant_decay(raw.clone()))
        } else {
            raw.clone()
        };
        Self { raw, default }
    }

    pub fn raw(&self) -> &LuaType {
        &self.raw
    }

    pub fn default(&self) -> &LuaType {
        &self.default
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum SubstitutorValue {
    None,
    Type(SubstitutorTypeValue),
    Params(Vec<(String, Option<LuaType>)>),
    MultiTypes(Vec<LuaType>),
    MultiBase(LuaType),
}

impl SubstitutorValue {
    pub fn is_none(&self) -> bool {
        matches!(self, SubstitutorValue::None)
    }
}

fn into_ref_type(ty: LuaType) -> LuaType {
    match ty {
        LuaType::Def(type_decl_id) => LuaType::Ref(type_decl_id),
        _ => ty,
    }
}
