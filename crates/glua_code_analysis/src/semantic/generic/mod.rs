mod call_constraint;
mod instantiate_type;
mod test;
mod tpl_context;
mod tpl_pattern;
mod type_substitutor;

use std::ops::Deref;

pub use call_constraint::{
    CallConstraintContext, build_call_constraint_context, normalize_constraint_type,
};
use glua_parser::LuaAstNode;
use glua_parser::LuaExpr;
pub use instantiate_type::*;
use rowan::NodeOrToken;
pub use tpl_context::TplContext;
pub(crate) use tpl_pattern::tpl_pattern_match;
pub use tpl_pattern::tpl_pattern_match_args;
pub use type_substitutor::TypeSubstitutor;

use crate::DbIndex;
use crate::GenericTplId;
use crate::LuaDeclExtra;
use crate::LuaInferCache;
use crate::LuaMemberOwner;
use crate::LuaSemanticDeclId;
use crate::LuaSignature;
use crate::LuaType;
use crate::SemanticDeclLevel;
use crate::TypeOps;
use crate::VariadicType;
use crate::infer_node_semantic_decl;
use crate::semantic::semantic_info::infer_token_semantic_decl;
pub use instantiate_type::get_keyof_members;

/// Whether a class-name template value names a type: `*` is the wildcard
/// `ents.FindByClass("weapon_*")` matches with, never part of a type name.
pub(crate) fn str_tpl_value_names_type(value: &str) -> bool {
    !value.contains('*')
}

/// `typ`, read off `signature`, for a reader outside the signature's generic
/// context: each of its templates stands for its constraint, and a string
/// template for the string naming it.
pub(crate) fn instantiate_outside_signature(
    db: &DbIndex,
    signature: &LuaSignature,
    typ: &LuaType,
) -> LuaType {
    if !signature.is_generic() {
        return typ.clone();
    }
    let mut substitutor = TypeSubstitutor::new();
    for (idx, generic_param) in signature.generic_params().iter().enumerate() {
        substitutor.insert_type(
            GenericTplId::Func(idx as u32),
            generic_param.constraint.clone().unwrap_or(LuaType::Any),
            false,
        );
    }
    let instantiated = instantiate_type_generic(db, typ, &substitutor);
    erase_str_tpl_refs(&instantiated, signature.generic_params().len())
}

fn erase_str_tpl_refs(typ: &LuaType, generic_count: usize) -> LuaType {
    match typ {
        LuaType::StrTplRef(str_tpl) => match str_tpl.get_tpl_id() {
            GenericTplId::Func(idx) if (idx as usize) < generic_count => LuaType::String,
            _ => typ.clone(),
        },
        LuaType::Union(union) => LuaType::from_vec(
            union
                .types()
                .map(|member| erase_str_tpl_refs(member, generic_count))
                .collect(),
        ),
        LuaType::Variadic(variadic) => match variadic.deref() {
            VariadicType::Base(base) => LuaType::Variadic(
                VariadicType::Base(erase_str_tpl_refs(base, generic_count)).into(),
            ),
            VariadicType::Multi(types) => LuaType::Variadic(
                VariadicType::Multi(
                    types
                        .iter()
                        .map(|member| erase_str_tpl_refs(member, generic_count))
                        .collect(),
                )
                .into(),
            ),
        },
        _ => typ.clone(),
    }
}

pub fn get_tpl_ref_extend_type(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    arg_type: &LuaType,
    arg_expr: LuaExpr,
    depth: usize,
) -> Option<LuaType> {
    match arg_type {
        LuaType::TplRef(tpl_ref) | LuaType::ConstTplRef(tpl_ref) => {
            if let Some(extend) = tpl_ref.get_constraint().cloned() {
                return Some(extend);
            }
            let node_or_token = arg_expr.syntax().clone().into();
            let semantic_decl = match node_or_token {
                NodeOrToken::Node(node) => {
                    infer_node_semantic_decl(db, cache, node, SemanticDeclLevel::default())
                }
                NodeOrToken::Token(token) => {
                    infer_token_semantic_decl(db, cache, token, SemanticDeclLevel::default())
                }
            }?;

            match tpl_ref.get_tpl_id() {
                GenericTplId::Func(tpl_id) => {
                    if let LuaSemanticDeclId::LuaDecl(decl_id) = semantic_decl {
                        let decl = db.get_decl_index().get_decl(&decl_id)?;
                        match decl.extra {
                            LuaDeclExtra::Param { signature_id, .. } => {
                                let signature = db.get_signature_index().get(&signature_id)?;
                                if let Some(generic_param) =
                                    signature.generic_params().get(tpl_id as usize)
                                {
                                    return generic_param.constraint.clone();
                                }
                            }
                            _ => return None,
                        }
                    }
                    None
                }
                GenericTplId::Type(tpl_id) => {
                    if let LuaSemanticDeclId::LuaDecl(decl_id) = semantic_decl {
                        let decl = db.get_decl_index().get_decl(&decl_id)?;
                        match &decl.extra {
                            LuaDeclExtra::Param {
                                owner_member_id, ..
                            } => {
                                let owner_member_id = owner_member_id.as_deref()?;
                                let parent_owner =
                                    db.get_member_index().get_current_owner(owner_member_id)?;
                                match parent_owner {
                                    LuaMemberOwner::Type(type_id) => {
                                        let generic_params =
                                            db.get_type_index().get_generic_params(type_id)?;
                                        return generic_params
                                            .get(tpl_id as usize)?
                                            .type_constraint
                                            .clone();
                                    }
                                    _ => return None,
                                }
                            }
                            _ => return None,
                        }
                    }
                    None
                }
            }
        }
        LuaType::StrTplRef(str_tpl) => str_tpl.get_constraint().cloned(),
        LuaType::Union(union_type) => {
            if depth > 1 {
                return None;
            }
            // Nothing to union: pin the escape value instead of the seed.
            if union_type.types().next().is_none() {
                return Some(LuaType::Unknown);
            }
            let mut result = LuaType::Never;
            for union_member_type in union_type.types() {
                let extend_type = get_tpl_ref_extend_type(
                    db,
                    cache,
                    union_member_type,
                    arg_expr.clone(),
                    depth + 1,
                )
                .unwrap_or(union_member_type.clone());
                result = TypeOps::Union.apply(db, &result, &extend_type);
            }
            Some(result)
        }
        _ => None,
    }
}
