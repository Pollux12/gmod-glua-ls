use std::collections::BTreeMap;

use glua_parser::{
    LuaAstNode, LuaBlock, LuaCallExpr, LuaExpr, LuaIndexKey, LuaLiteralToken, LuaLocalStat,
    LuaStat, LuaTableExpr, LuaVarExpr,
};

use crate::{
    CalledSignature, DbIndex, InFiled, LuaFunctionType, LuaInferCache, LuaInstanceKind,
    LuaInstanceType, LuaMemberKey, LuaObjectType, LuaSignatureId, LuaType,
    find_signature_attribute_use, infer_expr, semantic::decl::value::local_initializer_expr,
};

type Fields = BTreeMap<LuaMemberKey, LuaType>;

/// The tagged builtin copies missing values, not a structural intersection.
/// For a plain fresh target and an exact known base, model only the initial
/// copied fields. Every unproved form keeps the ordinary strict table signature.
pub(super) fn infer_inherit_result(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func: &LuaFunctionType,
    call: &LuaCallExpr,
) -> Option<LuaType> {
    if func.get_ret() != &LuaType::Table || call.is_colon_call() || !db.get_emmyrc().gmod.enabled {
        return None;
    }
    let attribute = find_signature_attribute_use(db, signature.id(), "builtin_alias")?;
    let alias = attribute
        .get_param_by_name("name")
        .or_else(|| attribute.args.first().and_then(|(_, ty)| ty.as_ref()))?;
    if !matches!(alias, LuaType::StringConst(name) | LuaType::DocStringConst(name) if name.as_str() == "table.Inherit")
        || signature.with_params().params.len() != 2
    {
        return None;
    }

    let args = call.get_args_list()?;
    let mut args = args.get_args();
    let LuaExpr::TableExpr(target) = args.next()? else {
        return None;
    };
    let base = args.next()?;
    if args.next().is_some() {
        return None;
    }

    let mut fields = plain_literal_fields(db, cache, &target)?;
    let inherited = match &base {
        LuaExpr::TableExpr(table) => plain_literal_fields(db, cache, table)?,
        LuaExpr::NameExpr(name) => {
            let file_id = cache.get_file_id();
            let refs = db.get_reference_index();
            let decl = refs.get_var_reference_decl(&file_id, name.get_range())?;
            if decl.file_id != file_id || refs.decl_references(&decl)?.mutable {
                return None;
            }
            let (0, LuaExpr::TableExpr(initializer)) = local_initializer_expr(db, decl)? else {
                return None;
            };
            let declaration = initializer.ancestors::<LuaLocalStat>().next()?;
            let call_statement = call.ancestors::<LuaLocalStat>().next()?;
            let direct_call = call_statement.get_value_exprs().next()?;
            if direct_call.syntax() != call.syntax()
                || call_statement.get_value_exprs().nth(1).is_some()
                || declaration.get_value_exprs().next()?.syntax() != initializer.syntax()
                || declaration.get_value_exprs().nth(1).is_some()
            {
                return None;
            }
            let block = declaration.get_parent::<LuaBlock>()?;
            if block.get_range() != call_statement.get_parent::<LuaBlock>()?.get_range()
                || declaration.get_range().end() > call_statement.get_range().start()
            {
                return None;
            }
            // The proof reads the exact sibling statements, including the
            // absence of potentially mutating calls and jumps.
            db.get_vfs().get_syntax_tree(&file_id)?;
            let mut known = plain_literal_fields(db, cache, &initializer)?;
            for stat in block.get_stats() {
                if stat.get_range().end() <= declaration.get_range().end() {
                    continue;
                }
                if stat.get_range().start() >= call_statement.get_range().start() {
                    break;
                }
                let LuaStat::FuncStat(method) = stat else {
                    return None;
                };
                let LuaVarExpr::IndexExpr(member) = method.get_func_name()? else {
                    return None;
                };
                let LuaExpr::NameExpr(owner) = member.get_prefix_expr()? else {
                    return None;
                };
                if refs.get_var_reference_decl(&file_id, owner.get_range()) != Some(decl) {
                    return None;
                }
                let key = named_key(member.get_index_key()?)?;
                let signature = LuaSignatureId::from_closure(file_id, &method.get_closure()?);
                db.get_signature_index().get(&signature)?;
                known.insert(key, LuaType::Signature(signature));
            }
            known
        }
        _ => return None,
    };
    for (key, value) in inherited {
        fields.entry(key).or_insert(value);
    }
    let base = match infer_expr(db, cache, base).ok()? {
        LuaType::Def(decl) => LuaType::Ref(decl),
        value => value,
    };
    fields.insert(LuaMemberKey::name("BaseClass"), base);
    // The fresh target escapes through this call. Preserve its identity so
    // member writes through any alias extend the one table, not its base.
    let initial_fields = LuaType::Object(LuaObjectType::new_with_fields(fields, Vec::new()).into());
    let range = InFiled::new(cache.get_file_id(), call.get_range());
    Some(LuaType::Instance(
        LuaInstanceType::with_kind(initial_fields, range, LuaInstanceKind::Copy).into(),
    ))
}

fn named_key(key: LuaIndexKey) -> Option<LuaMemberKey> {
    match key {
        LuaIndexKey::Name(name) => Some(LuaMemberKey::name(name.get_name_text())),
        LuaIndexKey::String(name) => Some(LuaMemberKey::name(name.get_value())),
        _ => None,
    }
}

fn plain_literal_fields(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    table: &LuaTableExpr,
) -> Option<Fields> {
    let mut fields = BTreeMap::new();
    for field in table.get_fields() {
        let key = named_key(field.get_field_key()?)?;
        let LuaExpr::LiteralExpr(literal) = field.get_value_expr()? else {
            return None;
        };
        if !matches!(
            literal.get_literal()?,
            LuaLiteralToken::Nil(_)
                | LuaLiteralToken::Bool(_)
                | LuaLiteralToken::String(_)
                | LuaLiteralToken::Number(_)
        ) {
            return None;
        }
        let ty = infer_expr(db, cache, LuaExpr::LiteralExpr(literal)).ok()?;
        if !(ty.is_nil() || ty.is_boolean() || ty.is_string() || ty.is_number()) {
            return None;
        }
        if fields.insert(key, ty).is_some() {
            return None;
        }
    }
    fields.retain(|_, value| !value.is_nil());
    Some(fields)
}

#[cfg(test)]
mod tests {
    use crate::{DiagnosticCode, Emmyrc, LuaType, VirtualWorkspace};

    #[test]
    fn tagged_plain_inherit_result_stays_mutable_through_aliases() {
        use lsp_types::NumberOrString;
        use tokio_util::sync::CancellationToken;

        let mut ws = VirtualWorkspace::new();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        let id = ws.def_file(
            "lua/autorun/sh_inherit_mutable.lua",
            r#"
            table = {}
            ---@attribute builtin_alias(name: string)
            ---@param target table
            ---@param base table
            ---@return table
            ---@[builtin_alias("table.Inherit")]
            function table.Inherit(target, base) end

            local derived = table.Inherit({}, { Count = 1, Copied = true })
            local alias = derived
            alias.Extra = "added"
            derived.Count = "replaced"
            local added = derived.Extra
            local replaced = alias.Count
            local copied = derived.Copied
            alias.Copied = nil
            local removed = derived.Copied
            local missing = derived.DefinitelyMissing
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(id, CancellationToken::new())
            .expect("diagnostics for inherited table");
        let field_diagnostics = diagnostics
            .iter()
            .filter(|d| {
                matches!(&d.code, Some(NumberOrString::String(code))
                    if code == DiagnosticCode::InjectField.get_name()
                        || code == DiagnosticCode::UndefinedField.get_name())
            })
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>();
        let added = ws.local_ty(id, "added");
        let replaced = ws.local_ty(id, "replaced");
        let copied = ws.local_ty(id, "copied");
        let removed = ws.local_ty(id, "removed");
        assert!(
            added.is_string()
                && replaced.is_string()
                && copied.is_boolean()
                && removed.is_nil()
                && field_diagnostics.len() == 1
                && field_diagnostics[0].contains("DefinitelyMissing"),
            "expected tracked writes, retained initial fields, and only the missing-field diagnostic: added={added:?}, replaced={replaced:?}, copied={copied:?}, removed={removed:?}, {field_diagnostics:?}"
        );
    }

    #[test]
    fn tagged_plain_inherit_keeps_overlap_and_own_methods() {
        let mut ws = VirtualWorkspace::new();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        let id = ws.def_file(
            "lua/autorun/sh_inherit.lua",
            r#"
            Test = {}
            ---@attribute builtin_alias(name: string)
            ---@param target table
            ---@param base table
            ---@return table
            ---@[builtin_alias("table.Inherit")]
            function Test.Inherit(target, base) end

            ---@class ExactBase
            local Base = { Value = "base", Fill = "fallback" }
            ---@return number
            function Base:OwnMethod() return 7 end
            local Derived = Test.Inherit({ Value = false, Fill = nil, BaseClass = "stale" }, Base)

            local kept = Derived.Value
            local filled = Derived.Fill
            local copied_method_result = Derived:OwnMethod()
            local real_base = Derived.BaseClass
            local absent = Derived.DefinitelyMissing

            local LocalOnly = {}
            ---@param a table
            ---@param b table
            ---@return table
            function LocalOnly.Inherit(a,b) return {} end
            local untagged = LocalOnly.Inherit({}, { Value = 1 })
        "#,
        );
        let kept = ws.local_ty(id, "kept");
        assert!(
            matches!(
                kept,
                LuaType::BooleanConst(false) | LuaType::DocBooleanConst(false)
            ),
            "present false is not replaced: {kept:?}"
        );
        let LuaType::StringConst(value) = ws.local_ty(id, "filled") else {
            panic!("expected copied literal fallback");
        };
        assert_eq!(value.as_str(), "fallback");
        assert!(ws.local_ty(id, "copied_method_result").is_number());
        let LuaType::Ref(base) = ws.local_ty(id, "real_base") else {
            panic!("expected original nominal BaseClass");
        };
        assert_eq!(base.get_simple_name(), "ExactBase");
        let absent = ws.local_ty(id, "absent");
        assert!(
            absent.is_unknown() || absent.is_nil(),
            "unexpected copied key: {absent:?}"
        );
        assert!(matches!(ws.local_ty(id, "untagged"), LuaType::Table));
        assert!(!ws.check_file_for(
            DiagnosticCode::ParamTypeMismatch,
            "lua/autorun/sh_inherit_bad.lua",
            "local invalid = Test.Inherit(false, {})",
        ));
    }
}
