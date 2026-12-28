use glua_parser::LuaCallExpr;

use crate::{
    CalledSignature, DbIndex, LuaFunctionType, LuaInferCache, LuaType, infer_expr,
    signature_is_builtin,
};

/// `table.Inherit` returns the table it fills.
pub(super) fn infer_inherit_result(
    db: &DbIndex,
    cache: &mut LuaInferCache,
    signature: CalledSignature<'_>,
    func: &LuaFunctionType,
    call: &LuaCallExpr,
) -> Option<LuaType> {
    if func.get_ret() != &LuaType::Table
        || call.is_colon_call()
        || !signature_is_builtin(db, signature.id(), "table.Inherit")
    {
        return None;
    }
    let target = call.get_args_list()?.get_args().next()?;
    infer_expr(db, cache, target)
        .ok()
        .filter(|target| !matches!(target, LuaType::Any | LuaType::Unknown | LuaType::Nil))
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

    const TAGGED: &str = r#"
        Test = {}
        ---@attribute builtin_alias(name: string)
        ---@param target table
        ---@param base table
        ---@return table
        ---@[builtin_alias("table.Inherit")]
        function Test.Inherit(target, base) end
    "#;

    #[test]
    fn a_table_filled_by_a_statement_has_the_fields_of_its_base() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let code = r#"
            local base = { hp = 100, armor = "none" }
            local child = { armor = 5 }
            Test.Inherit(child, base)
            function base:Hit() return "x" end
            function child:Go()
                local method_hp = self.hp
            end
            local hp = child.hp
            local hit = child:Hit()
            local armor = child.armor
            local base_hp = child.BaseClass.hp
        "#;
        let file = ws.def_file("lua/autorun/sh_child.lua", code);
        for name in ["method_hp", "hp", "base_hp"] {
            assert_eq!(
                ws.local_ty(file, name),
                LuaType::IntegerConst(100),
                "{name}"
            );
        }
        assert!(ws.local_ty(file, "hit").is_string());
        assert_eq!(ws.local_ty(file, "armor"), LuaType::IntegerConst(5));
        for code_name in [
            DiagnosticCode::UndefinedField,
            DiagnosticCode::UndefinedMethod,
        ] {
            assert!(ws.check_file_for(code_name, "lua/autorun/sh_again.lua", code));
        }
        assert!(!ws.check_file_for(
            DiagnosticCode::UndefinedField,
            "lua/autorun/sh_typo.lua",
            &format!("{code}\nprint(child.nope)"),
        ));
    }

    #[test]
    fn a_table_filled_twice_keeps_the_first_value_of_each_field() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_twice.lua",
            r#"
            local child, maybe = {}, {}
            Test.Inherit(child, { first = 1, both = 1 })
            Test.Inherit(child, { second = "x", both = "s" })
            if math.random() > 0.5 then Test.Inherit(maybe, { value = 1, sure = "x" }) end
            Test.Inherit(maybe, { sure = 1 })
            local first = child.first
            local second = child.second
            local both = child.both
            local value = maybe.value
            local sure = maybe.sure
            "#,
        );
        let types = ["first", "second", "both", "value", "sure"].map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        assert_eq!(types, ["1", "\"x\"", "1", "1?", "(\"x\"|1)"]);
    }

    #[test]
    fn a_filled_table_passes_as_one_with_the_fields_it_was_given() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        for (base, accepted) in [
            ("{ hp = 100 }", true),
            ("known", true),
            ("Make()", true),
            ("Test.Inherit({}, known)", true),
            ("{ armor = 100 }", false),
            ("{ hp = 'x' }", false),
        ] {
            for take in ["object", "class", "generic"] {
                let code = format!(
                    r#"
                    ---@class Thing
                    ---@field hp number
                    ---@class Box<T>
                    ---@field hp T
                    ---@param value {{ hp: number }}
                    local function object(value) end
                    ---@param value Thing
                    local function class(value) end
                    ---@param value Box<number>
                    local function generic(value) end
                    local known = {{ hp = 5 }}
                    local child = Test.Inherit({{}}, {base})
                    {take}(child)
                    "#
                );
                assert_eq!(
                    ws.check_code_for(DiagnosticCode::ParamTypeMismatch, &code),
                    accepted,
                    "{take}: {base}"
                );
            }
        }
    }

    #[test]
    fn a_filled_table_lists_only_the_fields_it_can_have() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_child.lua",
            r#"
            local child = { armor = 5 }
            Test.Inherit(child, { armor = "none", hp = 1 })
            Test.Inherit(child, { hp = "x", name = "y" })
            local found = child
            "#,
        );
        let child = ws.local_ty(file, "found");
        let db = ws.analysis.compilation.get_db();
        let mut listed = crate::semantic::member::find_members_in_workspace_for_file(
            db,
            &child,
            crate::WorkspaceId::MAIN,
            file,
        )
        .unwrap()
        .into_iter()
        .map(|member| member.key.to_path())
        .filter(|name| name != "BaseClass")
        .collect::<Vec<_>>();
        listed.sort();
        assert_eq!(listed, ["armor", "hp", "name"]);
    }

    #[test]
    fn a_field_added_to_the_base_in_another_file_reaches_the_filled_table() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        ws.def_file("lua/autorun/sh_base.lua", "BaseTable = { hp = 100 }");
        let file = ws.def_file(
            "lua/autorun/sh_child.lua",
            "ChildTable = {}\nTest.Inherit(ChildTable, BaseTable)\nlocal added = ChildTable.added",
        );
        assert!(!ws.local_ty(file, "added").is_string());
        ws.def_file("lua/autorun/sh_base.lua", "BaseTable = { added = \"x\" }");
        assert!(ws.local_ty(file, "added").is_string());
        ws.def_file("lua/autorun/sh_base.lua", "BaseTable = {}");
        assert!(!ws.local_ty(file, "added").is_string());
    }
}
