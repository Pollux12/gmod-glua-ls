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
    use glua_parser::LuaAstNode;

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
            ("Test.Inherit({}, { hp = 'x' })", false),
            ("Test.Inherit(known, { hp = 'x' })", true),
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
    fn tables_filled_from_each_other_settle() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_cycle.lua",
            r#"
            ---@class First
            ---@field first integer
            ---@class Second
            ---@field second string
            ---@param a First
            ---@param b Second
            local function classes(a, b)
                Test.Inherit(a, a)
                Test.Inherit(a, a)
                Test.Inherit(a, b)
                Test.Inherit(b, a)
                local class_second = a.second
                local class_missing = a.missing
            end
            local x, y = {}, { own = 1 }
            Test.Inherit(x, x)
            Test.Inherit(x, x)
            Test.Inherit(x, y)
            Test.Inherit(y, x)
            local table_own = x.own
            local table_missing = x.missing
            "#,
        );
        let types = [
            "class_second",
            "class_missing",
            "table_own",
            "table_missing",
        ]
        .map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        assert_eq!(types, ["string", "nil", "1", "nil"]);
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.analysis
            .diagnose_file(file, tokio_util::sync::CancellationToken::new())
            .unwrap();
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
    fn a_copy_fills_a_field_that_may_be_nil() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_maybe.lua",
            r#"
            ---@param hp number?
            ---@param flag boolean
            local function fill(hp, flag)
                local child = Test.Inherit({ hp = hp }, { hp = 100 })
                local filled, again = child.hp, child.hp
                local a, b = {}, {}
                Test.Inherit(a, b)
                Test.Inherit(a, { key = 1 })
                Test.Inherit(b, a)
                local either = (flag and a or b).key
            end
            "#,
        );
        let types = ["filled", "again", "either"].map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        assert_eq!(types, ["number", "number", "1"]);
    }

    #[test]
    fn a_field_copied_through_either_of_two_bases_has_a_definition() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_child.lua",
            r#"
            local child, left, right = {}, { l = 1 }, { r = 2 }
            Test.Inherit(left, { hp = 1 })
            Test.Inherit(right, { hp = 2, armor = 3 })
            ---@param flag boolean
            local function fill(flag)
                Test.Inherit(child, flag and left or right)
                local hp = child.hp
                local armor = child.armor
            end
            "#,
        );
        assert_eq!(
            undefined_fields(&ws, file, &["child.hp", "child.armor"]),
            [""; 0]
        );
    }

    #[test]
    fn a_field_copied_onto_a_class_has_a_definition() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_child.lua",
            r#"
            ---@class Middle

            ---@param middle Middle
            local function fill(middle)
                local child = {}
                Test.Inherit(middle, { hp = 1 })
                Test.Inherit(child, middle)
                local a, b = middle.hp, child.hp
            end
            "#,
        );
        assert_eq!(
            undefined_fields(&ws, file, &["middle.hp", "child.hp"]),
            [""; 0]
        );
    }

    #[test]
    fn a_table_declared_to_be_of_a_class_takes_copied_fields() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_child.lua",
            r#"
            ---@class Sub
            ---@field n integer
            ---@class Other
            ---@type Sub
            local sub = { n = 1 }
            Test.Inherit(sub, { armor = 1 })
            local a = sub.armor
            ---@type Other?
            local other = {}
            Test.Inherit(other, { hp = 2 })
            local b = other.hp
            "#,
        );
        let types = ["a", "b"].map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        assert_eq!(types, ["1", "2"]);
        assert_eq!(
            undefined_fields(&ws, file, &["sub.armor", "other.hp"]),
            [""; 0]
        );
    }

    /// The `fields` read in `file` that go-to-definition finds nothing for.
    fn undefined_fields<'a>(
        ws: &VirtualWorkspace,
        file: crate::FileId,
        fields: &[&'a str],
    ) -> Vec<&'a str> {
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let root = model.get_root();
        fields
            .iter()
            .copied()
            .filter(|field| {
                let read = root
                    .descendants::<glua_parser::LuaIndexExpr>()
                    .find(|index| index.syntax().text() == *field)
                    .unwrap();
                model
                    .find_decl(read.syntax().clone().into(), Default::default())
                    .is_none()
            })
            .collect()
    }

    #[test]
    fn many_tables_filled_from_each_other_settle() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let tables = (0..24)
            .map(|i| format!("local t{i} = {{ c{i} = {i} }}\n"))
            .collect::<String>();
        let names = (0..24).map(|i| format!("t{i}")).collect::<Vec<_>>();
        let file = ws.def_file(
            "lua/autorun/sh_loop.lua",
            &format!(
                r#"
                {tables}
                local all = {{ {} }}
                for _, a in ipairs(all) do
                    for _, b in ipairs(all) do Test.Inherit(a, b) end
                end
                ---@class Wants
                ---@field missing integer
                ---@param value Wants
                local function want(value) end
                want(t0)
                local last = t0.c23
                local missing = t0.missing
                local found = t0
                "#,
                names.join(", ")
            ),
        );
        let types = ["last", "missing"].map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        assert_eq!(types, ["23?", "nil"]);
        let found = ws.local_ty(file, "found");
        let listed = crate::semantic::member::find_members_in_workspace_for_file(
            ws.analysis.compilation.get_db(),
            &found,
            crate::WorkspaceId::MAIN,
            file,
        )
        .unwrap()
        .into_iter()
        .map(|member| member.key.to_path())
        .filter(|name| name.starts_with('c'))
        .collect::<std::collections::HashSet<_>>();
        assert_eq!(listed.len(), 24);
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let reported = ws
            .analysis
            .diagnose_file(file, tokio_util::sync::CancellationToken::new())
            .unwrap()
            .into_iter()
            .filter(|found| {
                matches!(&found.code, Some(lsp_types::NumberOrString::String(code))
                    if code == DiagnosticCode::ParamTypeMismatch.get_name())
            })
            .count();
        assert_eq!(reported, 1);
    }

    #[test]
    fn a_filled_table_lists_a_field_each_base_inherits() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("lua/autorun/sh_api.lua", TAGGED);
        let file = ws.def_file(
            "lua/autorun/sh_child.lua",
            r#"
            ---@class Common
            ---@field shared integer
            ---@class Left: Common
            ---@class Right: Common
            ---@param left Left
            ---@param right Right
            local function fill(left, right)
                local child = {}
                if SERVER then Test.Inherit(child, left) end
                Test.Inherit(child, right)
                local found = child
            end
            "#,
        );
        let child = ws.local_ty(file, "found");
        let listed = crate::semantic::member::find_members_in_workspace_for_file(
            ws.analysis.compilation.get_db(),
            &child,
            crate::WorkspaceId::MAIN,
            file,
        )
        .unwrap()
        .into_iter()
        .filter(|member| member.key.to_path() == "shared")
        .map(|member| member.typ.is_nullable())
        .collect::<Vec<_>>();
        assert_eq!(listed.last(), Some(&false));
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
