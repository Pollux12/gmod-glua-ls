#[cfg(test)]
mod test {
    use glua_parser::{LuaAstNode, LuaCallExpr};

    use crate::{DiagnosticCode, VirtualWorkspace};

    #[test]
    fn test_table() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        table.concat({'', ''}, ' ')
        "#
        ));
    }

    #[test]
    fn test_sub_string() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
        local t = ("m2"):sub(1)
        "#
        ));
    }

    #[test]
    fn test_class_default_constructor() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );

        ws.def(
            r#"
        ---@class MyClass
        local M = meta("MyClass")

        function M:__init()
        end

        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_class_default_constructor_via_local_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );

        ws.def(
            r#"
        local meta_alias = meta

        ---@class MyAliasClass
        local M = meta_alias("MyAliasClass")

        function M:__init()
        end

        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyAliasClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_class_default_constructor_via_member_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );

        ws.def(
            r#"
        local registry = {}
        registry.new = meta

        ---@class MyMemberAliasClass
        local M = registry.new("MyMemberAliasClass")

        function M:__init()
        end

        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyMemberAliasClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_class_default_constructor_via_member_read_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );

        ws.def(
            r#"
        local registry = {}
        registry.new = meta
        local ctor = registry.new

        ---@class MyMemberReadAliasClass
        local M = ctor("MyMemberReadAliasClass")

        function M:__init()
        end

        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyMemberReadAliasClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_class_default_constructor_via_cross_file_local_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_files(vec![
            (
                "a_use.lua",
                r#"
                local meta_alias = meta

                ---@class MyCrossFileAliasClass
                local M = meta_alias("MyCrossFileAliasClass")

                function M:__init()
                end

                A = M()
                "#,
            ),
            (
                "z_defs.lua",
                r#"

                ---@generic T
                ---@[constructor("__init")]
                ---@param name `T`
                ---@return T
                function meta(name)
                end
            "#,
            ),
        ]);

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyCrossFileAliasClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_class_default_constructor_via_wrapped_call_operator() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );

        ws.def(
            r#"
        local wrapper = setmetatable({}, { __call = meta })

        ---@class MyWrappedClass
        local M = wrapper("MyWrappedClass")

        function M:__init()
        end

        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyWrappedClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_class_default_constructor_via_wrapped_member_read_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );

        ws.def(
            r#"
        local registry = {}
        registry.new = meta
        local ctor = registry.new
        local wrapper = setmetatable({}, { __call = ctor })

        ---@class MyWrappedMemberReadClass
        local M = wrapper("MyWrappedMemberReadClass")

        function M:__init()
        end

        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyWrappedMemberReadClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_class_default_constructor_via_member_backed_wrapped_call_operator() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );

        ws.def(
            r#"
        local registry = {}
        registry.wrapper = setmetatable({}, { __call = meta })

        ---@class MyMemberWrappedClass
        local M = registry.wrapper("MyMemberWrappedClass")

        function M:__init()
        end

        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("MyMemberWrappedClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_workspace_scoped_direct_matcher_does_not_leak_library_name() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);

        ws.def_file(
            "library/meta.lua",
            r#"
            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
            "#,
        );

        ws.def_file(
            "virtual_0.lua",
            r#"
            if false then
                local _ = meta
            end
            "#,
        );

        ws.def(
            r#"
        ---@class PlainLocal
        local meta = function(name)
            return {}
        end

        local M = meta("PlainLocal")
        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        assert_eq!(ws.humanize_type(ty), "unknown");
    }

    #[test]
    fn test_workspace_scoped_global_shadow_does_not_leak_library_name() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);

        ws.def_file(
            "library/meta.lua",
            r#"
            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
            "#,
        );

        ws.def_files(vec![
            (
                "a_use.lua",
                r#"
                local M = meta("PlainGlobal")
                A = M()
                "#,
            ),
            (
                "z_defs.lua",
                r#"
                ---@class PlainGlobal
                function meta(name)
                    return {}
                end
                "#,
            ),
        ]);

        let ty = ws.expr_ty("A");
        assert_eq!(ws.humanize_type(ty), "unknown");
    }

    #[test]
    fn test_duplicate_library_annotated_globals_preserve_value_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);

        ws.def_files(vec![
            (
                "library/output/_globals.lua",
                r#"
                ---@meta
                ---@type string
                ---Contains the version number of GMod.
                VERSION = nil
                "#,
            ),
            (
                "library/custom/_globals.lua",
                r#"
                ---@meta
                ---@type string
                ---Contains the version number of GMod.
                VERSION = nil
                "#,
            ),
        ]);

        let ty = ws.expr_ty("VERSION");
        assert_eq!(ws.humanize_type(ty), "string");
    }

    #[test]
    fn test_wrapped_local_shadow_does_not_leak_library_special_call() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);

        ws.def_file(
            "library/meta.lua",
            r#"
            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
            "#,
        );

        ws.def(
            r#"
        ---@class PlainWrappedLocal
        local meta = function(name)
            return {}
        end

        local wrapper = setmetatable({}, { __call = meta })
        local M = wrapper("PlainWrappedLocal")
        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        assert_eq!(ws.humanize_type(ty), "unknown");
    }

    #[test]
    fn test_workspace_scoped_member_shadow_does_not_leak_library_special_call() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);

        ws.def_file(
            "library/registry.lua",
            r#"
            registry = {}

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function registry.new(name)
            end
            "#,
        );

        ws.def_files(vec![
            (
                "a_use.lua",
                r#"
                local M = registry.new("PlainMember")
                A = M()
                "#,
            ),
            (
                "z_defs.lua",
                r#"
                ---@class PlainMember
                registry = {}

                function registry.new(name)
                    return {}
                end
                "#,
            ),
        ]);

        let ty = ws.expr_ty("A");
        assert_eq!(ws.humanize_type(ty), "unknown");
    }

    #[test]
    fn test_wrapped_constructor_respects_branch_realm() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        ws.def_file(
            "lua/autorun/sh_meta.lua",
            r#"
            if SERVER then
                ---@generic T
                ---@[constructor("__init")]
                ---@param name `T`
                ---@return T
                function meta(name)
                end
            end

            if CLIENT then
                local wrapper = setmetatable({}, { __call = meta })
                local M = wrapper("ClientBranchCtor")
                A = M()
            end
            "#,
        );

        let ty = ws.expr_ty("A");
        assert_eq!(ws.humanize_type(ty), "unknown");
    }

    #[test]
    fn test_wrapped_constructor_allows_same_branch_realm() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        ws.def_file(
            "lua/autorun/client/cl_meta.lua",
            r#"
            if CLIENT then
                ---@generic T
                ---@[constructor("__init")]
                ---@param name `T`
                ---@return T
                function meta(name)
                end

                local wrapper = setmetatable({}, { __call = meta })

                ---@class ClientBranchCtor
                local M = wrapper("ClientBranchCtor")

                function M:__init()
                end

                A = M()
            end
            "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("ClientBranchCtor");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_constructor_special_call_works_for_colon_defined_api() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        ws.def(
            r#"
            local Factory = {}

            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function Factory:build(name)
            end

            ---@class ColonCtorClass
            local M = Factory:build("ColonCtorClass")

            function M:__init()
            end

            A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("ColonCtorClass");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_wrapped_constructor_cycle_does_not_infer_special_call() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        ws.def(
            r#"
        local a, b
        a = setmetatable({}, { __call = b })
        b = setmetatable({}, { __call = a })

        local M = a("CycleCtor")
        A = M()
        "#,
        );

        let ty = ws.expr_ty("A");
        assert_eq!(ws.humanize_type(ty), "unknown");
    }

    #[test]
    fn test_issue_770() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::RedundantParameter,
            r#"
        local table = {1,2}
        if next(table, 2) == '2' then
            print('ok')
        end
        "#
        ));
    }

    #[test]
    fn test_defaulted_param_is_omittable_during_overload_resolution() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
            ---@param retries number=3
            ---@return boolean
            ---@overload fun(name: string): string
            local function pick(retries)
            end

            pick()
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let call_expr = semantic_model
            .get_root()
            .descendants::<LuaCallExpr>()
            .next()
            .expect("expected call");
        let func = semantic_model
            .infer_call_expr_func(call_expr, None)
            .expect("expected callable");

        assert_eq!(func.get_ret(), &ws.ty("boolean"));
    }

    #[test]
    fn test_union_arg_prefers_base_signature_over_non_matching_overload() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        let file_id = ws.def(
            r#"
            ---@class Entity
            ---@class NPC : Entity
            ---@class Player : Entity
            ---@class NULL : Entity

            ---@param player Player
            ---@return boolean
            ---@overload fun(players: Player[]): string
            local function pick(player)
            end

            ---@type Entity|NPC|NULL|Player
            local owner

            pick(owner)
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let call_expr = semantic_model
            .get_root()
            .descendants::<LuaCallExpr>()
            .next()
            .expect("expected call");
        let func = semantic_model
            .infer_call_expr_func(call_expr, None)
            .expect("expected callable");

        assert_eq!(func.get_ret(), &ws.ty("boolean"));
    }

    /// The type a call settles to on a local holding one of two callables,
    /// assigned `first` in one branch and `second` in the other.
    fn union_callee_call_type(first: &str, second: &str) -> String {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(&format!(
            r#"
            ---@type fun(): string
            local documented
            local f
            if Cond then
                f = {first}
            else
                f = {second}
            end
            local r = f()
            "#
        ));
        let typ = ws.local_ty(file_id, "r");
        ws.humanize_type(typ)
    }

    #[test]
    fn a_call_on_a_union_of_callables_infers_the_same_whichever_order_the_union_lists_them() {
        let closure = "function() return 1 end";
        assert_eq!(
            union_callee_call_type("documented", closure),
            union_callee_call_type(closure, "documented")
        );
    }

    #[test]
    fn overload_uses_callers_workspace_for_backticked_constants() {
        let mut ws = VirtualWorkspace::new();
        ws.analysis
            .add_library_workspace(ws.virtual_url_generator.base.join("library"));
        ws.def_file("main.lua", "MODE = 'main'");
        ws.def_file("library/constants.lua", "MODE = 'library'");
        let file_id = ws.def_file(
            "library/caller.lua",
            r#"
            ---@alias Mode
            ---| `MODE`
            ---| "other"

            ---@param mode string
            ---@return number
            ---@overload fun(mode: Mode): boolean
            local function pick(mode) end

            local hit = pick("library")
            local miss = pick("main")
        "#,
        );

        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "hit")), "boolean");
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "miss")), "number");
    }

    #[test]
    fn test_doc_string_const_param_matches_only_equal_literal_arg() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
            ---@param mode string
            ---@return number
            ---@overload fun(mode: "literal"): boolean
            local function pick(mode)
            end

            ---@type "literal"
            local doc_mode = "literal"

            local exact = pick(doc_mode)
            local hit = pick("literal")
            local miss = pick("other")
            "#,
        );

        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "exact")), "boolean");
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "hit")), "boolean");
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "miss")), "number");
    }
}
