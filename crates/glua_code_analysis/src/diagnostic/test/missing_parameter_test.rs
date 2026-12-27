#[cfg(test)]
mod test {
    use crate::{DiagnosticCode, Emmyrc, VirtualWorkspace};

    fn set_gmod_enabled(ws: &mut VirtualWorkspace) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
    }

    #[test]
    fn a_wrapper_of_a_documented_global_takes_a_param_only_an_overload_has_as_optional() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/autorun/sh_functions.lua",
            r#"
            local origtonumber = tonumber
            function tonumber(str, base)
                return origtonumber(str, base)
            end
            "#,
        );

        assert!(ws.check_code_for(DiagnosticCode::MissingParameter, "local n = tonumber('1')"));
    }

    #[test]
    fn review121_replacement_preserves_shorter_and_optional_overload_forms() {
        let mut ws = VirtualWorkspace::new();
        let library = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library);
        ws.def_file(
            "library/globals.lua",
            r#"
            ---@meta

            ---@overload fun(name: string)
            ---@param name string
            ---@param count number
            function Short(name, count) end

            ---@overload fun(name: string, count?: number)
            ---@param name string
            ---@param count number
            function Optional(name, count) end

            ---@overload fun(name: string, count: number): boolean
            ---@param name string
            ---@param count number
            function Required(name, count) end
        "#,
        );
        ws.def_file(
            "lua/autorun/replacements.lua",
            r#"
            function Short(name, count) end
            function Optional(name, count) end
            function Required(name, count) end
        "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            "Short('a'); Optional('b'); Required('c', 1)"
        ));
        assert!(!ws.check_code_for(DiagnosticCode::MissingParameter, "Short()"));
        assert!(!ws.check_code_for(DiagnosticCode::MissingParameter, "Required('c')"));
    }

    #[test]
    fn calling_a_gamemode_hook_with_fewer_arguments_is_not_missing_parameters() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "lua/aaa_annotations/sandbox.lua",
            r#"
            ---@class SANDBOX
            SANDBOX = {}

            ---@hook CanTool
            ---@param ply table
            ---@param trace table
            ---@param mode string
            ---@param tool table
            ---@param button number
            ---@return boolean
            function SANDBOX:CanTool(ply, trace, mode, tool, button) end

            ---@class ToolRules
            ToolRules = {}

            ---@param ply table
            ---@param trace table
            ---@param mode string
            ---@param tool table
            ---@param button number
            ---@return boolean
            function ToolRules:CanTool(ply, trace, mode, tool, button) end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param base SANDBOX
            local function CanTool(base, ply, trace, mode)
                return base:CanTool(ply, trace, mode)
            end
            "#
        ));
        assert!(!ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param rules ToolRules
            local function CanTool(rules, ply, trace, mode)
                return rules:CanTool(ply, trace, mode)
            end
            "#
        ));
    }

    #[test]
    fn only_a_gamemode_method_overriding_a_hook_may_be_called_with_fewer_arguments() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "lua/aaa_annotations/gm.lua",
            r#"
            ---@class GM
            GM = {}

            ---@hook PlayerSpawn
            ---@param ply table
            ---@param transition boolean
            function GM:PlayerSpawn(ply, transition) end
            "#,
        );
        let file_id = ws.def_file(
            "gamemodes/sample/gamemode/init.lua",
            r#"
            function GM:PlayerSpawn(ply, transition) end

            ---@param amount number
            function GM:ChargeAccount(amount) return amount end

            function GM:Respawn(ply)
                self:PlayerSpawn(ply)
                self:ChargeAccount()
                GM.PlayerSpawn()
            end
            "#,
        );

        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::MissingParameter);
        let lines = ws
            .analysis
            .diagnose_file(file_id, tokio_util::sync::CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .map(|diagnostic| diagnostic.range.start.line)
            .collect::<Vec<_>>();
        assert_eq!(lines, vec![8, 9]);
    }

    #[test]
    fn untagging_the_hook_a_method_overrides_reports_its_short_calls_again() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        set_gmod_enabled(&mut ws);
        let base_path = "lua/aaa_annotations/rules.lua";
        let tagged = r#"
            ---@class Rules
            Rules = {}
            ---@hook Pulse
            ---@param n number
            function Rules:Pulse(n) end
            "#;
        ws.def_file(base_path, tagged);
        let file_id = ws.def_file(
            "lua/autorun/rules_child.lua",
            r#"
            function Rules:Pulse(n) end
            Rules:Pulse()
            "#,
        );
        let missing = |ws: &mut VirtualWorkspace| {
            ws.analysis
                .diagnostic
                .enable_only(DiagnosticCode::MissingParameter);
            ws.analysis
                .diagnose_file(file_id, tokio_util::sync::CancellationToken::new())
                .unwrap_or_default()
                .len()
        };
        assert_eq!(missing(&mut ws), 0);

        ws.def_file(
            base_path,
            &tagged.replace("---@hook Pulse", "---@noop Pulse"),
        );
        assert_eq!(missing(&mut ws), 1);

        ws.def_file(base_path, tagged);
        assert_eq!(missing(&mut ws), 0);
    }

    #[test]
    fn a_hook_of_the_other_realm_does_not_excuse_a_short_call() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "lua/autorun/sh_rules.lua",
            r#"
            ---@class Rules
            Rules = {}
            "#,
        );
        ws.def_file(
            "lua/autorun/server/sv_rules.lua",
            r#"
            ---@hook Pulse
            ---@param n number
            function Rules:Pulse(n) end
            "#,
        );
        assert!(!ws.check_file_for(
            DiagnosticCode::MissingParameter,
            "lua/autorun/client/cl_rules.lua",
            r#"
            ---@param n number
            function Rules:Pulse(n) end
            Rules:Pulse()
            "#,
        ));
    }

    #[test]
    fn a_hook_tag_is_recognised_in_any_case() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "lua/aaa_annotations/rules_case.lua",
            r#"
            ---@class RulesCase
            RulesCase = {}
            ---@Hook Pulse
            ---@param n number
            function RulesCase:Pulse(n) end
            "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            RulesCase:Pulse()
            "#,
        ));
    }

    #[test]
    fn calling_a_panel_hook_with_fewer_arguments_is_not_missing_parameters() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "lua/aaa_annotations/panel.lua",
            r#"
            ---@class Panel
            local Panel = {}

            ---@hook PaintOver
            ---@param width number
            ---@param height number
            ---@return boolean?
            function Panel:PaintOver(width, height) end

            ---@param width number
            ---@param height number
            function Panel:SetSize(width, height) end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param pnl Panel
            local function DrawOver(pnl)
                pnl.m_OldPaintOver = pnl.PaintOver
                pnl:m_OldPaintOver()
            end
            "#
        ));
        assert!(!ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param pnl Panel
            local function Resize(pnl)
                pnl:SetSize(10)
            end
            "#
        ));
    }

    #[test]
    fn test_issue_276() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
                --- @param a string
                --- @param b? string
                --- @param c? string
                --- @return string
                --- @overload fun(a: string, b: string): number
                local function myfun2(a, b, c) end

                local a = myfun2('string')
        "#
        ));
    }

    #[test]
    fn test_realm_split_dynamic_command_table_call_does_not_use_opposite_realm_signature() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::MissingParameter);

        ws.def_file(
            "lua/glide/server/network.lua",
            r#"
            Glide.NetCommands = Glide.NetCommands or {}
            local commands = Glide.NetCommands

            commands[1] = function(ply) end
            "#,
        );

        let client_file_id = ws.def_file(
            "lua/glide/client/network.lua",
            r#"
            Glide.NetCommands = Glide.NetCommands or {}
            local commands = Glide.NetCommands

            commands[1] = function() end

            ---@param commandId number
            ---@param handler fun(len: number)
            function Glide.AddCommandHandler(commandId, handler)
                commands[commandId] = handler
            end

            net.Receive("glide.command", function()
                local cmd = net.ReadUInt(8)
                if commands[cmd] then
                    commands[cmd]()
                end
            end)
            "#,
        );

        ws.def_file(
            "lua/glide/client/repair_hud.lua",
            r#"
            Glide.AddCommandHandler(2, function(len) end)
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(client_file_id, tokio_util::sync::CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.is_empty(),
            "unexpected missing-parameter diagnostics: {diagnostics:?}"
        );
    }

    #[test]
    fn test_issue_249() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param path string
            ---@return string? realpath
            ---@overload fun(path:string, callback:function):userdata
            function realpath(path)
            end

            local path = realpath('/', function(err, path)
            end)

        "#
        ));
    }

    #[test]
    fn test_1() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@class A
            ---@field event fun(aaa: integer)

            ---@type A
            local a = {
                event = function()
                end,
            }
        "#
        ));
    }

    #[test]
    fn test_issue_98() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
        ---@param callback fun(i?: integer)
        function foo(callback)
            callback()
            callback(1123)
        end
        "#
        ));
    }

    #[test]
    fn test_multi_return() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param a number
            ---@param b number
            ---@param c number
            local function testA(a, b, c)
            end

            ---@return number
            ---@return number
            ---@return string
            local function testB()
                return 1, 2, 3, 4, 5
            end

            testA(1, testB())
            "#
        ));

        assert!(!ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param a number
            ---@param b number
            ---@param c number
            local function testA(a, b, c)
            end

            ---@return number
            ---@return number
            local function testB()
                return 1, 2, 3
            end

            testA(testB())
            "#
        ));
    }

    #[test]
    fn test_table_unpack() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            local table = {}
            ---@generic T
            ---@param list [T...] | T[] | table<any, T>
            ---@param i? integer
            ---@param j? integer
            ---@return T...
            function table.unpack(list, i, j) end

            ---@param a number
            ---@param b number
            local function test(a,b)
            end

            ---@type number[]
            local a = {1,2,3}

            test(table.unpack(a))
        "#
        ));
    }

    #[test]
    fn test_alias() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@alias Serialization.SupportTypes
            ---| number
            ---| nil

            ---@param data Serialization.SupportTypes
            local function send(data)
            end
            send()
        "#
        ));
    }

    #[test]
    fn test_issue_450() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for_namespace(
            DiagnosticCode::MissingParameter,
            r#"
                ---@class D31.A
                local A = {}

                function A:foo()
                end

                local a = A.foo()
        "#
        ));

        assert!(ws.check_code_for_namespace(
            DiagnosticCode::MissingParameter,
            r#"
                ---@class D31.A
                local A = {}

                function A:foo()
                end

                local a = A.foo(A)
        "#
        ));
    }

    #[test]
    fn test_issue_633() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "test.lua",
            r#"
            ---@param mode number
            ---@param a number
            ---@param b number
            ---@param c number
            ---@param d number?
            ---@return string
            ---@overload fun(mode:number, a:number, b:number):number
            function test(mode, a, b, c, d)
            end

            ---@return number, number
            function getNumbers()
                return 1, 2
            end
        "#,
        );

        assert!(ws.check_code_for_namespace(
            DiagnosticCode::MissingParameter,
            r#"
            test(1, getNumbers())
        "#
        ));
    }

    #[test]
    fn test_std_loadfile_without_filename_is_allowed() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            local chunk, err = loadfile()
        "#
        ));
    }

    #[test]
    fn test_defaulted_param_is_omittable_for_missing_parameter_diagnostic() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param retries number=3
            local function run(retries)
            end

            run()
        "#
        ));
    }

    #[test]
    fn test_defaulted_param_is_omittable_for_missing_parameter_with_overload_resolution() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param retries number=3
            ---@return boolean
            ---@overload fun(name: string): string
            local function pick(retries)
            end

            pick()
        "#
        ));
    }

    /// The `unknown` arm of an unannotated recursive function's return must not
    /// make its arity look like 1: the base case returns two values, so the
    /// spread fills both parameters.
    #[test]
    fn recursive_multi_return_fills_every_parameter() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::MissingParameter,
            r#"
            ---@param x number
            ---@param y number
            local function takesTwo(x, y) end

            local function r2(n)
                if n and n > 0 then return r2(n - 1) end
                return 1, 2
            end

            takesTwo(r2(5))
            "#
        ));
    }
}
