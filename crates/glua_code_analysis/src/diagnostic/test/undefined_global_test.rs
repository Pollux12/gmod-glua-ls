#[cfg(test)]
mod test {
    use googletest::prelude::*;
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    use crate::{DiagnosticCode, Emmyrc, EmmyrcGmodScriptedClassScopeEntry, VirtualWorkspace};

    fn legacy_scope(pattern: &str) -> EmmyrcGmodScriptedClassScopeEntry {
        EmmyrcGmodScriptedClassScopeEntry::LegacyGlob(pattern.to_string())
    }

    fn has_diagnostic(
        ws: &mut VirtualWorkspace,
        file_path: &str,
        content: &str,
        diagnostic_code: DiagnosticCode,
    ) -> bool {
        ws.analysis.diagnostic.enable_only(diagnostic_code);
        let file_id = ws.def_file(file_path, content);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            diagnostic_code.get_name().to_string(),
        ));

        diagnostics.iter().any(|diagnostic| diagnostic.code == code)
    }

    fn has_undefined_global_name(
        ws: &mut VirtualWorkspace,
        file_path: &str,
        content: &str,
        name: &str,
    ) -> bool {
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedGlobal);
        let file_id = ws.def_file(file_path, content);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedGlobal.get_name().to_string(),
        ));
        let message_needled = format!("undefined global variable: {name}");

        diagnostics.iter().any(|diagnostic| {
            diagnostic.code == code && diagnostic.message.contains(&message_needled)
        })
    }

    fn has_undefined_global_assignment_name(
        ws: &mut VirtualWorkspace,
        file_path: &str,
        content: &str,
        name: &str,
    ) -> bool {
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedGlobalAssignment);
        let file_id = ws.def_file(file_path, content);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedGlobalAssignment
                .get_name()
                .to_string(),
        ));
        let message_needled = format!("undefined global variable: {name}");

        diagnostics.iter().any(|diagnostic| {
            diagnostic.code == code && diagnostic.message.contains(&message_needled)
        })
    }

    /// Like [`has_undefined_global_name`] but matches either `UndefinedGlobal` or
    /// `UndefinedGlobalAssignment` for the same name.
    fn has_any_undefined_global_name(
        ws: &mut VirtualWorkspace,
        file_path: &str,
        content: &str,
        name: &str,
    ) -> bool {
        let file_id = ws.def_file(file_path, content);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedGlobal.get_name().to_string(),
        ));
        let assignment_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedGlobalAssignment
                .get_name()
                .to_string(),
        ));
        let message_needled = format!("undefined global variable: {name}");

        diagnostics.iter().any(|diagnostic| {
            (diagnostic.code == strict_code || diagnostic.code == assignment_code)
                && diagnostic.message.contains(&message_needled)
        })
    }

    #[test]
    fn undefined_global_range_after_an_emoji_is_in_utf16_units() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedGlobal);
        let file_id = ws.def_file(
            "test.lua",
            "local s = \"h\u{e9}llo \u{1F642}\" missing_global()\n",
        );
        let ranges = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .map(|diagnostic| diagnostic.range)
            .collect::<Vec<_>>();

        assert_eq!(
            ranges,
            vec![lsp_types::Range::new(
                lsp_types::Position::new(0, 21),
                lsp_types::Position::new(0, 35),
            )]
        );
    }

    #[test]
    fn test_issue_250() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            --- @class A
            --- @field field any
            local A = {}

            function A:method()
            pcall(function()
                return self.field
            end)
            end
            "#
        ));
    }

    #[test]
    fn test_guarded_undefined_global_if_truthy() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if invalidVar then
                print(invalidVar)
            end
            "#
        ));
    }

    #[test]
    fn a_negated_global_used_as_a_value_is_reported() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "lua/autorun/negated_argument.lua",
            r#"
            local T = {}
            function T:Apply() print(not shadowdisable) end
            function T:Read() local shadowdisable = 1 return shadowdisable end
            "#,
            "shadowdisable",
        ));
        assert!(has_undefined_global_name(
            &mut ws,
            "lua/autorun/negated_local.lua",
            "local hidden = not missingFlag\nreturn hidden",
            "missingFlag",
        ));
    }

    #[test]
    fn a_negated_global_tested_by_a_condition_probes_its_presence() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if not optionalAddon or not (optionalOther) then return end
            print(optionalAddon, optionalOther)
            "#
        ));
    }

    /// Codes of the undefined-global diagnostics `content` produces, with every default check on.
    fn undefined_global_codes(ws: &mut VirtualWorkspace, content: &str) -> Vec<String> {
        let file_id = ws.def(content);
        let codes = [
            DiagnosticCode::UndefinedGlobal.get_name().to_string(),
            DiagnosticCode::UndefinedGlobalAssignment
                .get_name()
                .to_string(),
        ];
        ws.analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter_map(|diagnostic| match diagnostic.code {
                Some(NumberOrString::String(code)) if codes.contains(&code) => Some(code),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn test_left_of_or_probes_global_presence() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert_eq!(
            undefined_global_codes(
                &mut ws,
                r#"
                local schemaName = schemaName or { name = "default" }
                local wrapped = (wrapped) or false
                local folder = ((folder or (Schema and Schema.folder)))
                local chained = chained or nil or "fallback"
                "#
            ),
            Vec::<String>::new()
        );
    }

    #[test]
    fn test_a_self_named_probe_leaves_a_later_global_read_strict() {
        let strict = DiagnosticCode::UndefinedGlobal.get_name().to_string();
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert_eq!(
            undefined_global_codes(
                &mut ws,
                r#"
                do local optional = optional or {} end
                optional.run()
                "#
            ),
            [strict]
        );
    }

    #[test]
    fn test_or_probe_into_a_differently_named_local_keeps_the_assignment_warning() {
        let assignment = DiagnosticCode::UndefinedGlobalAssignment
            .get_name()
            .to_string();
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert_eq!(
            undefined_global_codes(
                &mut ws,
                r#"
                local schema = missingSchema or { name = "default" }
                "#
            ),
            [assignment]
        );
    }

    #[test]
    fn test_or_probe_exempts_only_the_tested_name() {
        let strict = DiagnosticCode::UndefinedGlobal.get_name().to_string();
        let assignment = DiagnosticCode::UndefinedGlobalAssignment
            .get_name()
            .to_string();
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(
            undefined_global_codes(
                &mut ws,
                r#"
                local folder = missingMember.folder or "fallback"
                "#
            )
            .contains(&strict)
        );
        assert!(
            undefined_global_codes(
                &mut ws,
                r#"
                local value = missingCall() or 1
                "#
            )
            .contains(&strict)
        );
        assert_eq!(
            undefined_global_codes(
                &mut ws,
                r#"
                local imported = missingImport
                "#
            ),
            [assignment]
        );
        assert!(
            undefined_global_codes(
                &mut ws,
                r#"
                local probed = missingLater or 1
                missingLater.run()
                "#
            )
            .contains(&strict)
        );
    }

    #[test]
    fn test_guarded_undefined_global_if_isvalid() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            ---@class Entity

            ---@param value any
            ---@return TypeGuard<Entity>
            function _G.IsValid(_) end

            if IsValid(entMaybe) then
                local result = entMaybe + 1
            end
            "#
        ));
    }

    #[test]
    fn test_guarded_undefined_global_if_double_not_truthy() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if not not invalidVar then
                print(invalidVar)
            end
            "#
        ));
    }

    #[test]
    fn test_guarded_undefined_global_if_isvalid_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            ---@class Entity

            ---@param value any
            ---@return TypeGuard<Entity>
            function _G.IsValid(_) end

            local is_valid = IsValid
            if is_valid(entMaybe) then
                local result = entMaybe + 1
            end
            "#
        ));
    }

    #[test]
    fn test_guard_clause_not_global_suppresses_following_uses() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            local function ShouldAlwaysSit(ply)
                if not ms then return end
                if not ms.GetTheaterPlayers then return end

                print(ms.GetTheaterPlayers)
            end
            "#
        ));
    }

    #[test]
    fn test_guard_clause_not_compound_and_suppresses_following_uses() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_sv/wire.lua",
            r#"
            module("sf_wire", package.seeall)

            return function(instance)
                if not (WireLib and WireLib.CreateInputs) then return end

                instance:AddHook("initialize", function()
                    WireLib.CreateInputs()
                end)
            end
            "#,
            "WireLib",
        ));
    }

    #[test]
    fn test_top_level_guard_clause_not_global_suppresses_later_direct_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if not MR then return end

            print(MR)
            "#
        ));
    }

    #[test]
    fn test_top_level_guard_clause_not_global_suppresses_later_function_body_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if not MR then return end

            local function later_use()
                print(MR)
            end

            later_use()
            "#
        ));
    }

    #[test]
    fn test_guard_clause_istable_global_suppresses_following_uses() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            local function ShouldAlwaysSit2()
                if not istable(ms) then return end
                if not ms.GetTheaterPlayers then return end

                print(ms.GetTheaterPlayers)
            end
            "#,
            "ms",
        ));
    }

    #[test]
    fn test_helper_continuation_guard_not_isstring_suppresses_later_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            function _G.isstring(_) end

            if not isstring(testVar) then return end

            print(testVar)
            "#
        ));
    }

    /// A guard that returns when the global is present still tests it.
    #[test]
    fn test_guard_clause_that_implies_falsy_still_tests_the_global() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobalAssignment,
            r#"
            if invalidVar then
                return
            end

            print(invalidVar)
            "#
        ));
    }

    #[test]
    fn test_top_level_guard_clause_with_elseif_suppresses_later_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if not MR then
                return
            elseif true then
            end

            print(MR)
            "#
        ));
    }

    #[test]
    fn test_top_level_guard_clause_with_else_suppresses_later_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if not MR then
                return
            else
                local _ = true
            end

            print(MR)
            "#
        ));
    }

    #[test]
    fn test_continuation_guard_that_cleans_up_before_returning_suppresses_later_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "lua/autorun/client/cl_pac_update.lua",
            r#"
            local function update(stop)
                if not pac then
                    stop()
                    return
                end

                print(pac.LocalPlayer)
            end
            "#,
            "pac",
        ));
    }

    /// A test without an exit still tests the global.
    #[test]
    fn test_top_level_not_guard_without_early_return_still_tests_the_global() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobalAssignment,
            r#"
            if not MR then
                local _ = true
            elseif true then
            end

            print(MR)
            "#
        ));
    }

    #[test]
    fn test_truthy_if_guard_does_not_apply_to_else_scope() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let content = r#"
            if testVarThen then
                print(testVarThen)
            else
                print(testVarElse)
            end
        "#;

        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            content,
            "testVarThen",
        ));
        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "test.lua",
            content,
            "testVarElse",
        ));
    }

    /// A `~= nil` comparison tests the global whichever branch runs.
    #[test]
    fn test_top_level_guard_clause_not_equal_nil_still_tests_the_global() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobalAssignment,
            r#"
            if MR ~= nil then
                return
            end

            print(MR)
            "#
        ));
    }

    #[test]
    fn test_top_level_guard_clause_equal_nil_suppresses_later_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if MR == nil then
                return
            end

            print(MR)
            "#
        ));
    }

    #[test]
    fn test_top_level_guard_clause_nil_equal_name_suppresses_later_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if nil == MR then
                return
            end

            print(MR)
            "#
        ));
    }

    #[test]
    fn test_top_level_guard_suppresses_undefined_global_only_not_other_diagnostics() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let content = r#"
            ---@class MRPlyType
            ---@field GetFirstSpawn integer

            ---@class MRType
            ---@field Ply MRPlyType

            if not MR then return end
            ---@cast MR MRType

            MR.Ply:GetFirstSpawn(1)
        "#;

        assert!(!has_undefined_global_name(
            &mut ws, "test.lua", content, "MR"
        ));
        assert!(has_diagnostic(
            &mut ws,
            "test.lua",
            content,
            DiagnosticCode::CallNonCallable,
        ));
    }

    #[test]
    fn test_continuation_guard_scope_before_and_after_guard() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let content = r#"
            function OtherTestFunction()
                print(testVarBefore)
            end

            print(testVarBefore)

            if not testVarAfter then return end

            print(testVarAfter)

            function FinalTestFunction()
                print(testVarAfter)
            end
        "#;

        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "test.lua",
            content,
            "testVarBefore",
        ));
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            content,
            "testVarAfter",
        ));
    }

    #[test]
    fn test_unguarded_undefined_global_still_reports() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedGlobalAssignment,
            r#"
            print(invalidVar)
            "#
        ));
    }

    #[gtest]
    fn scripted_plugin_scope_should_not_report_undefined_global_for_plugin() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("plugins/**")]);
        ws.update_emmyrc(emmyrc);

        assert!(!has_diagnostic(
            &mut ws,
            "plugins/vehicles/sh_plugin.lua",
            r#"
            PLUGIN.Name = "Vehicles"

            function PLUGIN:OnLoad()
            end
            "#,
            DiagnosticCode::UndefinedGlobal,
        ));
    }

    #[gtest]
    fn scripted_entity_scope_should_not_depend_on_global_ent_definition() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);

        assert!(!has_diagnostic(
            &mut ws,
            "lua/entities/sent_test/init.lua",
            r#"
            ENT.Type = "anim"

            function ENT:Initialize()
            end
            "#,
            DiagnosticCode::UndefinedGlobal,
        ));
    }

    #[gtest]
    fn non_scripted_scope_should_still_report_undefined_global_for_plugin() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("plugins/**")]);
        ws.update_emmyrc(emmyrc);

        assert!(has_diagnostic(
            &mut ws,
            "lua/autorun/sh_plugin.lua",
            r#"
            PLUGIN.Name = "Vehicles"
            "#,
            DiagnosticCode::UndefinedGlobal,
        ));
    }

    #[test]
    fn test_guarded_global_with_index_expr_and_condition() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        // Pattern: if ctp and ctp.Disable then ... end
        // The base name 'ctp' should be guarded when accessed within the if block
        // check_code_for returns true when NO diagnostics are found
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedGlobal,
            r#"
            if ctp and ctp.Disable then
                print(ctp)
            end
            "#
        ));
    }

    #[test]
    fn test_short_circuit_and_guards_rhs_global_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "lua/entities/starfall_processor/init.lua",
            r#"
            function ENT:PreEntityCopy()
                local info = WireLib and WireLib.BuildDupeInfo(self) or {}
            end
            "#,
            "WireLib",
        ));
    }

    #[test]
    fn test_short_circuit_and_lhs_optional_global_probe_is_silent() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            local enabled = OptionalAddon and true
            "#,
            "OptionalAddon",
        ));
    }

    #[test]
    fn test_short_circuit_and_does_not_guard_unrelated_rhs_global() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            local info = WireLib and OtherLib.BuildDupeInfo(self) or {}
            "#,
            "OtherLib",
        ));
    }

    #[test]
    fn test_derma_define_control_panel_not_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        // TestPanel should NOT be reported as undefined global after derma.DefineControl
        assert!(!has_undefined_global_name(
            &mut ws,
            "lua/vgui/test_panel.lua",
            r#"
            local PANEL = {}
            function PANEL:Init() end
            derma.DefineControl("TestPanel", "Description", PANEL, "DFrame")
            -- Access the panel global - should not be undefined
            local x = TestPanel
            "#,
            "TestPanel"
        ));
    }
    #[gtest]
    fn test_undefined_global_suppressed_in_assignment_rhs() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"mysqlOO = mysqloo"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_suppressed_in_local_assignment_rhs() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"local x = mysqloo"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_suppressed_in_or_fallback() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"mysqlOO = mysqloo or {}"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_suppressed_in_or_chain_both_undefined() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"local x = mysqloo or tmysql"#,
            "mysqloo",
        ));
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"local x = mysqloo or tmysql"#,
            "tmysql",
        ));
    }

    #[gtest]
    fn test_undefined_global_suppressed_in_paren_wrapped_or() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"a = (mysqloo) or {}"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_still_reported_for_call() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"mysqloo()"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_still_reported_for_index() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"mysqloo.connect"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_still_reported_for_index_in_assignment() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"a = mysqloo.connect"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_still_reported_for_or_result_indexed() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"a = (mysqloo or tmysql).connect"#,
            "mysqloo",
        ));
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"a = (mysqloo or tmysql).connect"#,
            "tmysql",
        ));
    }

    #[gtest]
    fn test_undefined_global_still_reported_for_call_in_or_rhs() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"a = mysqloo or tmysql.connect()"#,
            "tmysql",
        ));
    }

    #[gtest]
    fn test_undefined_global_still_reported_for_arithmetic() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"a = mysqloo + 1"#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_undefined_global_direct_argument_uses_argument_diagnostic() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let content = r#"
        local function foo(_) end
        foo(mysqloo)
        "#;

        assert!(has_diagnostic(
            &mut ws,
            "test.lua",
            content,
            DiagnosticCode::UndefinedGlobalAssignment,
        ));
        assert!(!has_undefined_global_name(
            &mut ws, "test.lua", content, "mysqloo"
        ));
    }

    #[gtest]
    fn test_undefined_global_parenthesized_direct_argument_uses_argument_diagnostic() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let content = r#"
        local function foo(_) end
        foo((mysqloo))
        "#;

        assert!(has_diagnostic(
            &mut ws,
            "test.lua",
            content,
            DiagnosticCode::UndefinedGlobalAssignment,
        ));
        assert!(!has_undefined_global_name(
            &mut ws, "test.lua", content, "mysqloo"
        ));
    }

    #[gtest]
    fn test_undefined_global_nested_argument_keeps_undefined_global_code() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let content = r#"
        local fallback = 1
        local function foo(_) end
        foo(mysqloo or fallback)
        "#;

        assert!(has_undefined_global_name(
            &mut ws, "test.lua", content, "mysqloo"
        ));
        assert!(!has_diagnostic(
            &mut ws,
            "test.lua",
            content,
            DiagnosticCode::UndefinedGlobalAssignment,
        ));
    }

    #[gtest]
    fn test_undefined_global_call_prefix_is_not_argument_diagnostic() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let content = r#"mysqloo()"#;

        assert!(has_undefined_global_name(
            &mut ws, "test.lua", content, "mysqloo"
        ));
        assert!(!has_diagnostic(
            &mut ws,
            "test.lua",
            content,
            DiagnosticCode::UndefinedGlobalAssignment,
        ));
    }

    /// Regression: `if not X.Y or X.Y < N then` should guard *all* occurrences of
    /// the index-expr base `X` inside the condition, not just the first. Previously,
    /// `collect_truthy_guarded_names` only descended into known logical/equality
    /// operators, so the second `X.Y` (under `<`) leaked an undefined-global
    /// diagnostic.
    #[gtest]
    fn test_indexed_global_in_comparison_under_or_is_guarded() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if not tmysql.Version or tmysql.Version < 4.1 then
                print("old")
            end
            "#,
            "tmysql",
        ));
    }

    /// Same idea but with `and` chaining different comparison ops.
    #[gtest]
    fn test_indexed_global_in_chained_comparisons_is_guarded() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if tmysql.Version >= 4.1 and tmysql.Version < 5.0 then
                print("ok")
            end
            "#,
            "tmysql",
        ));
    }

    /// Same idea, but the indexed access is the operand of an arithmetic op.
    /// Indexing implies the prefix is non-nil, so we should guard the prefix.
    #[gtest]
    fn test_indexed_global_in_arithmetic_is_guarded() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if tmysql.Count + 1 > 0 then
                print("ok")
            end
            "#,
            "tmysql",
        ));
    }

    /// A bare NameExpr under an arithmetic op is NOT a guard - reading
    /// `mysqloo + 1` doesn't imply `mysqloo` is defined; in Lua it would error.
    /// We must not over-eagerly suppress diagnostics for naked names.
    #[gtest]
    fn test_bare_global_in_arithmetic_is_still_reported() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if mysqloo + 1 > 0 then
                print("ok")
            end
            "#,
            "mysqloo",
        ));
    }

    #[gtest]
    fn test_nested_indexed_global_in_if_condition_is_guarded() {
        // `foo.bar.baz` — the outer IndexExpr's prefix is itself an IndexExpr,
        // so the guard must recurse to reach the deepest base name (`foo`).
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if foo.bar.baz then
                print("ok")
            end
            "#,
            "foo",
        ));
    }

    #[gtest]
    fn test_nested_indexed_global_in_comparison_is_guarded() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if not foo.bar.baz or foo.bar.baz < 4.1 then
                print("ok")
            end
            "#,
            "foo",
        ));
    }

    #[gtest]
    fn test_nested_indexed_global_in_method_call_is_guarded() {
        // `foo.bar:baz()` under a comparison — prefix walk must descend through
        // the CallExpr and the nested IndexExpr to reach `foo`.
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if foo.bar:baz() < 1 then
                print("ok")
            end
            "#,
            "foo",
        ));
    }

    /// Regression: `local x = UNDEF` and `x = UNDEF` are silent uses (the
    /// nil simply gets bound) so they should be reported as the demoted
    /// `UndefinedGlobalAssignment` warning, not the strict `UndefinedGlobal`
    /// error. Previously only direct call args were demoted.
    #[test]
    fn assignment_rhs_undefined_global_demoted_to_assignment_code() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "assign.lua",
            r#"
            local _ = UNDEF_LOCAL
            "#,
            "UNDEF_LOCAL",
        ));

        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "assign2.lua",
            r#"
            multistatements = CLIENT_MULTI_STATEMENTS
            "#,
            "CLIENT_MULTI_STATEMENTS",
        ));

        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "tablefield.lua",
            r#"
            local t = { k = SOME_UNDEF }
            "#,
            "SOME_UNDEF",
        ));
    }

    /// Regression: assignment-RHS undefined globals must NOT be reported under
    /// the strict `UndefinedGlobal` (Error) code — that demotion is the whole
    /// point of `UndefinedGlobalAssignment`.
    #[test]
    fn assignment_rhs_undefined_global_does_not_fire_strict_code() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "assign.lua",
            r#"
            local _ = UNDEF_LOCAL
            x = UNDEF_GLOBAL
            "#,
            "UNDEF_LOCAL",
        ));
    }

    /// Index/call/arith uses must keep firing the strict `UndefinedGlobal`
    /// error code — only silent reads (call arg, assignment RHS) get demoted.
    #[test]
    fn index_and_call_undefined_global_remain_strict_code() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "index.lua",
            r#"
            local _ = UNDEF_X.field
            "#,
            "UNDEF_X",
        ));

        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws,
            "call.lua",
            r#"
            UNDEF_FN()
            "#,
            "UNDEF_FN",
        ));
    }

    /// Regression: the `if X.Y < N then ... else USE(X) end` else-branch must
    /// also see `X` widened to Any — evaluating `X.Y` in the condition implies
    /// `X` is non-nil regardless of which branch we take.
    #[gtest]
    fn test_indexed_global_in_comparison_guards_false_branch_too() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if tmysql.Version < 4.1 then
                tmysql.Connect()
            else
                tmysql.Other()
            end
            "#,
            "tmysql",
        ));
    }

    #[test]
    fn test_sf_require_wrapper_suppresses_xinput_access_across_files() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              if util.IsBinaryModuleInstalled(name) then
                local ok, err = pcall(require, name)
                if ok then
                  return true
                else
                  ErrorNoHalt(err .. "\n")
                  return false
                end
              end
              return false
            end
            "#,
        );

        assert!(!has_any_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            if not SF.Require("xinput") then return function() end end
            xinput.getState()
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_dot_index_continuation_guard_allows_late_access() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              if util.IsBinaryModuleInstalled(name) then
                local ok, err = pcall(require, name)
                if ok then
                  return true
                else
                  ErrorNoHalt(err .. "\n")
                  return false
                end
              end
              return false
            end
            "#,
        );

        assert!(!has_any_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput_guard.lua",
            r#"
            function GetInputState()
                if not SF.Require("xinput") then
                    return function() end
                end

                return xinput.getState()
            end
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_does_not_suppress_use_before_guard() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              if util.IsBinaryModuleInstalled(name) then
                local ok, err = pcall(require, name)
                if ok then
                  return true
                else
                  ErrorNoHalt(err .. "\n")
                  return false
                end
              end
              return false
            end
            "#,
        );

        assert!(has_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            xinput.getState()
            if not SF.Require("xinput") then return function() end end
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_is_binary_module_installed_check_only_does_not_suppress() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              if util.IsBinaryModuleInstalled(name) then
                return true
              end
              return false
            end
            "#,
        );

        assert!(has_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            if not SF.Require("xinput") then return function() end end
            xinput.getState()
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_unconditional_true_after_pcall_does_not_suppress() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              local ok = pcall(require, name)
              return true
            end
            "#,
        );

        assert!(has_any_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            if not SF.Require("xinput") then return function() end end
            xinput.getState()
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_mutated_pcall_ok_does_not_suppress() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              local ok = pcall(require, name)
              ok = true
              if ok then
                return true
              end
              return false
            end
            "#,
        );

        assert!(has_any_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            if not SF.Require("xinput") then return function() end end
            xinput.getState()
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_util_binary_module_installed_check_alone_does_not_suppress_xinput() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(has_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            if util.IsBinaryModuleInstalled("xinput") then
                xinput.getState()
            end
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_non_literal_module_name_is_not_a_guard() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              if util.IsBinaryModuleInstalled(name) then
                local ok, err = pcall(require, name)
                if ok then
                  return true
                else
                  ErrorNoHalt(err .. "\n")
                  return false
                end
              end
              return false
            end
            "#,
        );

        assert!(has_any_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            local modname = "xinput"
            if not SF.Require(modname) then return function() end end
            xinput.getState()
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_truthy_clause_guard_suppresses_xinput() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              if util.IsBinaryModuleInstalled(name) then
                local ok, err = pcall(require, name)
                if ok then
                  return true
                else
                  ErrorNoHalt(err .. "\n")
                  return false
                end
              end
              return false
            end
            "#,
        );

        assert!(!has_any_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            if SF.Require("xinput") then
                xinput.getState()
            end
            "#,
            "xinput",
        ));
    }

    #[test]
    fn test_sf_require_short_circuit_and_does_not_warn_xinput() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/starfall/libs_cl/sf_require.lua",
            r#"
            SF = {}

            function SF.Require(name)
              if util.IsBinaryModuleInstalled(name) then
                local ok, err = pcall(require, name)
                if ok then
                  return true
                else
                  ErrorNoHalt(err .. "\n")
                  return false
                end
              end
              return false
            end
            "#,
        );

        assert!(!has_any_undefined_global_name(
            &mut ws,
            "lua/starfall/libs_cl/xinput.lua",
            r#"
            SF.Require("xinput") and xinput.getState()
            "#,
            "xinput",
        ));
    }

    /// Short-circuit guard: in `if a and tmysql.Version then T else F end`,
    /// the *else* branch is reached when `a` is falsy, in which case
    /// `tmysql.Version` was never evaluated. We must NOT widen `tmysql` in
    /// the else branch, so a use there should still report undefined-global.
    /// (The true branch is fine — both operands evaluated.)
    #[gtest]
    fn test_short_circuit_and_does_not_widen_in_false_branch() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "and_true.lua",
            r#"
            local a = true
            if a and tmysql.Version then
                tmysql.Connect()
            end
            "#,
            "tmysql",
        ));

        let mut ws2 = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_name(
            &mut ws2,
            "and_false.lua",
            r#"
            local a = true
            if a and tmysql.Version then
            else
                tmysql.Other()
            end
            "#,
            "tmysql",
        ));
    }

    /// Regression: table-constructor field values reached via `or`/`and` must
    /// be demoted to the warning code, not the strict error code. Previously
    /// only direct names (`{ k = UNDEF }`) were demoted.
    #[test]
    fn table_field_or_chain_undefined_global_demoted() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(!has_undefined_global_name(
            &mut ws,
            "tablefield_or.lua",
            r#"
            local t = { k = ModA or ModB }
            "#,
            "ModA",
        ));

        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "tablefield_or2.lua",
            r#"
            local t = { k = ModA or ModB }
            "#,
            "ModA",
        ));
    }

    /// Self-shadow `local foo = foo` outside legacy `module(...,seeall)` files
    /// is no longer fully silenced — typos surface as the demoted
    /// `UndefinedGlobalAssignment` warning so users still see them.
    #[gtest]
    fn test_self_shadow_outside_legacy_module_demoted_not_silenced() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "self_shadow_typo.lua",
            r#"
            local typoo = typoo
            "#,
            "typoo",
        ));
    }

    // -----------------------------------------------------------------------
    // Metadata-driven guard recognition tests
    // -----------------------------------------------------------------------

    /// A custom global guard function (not named `IsValid`) with TypeGuard
    /// return metadata should suppress undefined-global for its argument.
    #[gtest]
    fn test_custom_annotated_global_guard_suppresses_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Entity

            ---@param value any
            ---@return TypeGuard<Entity>
            function IsEntityValid(value) end
            "#,
        );

        // IsEntityValid(UNDEF) should guard UNDEF just like IsValid would.
        // Use an operation context inside the guarded branch so the suppression must
        // come from TypeGuard metadata, not from a plain-read or print call path.
        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if IsEntityValid(someUndefined) then
                local result = someUndefined + 1
            end
            "#,
            "someUndefined",
        ));
    }

    /// A function with the same spelling as a guard but WITHOUT TypeGuard
    /// metadata should NOT suppress undefined-global when used outside
    /// a conditional context (e.g., as a standalone expression).
    #[gtest]
    fn test_unannotated_guard_spelling_does_not_suppress_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@param value any
            ---@return boolean
            function IsValid(value) end
            "#,
        );

        // IsValid without TypeGuard metadata should NOT guard its argument.
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if IsValid(someUndefined) then
                local result = someUndefined + 1
            end
            "#,
            "someUndefined",
        ));
    }

    /// A local shadow of a guard function should NOT suppress undefined-global
    /// because the local doesn't carry the TypeGuard metadata.
    #[gtest]
    fn test_local_shadow_of_guard_does_not_suppress_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Entity

            ---@param value any
            ---@return TypeGuard<Entity>
            function IsValid(value) end
            "#,
        );

        // Local shadow without TypeGuard metadata should NOT guard its argument.
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            local IsValid = function(x) return x ~= nil end
            if IsValid(someUndefined) then
                local result = someUndefined + 1
            end
            "#,
            "someUndefined",
        ));
    }

    const OVERRIDE_FILE: &str = "lua/autorun/sh_validity_override.lua";
    const OVERRIDE_WITH_UNKNOWN_RESULT: &str = r#"
        function IsValid(object)
            if not object then return false end
            if object == NULL then return false end
            local func = object.IsValid
            if not func then return false end
            return func(object)
        end
    "#;

    fn workspace_with_library_validity_guard() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);
        ws.def_file(
            "library/globals.lua",
            r#"
            ---@meta
            NULL = {}
            ---@param value any
            ---@return TypeGuard<any>
            function IsValid(value) end
            "#,
        );
        ws
    }

    #[test]
    fn documented_override_guard_does_not_hide_a_missing_global() {
        let mut ws = workspace_with_library_validity_guard();
        ws.def_file(OVERRIDE_FILE, OVERRIDE_WITH_UNKNOWN_RESULT);
        let caller = r#"
            if IsValid(physicsObject) then
                physicsObject:EnableMotion(false)
            end
        "#;
        assert!(has_undefined_global_name(
            &mut ws,
            "lua/autorun/sh_caller.lua",
            caller,
            "physicsObject"
        ));
        assert!(has_undefined_global_assignment_name(
            &mut ws,
            "lua/autorun/sh_caller.lua",
            caller,
            "physicsObject"
        ));
    }

    #[test]
    fn documented_override_guard_respects_explicit_annotations_and_revert() {
        use crate::LuaType;

        let mut ws = workspace_with_library_validity_guard();
        let caller = r#"
            Result = IsValid(nil)
            if IsValid(physicsObject) then
                physicsObject:EnableMotion(false)
            end
        "#;
        let file_id = ws.def_file("lua/autorun/sh_caller.lua", caller);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedGlobal);
        let has_missing_global = |ws: &VirtualWorkspace| {
            ws.analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap()
                .iter()
                .any(|diagnostic| {
                    diagnostic
                        .message
                        .contains("undefined global variable: physicsObject")
                })
        };
        assert!(
            !has_missing_global(&ws),
            "the documented guard remains trusted"
        );

        ws.def_file(OVERRIDE_FILE, OVERRIDE_WITH_UNKNOWN_RESULT);
        assert_eq!(ws.expr_ty("Result"), LuaType::Boolean);
        assert!(
            has_missing_global(&ws),
            "an unresolved override does not promise a guard"
        );

        let explicit_guard = format!(
            "---@return TypeGuard<any>\n{}",
            OVERRIDE_WITH_UNKNOWN_RESULT.trim_start()
        );
        ws.def_file(OVERRIDE_FILE, &explicit_guard);
        assert!(
            !has_missing_global(&ws),
            "the override can explicitly declare a guard"
        );

        ws.def_file(OVERRIDE_FILE, OVERRIDE_WITH_UNKNOWN_RESULT);
        assert!(
            has_missing_global(&ws),
            "revert must discard the explicit guard"
        );
        let uri = ws.virtual_url_generator.new_uri(OVERRIDE_FILE);
        ws.analysis.update_file_by_uri(&uri, None);
        assert!(
            !has_missing_global(&ws),
            "removing the override restores the library guard"
        );
    }

    // -----------------------------------------------------------------------
    // Colon-call self-guard branch tests
    // -----------------------------------------------------------------------

    /// A colon-call whose method has NO guard metadata should not suppress
    /// undefined-global for the receiver.
    #[gtest]
    fn test_colon_call_no_guard_metadata_does_not_suppress_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Entity
            ---@return number
            function Entity:GetHealth() end
            "#,
        );

        // `entMaybe` is undefined (`any` type). `Entity:GetHealth` carries no
        // guard metadata.  The colon-call branch must not suppress the receiver.
        assert!(has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if entMaybe:GetHealth() then
                local result = entMaybe + 1
            end
            "#,
            "entMaybe",
        ));
    }

    /// Real `Entity:IsValid` annotation shape (`self_guard` plus `return_cast self`)
    /// should suppress undefined-global for the receiver in operation context.
    #[gtest]
    fn test_colon_call_real_isvalid_shape_suppresses_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@attribute self_guard(member: string)

            ---@class Entity

            ---@return boolean
            ---@return_cast self Entity
            ---@[self_guard("gmod.entity")]
            function Entity:IsValid() end
            "#,
        );

        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if entMaybe:IsValid() then
                local result = entMaybe + 1
            end
            "#,
            "entMaybe",
        ));
    }

    /// A custom method with only `self_guard` metadata should suppress
    /// undefined-global for the receiver; no method name spelling is special.
    #[gtest]
    fn test_colon_call_self_guard_only_suppresses_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@attribute self_guard(member: string)

            ---@class Entity

            ---@return boolean
            ---@[self_guard("gmod.entity")]
            function Entity:IsAlive() end
            "#,
        );

        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if entMaybe:IsAlive() then
                local result = entMaybe + 1
            end
            "#,
            "entMaybe",
        ));
    }

    /// A custom method with only `return_cast self` metadata should suppress
    /// undefined-global for the receiver.
    #[gtest]
    fn test_colon_call_return_cast_self_only_suppresses_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Entity

            ---@return_cast self Entity
            ---@return boolean
            function Entity:IsValid() end
            "#,
        );

        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if entMaybe:IsValid() then
                local result = entMaybe + 1
            end
            "#,
            "entMaybe",
        ));
    }

    /// A custom method returning `TypeGuard<T>` should also suppress
    /// undefined-global for the receiver in colon-call guard position.
    #[gtest]
    fn test_colon_call_typeguard_return_suppresses_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Entity

            ---@return TypeGuard<Entity>
            function Entity:IsEntity() end
            "#,
        );

        assert!(!has_undefined_global_name(
            &mut ws,
            "test.lua",
            r#"
            if entMaybe:IsEntity() then
                local result = entMaybe + 1
            end
            "#,
            "entMaybe",
        ));
    }

    #[test]
    fn schema_globals_are_available_without_framework_configuration() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        assert!(!has_undefined_global_name(
            &mut ws,
            "gamemodes/framework-base/gamemode/core/sh_data.lua",
            r#"
            print(Schema)
            print(SCHEMA)
            "#,
            "Schema",
        ));
        assert!(!has_undefined_global_name(
            &mut ws,
            "gamemodes/framework-base/gamemode/core/sh_data.lua",
            r#"
            print(Schema)
            print(SCHEMA)
            "#,
            "SCHEMA",
        ));

        assert!(!has_undefined_global_name(
            &mut ws,
            "gamemodes/example-rp/schema/sh_schema.lua",
            r#"
            Schema.name = "Example RP"
            SCHEMA.author = "Example Framework"
            function Schema:PlayerSpawn(client) end
            "#,
            "Schema",
        ));
        assert!(!has_undefined_global_name(
            &mut ws,
            "gamemodes/example-rp/schema/sh_schema.lua",
            r#"
            Schema.name = "Example RP"
            SCHEMA.author = "Example Framework"
            function Schema:PlayerSpawn(client) end
            "#,
            "SCHEMA",
        ));

        ws.def_file(
            "gamemodes/example-rp/schema/sh_schema.lua",
            r#"
            Schema.name = "Example RP"
            SCHEMA.author = "Example Framework"
            "#,
        );
        assert!(!has_undefined_global_name(
            &mut ws,
            "gamemodes/example-rp/gamemode/shared.lua",
            r#"
            print(Schema.name)
            print(SCHEMA.author)
            "#,
            "Schema",
        ));
        assert!(!has_undefined_global_name(
            &mut ws,
            "gamemodes/example-rp/gamemode/shared.lua",
            r#"
            print(Schema.name)
            print(SCHEMA.author)
            "#,
            "SCHEMA",
        ));
    }
    /// A global the file tests for a value is defined throughout that file.
    #[test]
    fn a_global_the_file_tests_for_a_value_is_defined_throughout_it() {
        for (name, content) in [
            (
                "pac",
                r#"
                local function attach(client) pac.SetupENT(client) end
                local function think() if not pac then return end end
                "#,
            ),
            (
                "evolve",
                r#"
                local function detect() if evolve and evolve.Ban then return "evolve" end end
                local ban = function(ply) evolve:Ban(ply) end
                "#,
            ),
            (
                "mysqloo",
                r#"
                local function connect() if not istable(mysqloo) then require("mysqloo") end end
                local function query() return mysqloo.OPTION_NAMED_FIELDS end
                "#,
            ),
            (
                "ULib",
                r#"
                local kick = ULib.kick
                local found = ULib ~= nil
                "#,
            ),
            (
                "pace",
                r#"
                local found = (nil) == pace
                pace.Open()
                "#,
            ),
            (
                "wire",
                r#"
                local function attach() wire.Link() end
                if not predicates.isTable(wire) then return end
                "#,
            ),
        ] {
            let mut ws = VirtualWorkspace::new_with_init_std_lib();
            ws.def_file(
                "lua/includes/extensions/util.lua",
                "---@param value any\n---@return TypeGuard<table>\nfunction istable(value) end\npredicates = {}\n---@param value any\n---@return TypeGuard<table>\nfunction predicates.isTable(value) end\n",
            );
            assert!(
                !has_undefined_global_name(&mut ws, "lua/autorun/sh_optional.lua", content, name),
                "{name}"
            );
        }
    }

    /// Only a same-file test of the global itself makes it defined.
    #[test]
    fn a_global_its_file_does_not_test_for_a_value_is_still_undefined() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/autorun/sh_detect.lua",
            "local function detect() return pac ~= nil end\n",
        );
        assert!(has_undefined_global_name(
            &mut ws,
            "lua/autorun/sh_use.lua",
            "pac.SetupENT()\n",
            "pac",
        ));

        for content in [
            "local enabled = true\nlocal alias = enabled and pac\npac.SetupENT()\n",
            "if pac.Enabled then print(1) end\npac.SetupENT()\n",
            "local function f() local pac = {} if pac then print(1) end end\npac.SetupENT()\n",
        ] {
            let mut ws = VirtualWorkspace::new_with_init_std_lib();
            assert!(
                has_undefined_global_name(&mut ws, "lua/autorun/sh_use.lua", content, "pac"),
                "{content}"
            );
        }
    }

    #[test]
    fn disabling_undefined_global_covers_its_assignment_form() {
        let mut ws = VirtualWorkspace::new();
        for code in [
            "---@diagnostic disable: undefined-global\nlocal a = Foo",
            "---@diagnostic disable-next-line: undefined-global\nlocal a = Foo",
            "local a = Foo ---@diagnostic disable-line: undefined-global",
        ] {
            assert!(
                ws.check_code_for(DiagnosticCode::UndefinedGlobalAssignment, code),
                "{code}"
            );
        }
        assert!(!ws.check_code_for(DiagnosticCode::UndefinedGlobalAssignment, "local a = Foo"));
    }
}
