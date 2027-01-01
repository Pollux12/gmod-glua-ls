#[cfg(test)]
mod tests {
    use crate::{DiagnosticCode, Emmyrc, EmmyrcGmodScriptedClassScopeEntry, VirtualWorkspace};
    use googletest::prelude::*;
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    fn enable_only_realm_mismatch_diagnostics(ws: &mut VirtualWorkspace) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .diagnostics
            .enables
            .push(DiagnosticCode::GmodRealmMismatch);
        emmyrc
            .diagnostics
            .enables
            .push(DiagnosticCode::GmodRealmMismatchHeuristic);
        for diagnostic_code in DiagnosticCode::all().iter() {
            if !matches!(
                diagnostic_code,
                DiagnosticCode::GmodRealmMismatch | DiagnosticCode::GmodRealmMismatchHeuristic
            ) {
                emmyrc.diagnostics.disable.push(*diagnostic_code);
            }
        }
        ws.update_emmyrc(emmyrc);
    }

    fn legacy_scope(pattern: &str) -> EmmyrcGmodScriptedClassScopeEntry {
        EmmyrcGmodScriptedClassScopeEntry::LegacyGlob(pattern.to_string())
    }

    #[gtest]
    fn test_disabled_when_gmod_off() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = false;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/autorun/server/sv_api.lua",
            r#"function ServerOnlyApi() return true end"#,
        );
        let file_id = ws.def_file("lua/autorun/client/cl_test.lua", r#"ServerOnlyApi()"#);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(!diagnostics.iter().any(|diagnostic| diagnostic.code == code));
    }

    #[gtest]
    fn test_reports_when_enabled() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);
        ws.def_file(
            "lua/autorun/server/sv_api.lua",
            r#"function ServerOnlyApi() return true end"#,
        );
        let file_id = ws.def_file("lua/autorun/client/cl_test.lua", r#"ServerOnlyApi()"#);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(diagnostics.iter().any(|diagnostic| diagnostic.code == code));
    }

    /// AddCSLuaFile is a shared function: it can be called from any realm and simply
    /// does nothing on the client. Calling it from a client file must not produce any
    /// realm-misuse diagnostic.
    #[gtest]
    fn test_addcsluafile_no_realm_diagnostic_in_client_file() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let file_id = ws.def_file(
            "lua/autorun/client/cl_test.lua",
            r#"AddCSLuaFile("shared.lua")"#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let misuse_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        let risky_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == misuse_code || d.code == risky_code)
        );
    }

    /// AddCSLuaFile is a shared function: calling it inside an explicit `if CLIENT then`
    /// block must not produce a realm-misuse diagnostic either.
    #[gtest]
    fn test_addcsluafile_no_realm_diagnostic_in_explicit_client_branch() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let file_id = ws.def_file(
            "lua/autorun/sh_test.lua",
            r#"
                if CLIENT then
                    AddCSLuaFile("shared.lua")
                end
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let misuse_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        let risky_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == misuse_code || d.code == risky_code)
        );
    }

    #[gtest]
    fn test_strict_realm_misuse_enabled_by_default() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        let file_id = ws.def_file(
            "lua/autorun/sh_test.lua",
            r#"
                if SERVER then
                    ---@realm server
                    function SuperCoolFunc() return true end
                end

                if CLIENT then
                    SuperCoolFunc()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_reports_strict_mismatch_for_client_calling_server_branch_function() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        let file_id = ws.def_file(
            "lua/autorun/sh_test.lua",
            r#"
                if SERVER then
                    ---@realm server
                    function SuperCoolFunc() return true end
                end

                if CLIENT then
                    SuperCoolFunc()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        let risky_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == risky_code)
        );
    }

    #[gtest]
    fn test_reports_risky_mismatch_for_filename_inferred_realms() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);

        ws.def_file(
            "lua/autorun/server/sv_api.lua",
            r#"
                function ServerOnlyApi()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/client/cl_test.lua",
            r#"
                ServerOnlyApi()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let risky_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == risky_code)
        );
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_risky_mismatch_message_names_the_evidence_for_each_side() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);

        ws.def_file(
            "lua/myaddon/api.lua",
            r#"
                ---@realm server
                function ServerOnlyApi()
                    return true
                end
            "#,
        );
        let file_id = ws.def_file(
            "lua/myaddon/cl_hud.lua",
            r#"
                ServerOnlyApi()
            "#,
        );

        let messages = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();

        assert_that!(
            messages,
            elements_are![eq(
                "Possible realm mismatch: `ServerOnlyApi` is called in client realm (inferred from the file path) but declaration is server (from a @realm annotation)."
            )]
        );
    }

    #[gtest]
    fn test_does_not_report_unknown_realm_when_callsite_has_default_menu_realm() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.default_realm = crate::EmmyrcGmodRealm::Menu;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodUnknownRealm);

        ws.def_file(
            "lua/autorun/sh_decl.lua",
            r#"
                ---@realm server
                function ServerOnlyApi()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/modules/use_api.lua",
            r#"
                ServerOnlyApi()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let unknown_code = Some(NumberOrString::String(
            DiagnosticCode::GmodUnknownRealm.get_name().to_string(),
        ));
        let diagnostic_count = diagnostics
            .iter()
            .filter(|diagnostic| diagnostic.code == unknown_code)
            .count();
        assert_eq!(
            diagnostic_count, 0,
            "file-level realm indexing assigns Menu instead of leaving the callsite Unknown"
        );
    }

    #[gtest]
    fn test_does_not_report_unknown_realm_for_shared_callee() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.default_realm = crate::EmmyrcGmodRealm::Menu;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodUnknownRealm);

        ws.def_file(
            "lua/autorun/sh_decl.lua",
            r#"
                function SharedApi()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/modules/use_api.lua",
            r#"
                SharedApi()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let unknown_code = Some(NumberOrString::String(
            DiagnosticCode::GmodUnknownRealm.get_name().to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == unknown_code)
        );
    }

    #[gtest]
    fn test_prefers_compatible_shared_member_over_client_member() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/client/cl_item.lua",
            r#"
                ITEM = ITEM or {}
                function ITEM:GetBase() return true end
            "#,
        );

        ws.def_file(
            "lua/autorun/sh_item.lua",
            r#"
                ITEM = ITEM or {}
                function ITEM:GetBase() return true end
                function ITEM:GetOwner() return true end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/server/sv_use.lua",
            r#"
                if SERVER then
                    local item = ITEM
                    item:GetBase()
                    item:GetOwner()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_nested_branch_prefers_inner_realm_for_callsite() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        let file_id = ws.def_file(
            "lua/autorun/sh_test.lua",
            r#"
                if SERVER then
                    function ServerOnlyFunc() return true end
                end

                if CLIENT then
                    if SERVER then
                        ServerOnlyFunc()
                    end
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_function_realm_tag_does_not_override_file_realm() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_item.lua",
            r#"
                ITEM = ITEM or {}

                ---@realm client
                function ITEM:ClientOnly()
                    return true
                end

                function ITEM:GetOwner()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/server/sv_use.lua",
            r#"
                if SERVER then
                    local item = ITEM
                    item:GetOwner()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_client_global_call_prefers_shared_decl_over_server_only_override() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_override.lua",
            r#"
                if SERVER then
                    function Color(r, g, b, a)
                        if not r or not g or not b then
                            return nil
                        end

                        return r
                    end
                end
            "#,
        );

        ws.def_file(
            "lua/autorun/sh_shared_color.lua",
            r#"
                function Color(r, g, b, a)
                    return r
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/client/cl_use_color.lua",
            r#"
                local c = Color(255, 255, 255, 255)
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn shared_library_global_survives_client_override_through_local_alias() {
        let mut ws = VirtualWorkspace::new();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);
        ws.analysis
            .add_library_workspace(ws.virtual_url_generator.base.join("library"));
        ws.def_file(
            "library/Global.include.lua",
            r#"
                ---@realm shared
                ---@realm menu
                ---@[call_arg("gmod.load", "include")]
                function include(fileName) end
            "#,
        );
        ws.def_file(
            "addons/pac3/lua/autorun/pac_restart.lua",
            r#"
                if SERVER then return end
                function _G.Reload()
                    local old_include = _G.include
                    local function include(path, ...) return old_include(path, ...) end
                    _G.include = include
                    _G.include = old_include
                end
            "#,
        );
        let loader = ws.def_file(
            "addons/derma_creator/lua/derma_creator/loader.lua",
            r#"
                local include = include
                local runFile = include
                local function load(path)
                    if SERVER then
                        runFile(path)
                        include(path)
                    end
                end
            "#,
        );

        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[loader]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[gtest]
    fn reexport_keeps_the_shared_library_alternative_to_a_client_override() {
        let mut ws = VirtualWorkspace::new();
        enable_only_realm_mismatch_diagnostics(&mut ws);
        ws.analysis
            .add_library_workspace(ws.virtual_url_generator.base.join("library"));
        ws.def_file(
            "library/Global.include.lua",
            "---@realm shared\n---@[call_arg(\"gmod.load\", \"include\")]\nfunction include(path) end",
        );
        ws.def_file(
            "lua/autorun/sh_override.lua",
            "if CLIENT then function include(path) end end",
        );
        ws.def_file(
            "lua/autorun/sh_exports.lua",
            "Exported = include\nForwarded = Exported",
        );
        let caller = ws.def_file(
            "lua/autorun/sh_use.lua",
            "if SERVER then Exported('a.lua') Forwarded('b.lua') end",
        );
        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[caller]);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[gtest]
    fn global_export_preserves_the_target_function_realm() {
        let mut ws = VirtualWorkspace::new();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);
        let file = ws.def_file(
            "lua/autorun/sh_api.lua",
            r#"
                ---@realm client
                function ClientOnly() end
                Exported = ClientOnly
                local run = Exported
                if SERVER then
                    run()
                    Exported()
                end
            "#,
        );

        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[file]);
        assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    }

    #[gtest]
    fn long_local_alias_chain_does_not_change_the_cached_export_realm() {
        let mut ws = VirtualWorkspace::new();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);
        let mut source = String::from(
            "---@realm client\nfunction ClientOnly() end\nExported = ClientOnly\nlocal a1 = Exported\n",
        );
        for i in 2..=10 {
            source.push_str(&format!("local a{i} = a{}\n", i - 1));
        }
        source.push_str("if SERVER then a10() Exported() end");
        let file = ws.def_file("lua/autorun/sh_exports.lua", &source);
        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[file]);
        assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    }

    #[gtest]
    fn shared_export_preserves_the_inferred_client_realm() {
        let mut ws = VirtualWorkspace::new();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);
        ws.def_file("lua/autorun/client/cl_api.lua", "function ClientOnly() end");
        ws.def_file("lua/autorun/sh_exports.lua", "Exported = ClientOnly");
        let server = ws.def_file(
            "lua/autorun/server/sv_use.lua",
            "local run = Exported\nrun()\nExported()",
        );
        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[server]);
        assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    }

    #[gtest]
    fn client_local_shadow_does_not_inherit_the_shared_global_realm() {
        let mut ws = VirtualWorkspace::new();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);
        ws.def_file("lua/autorun/sh_api.lua", "function RunFile(path) end");
        let loader = ws.def_file(
            "lua/autorun/sh_loader.lua",
            r#"
                ---@realm client
                local function RunFile(path) end
                if SERVER then RunFile("test.lua") end
            "#,
        );

        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[loader]);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    }

    #[gtest]
    fn test_client_global_call_falls_back_to_library_shared_decl_when_main_is_server_only() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);

        ws.def_file(
            "library/sh_shared_color.lua",
            r#"
                function Color(r, g, b, a)
                    return r
                end
            "#,
        );

        ws.def_file(
            "lua/autorun/sh_override.lua",
            r#"
                if SERVER then
                    function Color(r, g, b, a)
                        if not r or not g or not b then
                            return nil
                        end

                        return r
                    end
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/client/cl_use_color.lua",
            r#"
                local c = Color(255, 255, 255, 255)
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_reports_strict_mismatch_for_client_calling_gm_method_with_server_annotation() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_gm_decl.lua",
            r#"
                ---@realm server
                function GM:RealmReproOnly()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/sh_gm_call.lua",
            r#"
                if CLIENT then
                    GM:RealmReproOnly()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_reports_strict_mismatch_for_server_calling_gm_method_with_client_annotation() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_gm_decl_client.lua",
            r#"
                ---@realm client
                function GM:PreRender()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/sh_gm_call_server.lua",
            r#"
                if SERVER then
                    GM:PreRender()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_reports_strict_mismatch_for_server_calling_shared_file_annotated_table_method() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_table_method_decl.lua",
            r#"
                testTbl = testTbl or {}

                ---@realm client
                function testTbl:TestMethod()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/sh_table_method_call.lua",
            r#"
                if SERVER then
                    testTbl:TestMethod()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_reports_strict_mismatch_for_server_calling_shared_file_annotated_global_function() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_global_function_decl.lua",
            r#"
                ---@realm client
                function TestFunction()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/sh_global_function_call.lua",
            r#"
                if SERVER then
                    TestFunction()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_redefinition_prefers_explicit_annotation_over_shared_definition() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_redef_shared.lua",
            r#"
                function RealmRedefinitionTarget()
                    return true
                end
            "#,
        );

        ws.def_file(
            "lua/autorun/sh_redef_client.lua",
            r#"
                ---@realm client
                function RealmRedefinitionTarget()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/sh_redef_call.lua",
            r#"
                if SERVER then
                    RealmRedefinitionTarget()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let strict_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == strict_code)
        );
    }

    #[gtest]
    fn test_shared_snapshot_redefinition_uses_global_candidate_realms_not_decl_position_only() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);

        ws.def_file(
            "lua/autorun/sh_snapshot_redef_shared.lua",
            r#"
                function SnapshotRealmRedefinitionTarget()
                    return true
                end
            "#,
        );

        ws.def_file(
            "lua/autorun/sh_snapshot_redef_client.lua",
            r#"
                ---@realm client
                function SnapshotRealmRedefinitionTarget()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/autorun/sh_snapshot_redef_call.lua",
            r#"
                if SERVER then
                    SnapshotRealmRedefinitionTarget()
                end
            "#,
        );

        let snapshots = ws.run_diagnostics_with_shared_snapshots(&[file_id]);
        let strict_code = Some(DiagnosticCode::GmodRealmMismatch.get_name().to_string());
        assert!(
            snapshots
                .iter()
                .any(|snapshot| snapshot.code == strict_code),
            "Expected strict realm mismatch in shared-snapshot diagnostics, got: {:?}",
            snapshots
        );
    }

    #[gtest]
    fn test_reports_risky_mismatch_for_client_calling_annotated_server_ent_method() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);

        ws.def_file(
            "lua/entities/realm_repro_entity/shared.lua",
            r#"
                ---@realm server
                function ENT:ServerRealmOnlyMethod()
                    return true
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/realm_repro_entity/cl_init.lua",
            r#"
                ENT:ServerRealmOnlyMethod()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let risky_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == risky_code)
        );
    }

    /// ENT method defined in server file (init.lua) AND in a CLIENT block of shared.lua.
    /// Calling it from init.lua (server) must NOT produce a realm mismatch because
    /// the server definition is realm-compatible.
    #[gtest]
    fn test_no_mismatch_for_ent_method_defined_in_both_server_and_client_realms() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        // Server file defines the method
        ws.def_file(
            "lua/entities/dual_realm_ent/init.lua",
            r#"
                function ENT:GetFuelAmountUnits()
                    return self.fuelAmount or 0
                end
            "#,
        );

        // Client block in shared.lua also defines the same method
        ws.def_file(
            "lua/entities/dual_realm_ent/shared.lua",
            r#"
                if CLIENT then
                    function ENT:GetFuelAmountUnits()
                        return self:GetNWFloat("fuel", 0)
                    end
                end
            "#,
        );

        // Server file calls the method — should see both candidates
        let file_id = ws.def_file(
            "lua/entities/dual_realm_ent/sv_fuel.lua",
            r#"
                function ENT:ConsumeFuel()
                    local current = self:GetFuelAmountUnits()
                    return current
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        let heuristic_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == mismatch_code || d.code == heuristic_code),
            "Expected no realm mismatch for ENT method defined in both server and client, got: {:?}",
            diagnostics
                .iter()
                .filter(|d| d.code == mismatch_code || d.code == heuristic_code)
                .collect::<Vec<_>>()
        );
    }

    /// Same pattern but calling the method from the client realm — also should be fine
    /// since there's a CLIENT-block definition.
    #[gtest]
    fn test_no_mismatch_for_ent_method_defined_in_both_realms_called_from_client() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def_file(
            "lua/entities/dual_realm_ent2/init.lua",
            r#"
                function ENT:GetFuelAmountUnits()
                    return self.fuelAmount or 0
                end
            "#,
        );

        ws.def_file(
            "lua/entities/dual_realm_ent2/shared.lua",
            r#"
                if CLIENT then
                    function ENT:GetFuelAmountUnits()
                        return self:GetNWFloat("fuel", 0)
                    end
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/dual_realm_ent2/cl_init.lua",
            r#"
                function ENT:Draw()
                    local fuel = self:GetFuelAmountUnits()
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        let heuristic_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == mismatch_code || d.code == heuristic_code),
            "Expected no realm mismatch for ENT method defined in both realms, got: {:?}",
            diagnostics
                .iter()
                .filter(|d| d.code == mismatch_code || d.code == heuristic_code)
                .collect::<Vec<_>>()
        );
    }

    /// Same dual-realm pattern but with a plain global table (not ENT), not in
    /// entity directory. Tests that the issue is not specific to scripted classes.
    #[gtest]
    fn test_no_mismatch_for_global_table_method_defined_in_both_realms() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        // Server file defines the method on a table
        ws.def_file(
            "lua/autorun/server/sv_mylib.lua",
            r#"
                MyLib = MyLib or {}
                function MyLib:GetValue()
                    return self.value or 0
                end
            "#,
        );

        // Client file also defines the same method
        ws.def_file(
            "lua/autorun/client/cl_mylib.lua",
            r#"
                MyLib = MyLib or {}
                function MyLib:GetValue()
                    return self.netValue or 0
                end
            "#,
        );

        // Server file calls the method — should see both definitions
        let file_id = ws.def_file(
            "lua/autorun/server/sv_use_mylib.lua",
            r#"
                local val = MyLib:GetValue()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        let heuristic_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == mismatch_code || d.code == heuristic_code),
            "Expected no realm mismatch for table method defined in both realms, got: {:?}",
            diagnostics
                .iter()
                .filter(|d| d.code == mismatch_code || d.code == heuristic_code)
                .collect::<Vec<_>>()
        );
    }

    #[gtest]
    fn test_no_mismatch_for_entity_owner_call_to_player_method_defined_on_server_and_client() {
        let mut ws = VirtualWorkspace::new();
        enable_only_realm_mismatch_diagnostics(&mut ws);

        ws.def_file(
            "lua/autorun/sh_meta_defs.lua",
            r#"
                ---@class Entity
                ---@class Player : Entity
                ---@class NPC : Entity
                ---@class SWEP

                ---@generic T : table
                ---@param metaName `T`
                ---@return (definition) T
                function _G.FindMetaTable(metaName) end
            "#,
        );

        ws.def_file(
            "lua/autorun/server/sv_networking.lua",
            r#"
                local playerMeta = FindMetaTable("Player")

                function playerMeta:GetLocalVar(key, default)
                    return default
                end
            "#,
        );

        ws.def_file(
            "lua/autorun/server/sv_unrelated.lua",
            r#"
                local npcMeta = FindMetaTable("NPC")

                function npcMeta:UnrelatedServerMethod() end
            "#,
        );

        ws.def_file(
            "lua/autorun/client/cl_networking.lua",
            r#"
                local entityMeta = FindMetaTable("Entity")
                local playerMeta = FindMetaTable("Player")

                function entityMeta:GetNetVar(key, default)
                    return default
                end

                playerMeta.GetLocalVar = entityMeta.GetNetVar
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/weapons/ix_hands.lua",
            r#"
                ---@return Entity
                function SWEP:GetOwner() end

                function SWEP:Think()
                    if SERVER then
                        self:GetOwner():GetLocalVar("bIsHoldingObject", true)
                    end
                end
            "#,
        );

        let snapshots = ws.run_diagnostics_with_shared_snapshots(&[file_id]);
        let heuristic_code = Some(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        );
        let strict_code = Some(DiagnosticCode::GmodRealmMismatch.get_name().to_string());
        assert!(
            !snapshots.iter().any(|diagnostic| {
                diagnostic.code == heuristic_code || diagnostic.code == strict_code
            }),
            "Expected no realm mismatch for an Entity-typed owner call to a Player method available on client and server, got: {:?}",
            snapshots
                .iter()
                .filter(|diagnostic| {
                    diagnostic.code == heuristic_code || diagnostic.code == strict_code
                })
                .collect::<Vec<_>>()
        );
    }

    #[gtest]
    fn test_mismatch_for_entity_owner_call_to_client_only_player_method() {
        let mut ws = VirtualWorkspace::new();
        enable_only_realm_mismatch_diagnostics(&mut ws);

        ws.def_file(
            "lua/autorun/sh_meta_defs.lua",
            r#"
                ---@class Entity
                ---@class Player : Entity
                ---@class SWEP

                ---@generic T : table
                ---@param metaName `T`
                ---@return (definition) T
                function _G.FindMetaTable(metaName) end
            "#,
        );

        ws.def_file(
            "lua/autorun/client/cl_networking.lua",
            r#"
                local entityMeta = FindMetaTable("Entity")
                local playerMeta = FindMetaTable("Player")

                function entityMeta:GetNetVar(key, default)
                    return default
                end

                playerMeta.GetLocalVar = entityMeta.GetNetVar
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/weapons/ix_hands.lua",
            r#"
                ---@return Entity
                function SWEP:GetOwner() end

                function SWEP:Think()
                    if SERVER then
                        self:GetOwner():GetLocalVar("bIsHoldingObject", true)
                    end
                end
            "#,
        );

        let snapshots = ws.run_diagnostics_with_shared_snapshots(&[file_id]);
        let heuristic_code = Some(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        );
        assert!(
            snapshots
                .iter()
                .any(|diagnostic| diagnostic.code == heuristic_code),
            "Expected a realm mismatch when the Player GetLocalVar candidate is client-only, got: {:?}",
            snapshots
        );
    }

    /// A client-file helper class that stores a method *name* and later calls it
    /// dynamically via `self.ent[self.onActivate](self.ent)` must not produce a
    /// realm mismatch: everything involved lives in client files.
    #[gtest]
    fn test_no_mismatch_for_dynamic_string_keyed_method_call_in_client_file() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);

        ws.def_file("lua/autorun/sh_defs.lua", r#"---@class Entity"#);

        // An unrelated server-only file that assigns entity members through a
        // dynamic key. This must not be treated as a server-realm declaration
        // for *other* dynamic-keyed calls elsewhere in the workspace.
        ws.def_file(
            "lua/entities/glide_standalone_turret.lua",
            r#"
                if not SERVER then return end

                ---@param ent Entity
                local function ApplyVars(ent, data)
                    for k, v in pairs(data) do
                        ent[k] = v
                    end
                end
            "#,
        );

        let file_id = ws.def_file(
            "lua/glide/client/ranged_feature.lua",
            r#"
                local RangedFeature = {}
                RangedFeature.__index = RangedFeature

                function CreateRangedFeature(ent)
                    return setmetatable({
                        ent = ent,
                        isActive = false
                    }, RangedFeature)
                end

                function RangedFeature:SetActivateCallback(callback)
                    self.onActivate = callback
                end

                function RangedFeature:Activate()
                    if self.onActivate then
                        self.ent[self.onActivate](self.ent)
                    end
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        let heuristic_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == mismatch_code || d.code == heuristic_code),
            "Expected no realm mismatch for dynamic client-side method dispatch, got: {:?}",
            diagnostics
                .iter()
                .filter(|d| d.code == mismatch_code || d.code == heuristic_code)
                .collect::<Vec<_>>()
        );
    }

    #[gtest]
    fn test_disabled_when_gmod_off_even_if_diagnostic_enabled() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = false;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/autorun/server/sv_api.lua",
            r#"function ServerOnlyApi() return true end"#,
        );
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatch);
        let file_id = ws.def_file("lua/autorun/client/cl_test.lua", r#"ServerOnlyApi()"#);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        assert!(!diagnostics.iter().any(|diagnostic| diagnostic.code == code));

        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let risky_code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == risky_code)
        );
    }

    #[gtest]
    fn test_server_baseclass_call_uses_shared_inherited_method_over_client_override() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("**/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);

        ws.def_file(
            "lua/autorun/sh_entity_defs.lua",
            r#"
                ---@class Entity
                local Entity = {}

                function Entity:Think() end

                ---@class base_gmodentity : Entity
                local base_gmodentity = {}
            "#,
        );

        ws.def_file(
            "garrysmod/entities/base_gmodentity/cl_init.lua",
            r#"
                ---@class base_gmodentity : Entity
                local base_gmodentity = {}

                function base_gmodentity:Think() end
            "#,
        );

        let file_id = ws.def_file(
            "garrysmod/gamemodes/sandbox/entities/entities/gmod_lamp.lua",
            r#"
                ENT.Base = "base_gmodentity"

                if SERVER then
                    function ENT:Think()
                        self.BaseClass.Think(self)
                    end
                end
            "#,
        );

        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[file_id]);
        assert!(
            !diagnostics.iter().any(|diagnostic| {
                diagnostic.code.as_deref().is_some_and(|code| {
                    code == DiagnosticCode::GmodRealmMismatchHeuristic.get_name()
                })
            }),
            "Expected inherited shared Think to suppress the client override mismatch, got: {diagnostics:?}"
        );
    }

    #[gtest]
    fn a_define_baseclass_call_sees_the_shared_method_the_named_base_inherits() {
        let mut ws = VirtualWorkspace::new();
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);
        ws.def_file(
            "lua/entities/root_entity/shared.lua",
            "function ENT:Think() end",
        );
        ws.def_file(
            "lua/entities/middle_entity/shared.lua",
            r#"
            DEFINE_BASECLASS("root_entity")
            if CLIENT then
                function ENT:Think() end
                function ENT:DrawExtra() end
            end
            "#,
        );
        let leaf = ws.def_file(
            "lua/entities/leaf_entity/init.lua",
            r#"
            DEFINE_BASECLASS("middle_entity")
            function ENT:Think()
                BaseClass.Think(self)
                BaseClass.DrawExtra(self)
            end
            "#,
        );

        let diagnostics = ws.run_diagnostics_with_shared_snapshots(&[leaf]);
        let lines = diagnostics
            .iter()
            .map(|diagnostic| diagnostic.range_start_line)
            .collect::<Vec<_>>();
        assert_that!(lines, eq(&vec![4]), "{diagnostics:?}");
    }

    /// Realm reports for a client `source` beside a server `ENT:ServerPos` and `ServerOnlyApi`.
    fn guarded_call_realm_reports(source: &str) -> Vec<lsp_types::Diagnostic> {
        let mut ws = VirtualWorkspace::new();
        enable_only_realm_mismatch_diagnostics(&mut ws);
        ws.def_file(
            "lua/entities/realm_guard_entity/init.lua",
            "function ENT:ServerPos() return 1 end\n",
        );
        ws.def_file(
            "lua/autorun/server/sv_api.lua",
            "function ServerOnlyApi() return true end\n",
        );
        let file_id = ws.def_file("lua/entities/realm_guard_entity/cl_init.lua", source);
        let codes = [
            DiagnosticCode::GmodRealmMismatch,
            DiagnosticCode::GmodRealmMismatchHeuristic,
        ]
        .map(|code| Some(NumberOrString::String(code.get_name().to_string())));
        ws.analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| codes.contains(&diagnostic.code))
            .collect()
    }

    /// A call made only once its callee is proven present never runs where it is missing.
    #[gtest]
    fn a_presence_guarded_call_is_not_a_realm_mismatch() {
        for body in [
            "if self.ServerPos then self:ServerPos() end",
            "local pos = self.ServerPos and self:ServerPos()",
            "if not self.ServerPos then return end\n    self:ServerPos()",
            "if self.ServerPos == nil then return end\n    for i = 1, 2 do self:ServerPos() end",
            "if self.ServerPos ~= nil then self:ServerPos() end",
            "if (self.ServerPos) == nil then return end\n    self:ServerPos()",
            "for i = 1, 2 do\n        if not self.ServerPos then break end\n        self:ServerPos()\n    end",
            "if ServerOnlyApi then ServerOnlyApi() end",
            "local ok = ServerOnlyApi and ServerOnlyApi()",
            "if not ServerOnlyApi then return end\n    ServerOnlyApi()",
        ] {
            let source = format!("function ENT:Draw()\n    {body}\nend\n");
            let reports = guarded_call_realm_reports(&source);
            assert!(reports.is_empty(), "{body}: {reports:?}");
        }
    }

    /// A guard on another member, or one that does not exit, leaves the call reachable.
    #[gtest]
    fn a_call_its_guard_does_not_cover_is_a_realm_mismatch() {
        for body in [
            "self:ServerPos()",
            "if self.Other then self:ServerPos() end",
            "if self.ServerPos then print(1) end\n    self:ServerPos()",
            "if not self.ServerPos then print(1) end\n    self:ServerPos()",
            "if not self.ServerPos then goto call end\n    ::call::\n    self:ServerPos()",
            "if not self.ServerPos then\n        if Other then goto call end\n        return\n    end\n    ::call::\n    self:ServerPos()",
            "if Other then goto call end\n    if not self.ServerPos then return end\n    ::call::\n    self:ServerPos()",
            "local ent, other = self, self\n    if not ent.ServerPos then return else ent = other end\n    ent:ServerPos()",
            "if Other then ServerOnlyApi() end",
        ] {
            let source = format!("function ENT:Draw()\n    {body}\nend\n");
            let reports = guarded_call_realm_reports(&source);
            assert_eq!(reports.len(), 1, "{body}: {reports:?}");
        }
    }
    /// A name guard does not cover a local that shadows the tested global.
    #[gtest]
    fn a_name_guard_does_not_cover_a_local_that_shadows_it() {
        let local_call = "local ServerOnlyApi = ServerOnlyApi\n        ServerOnlyApi()";
        let unguarded =
            format!("function ENT:Draw()\n    do\n        {local_call}\n    end\nend\n");
        assert_eq!(guarded_call_realm_reports(&unguarded).len(), 1);
        let guarded = format!(
            "function ENT:Draw()\n    if ServerOnlyApi then\n        {local_call}\n    end\nend\n"
        );
        let reports = guarded_call_realm_reports(&guarded);
        assert_eq!(reports.len(), 1, "{reports:?}");
    }
    const SERVER_DECLARED_TOOL: &str = r#"
        local TOOL = {}
        if SERVER then
            function TOOL:SendFunc() end
        else
            function TOOL:Spawn()
                self.SendFunc()
            end
        end
        return TOOL
    "#;

    fn realm_reports_in_tool(with_proxy_includer: bool) -> usize {
        let mut ws = VirtualWorkspace::new();
        enable_only_realm_mismatch_diagnostics(&mut ws);
        ws.def_gmod_call_arg_builtins();
        if with_proxy_includer {
            ws.def_file(
                "lua/weapons/sf2_tool/shared.lua",
                r#"
                local t_meta = {}
                t_meta.__index = function(self, key)
                    return self._swep[key]
                end
                local tool = include("weapons/sf2_tool/settings/light_editor.lua")
                setmetatable(tool, t_meta)
                "#,
            );
            ws.def_file("lua/weapons/sf2_tool/init.lua", "include(\"shared.lua\")");
        }
        let file_id = ws.def_file(
            "lua/weapons/sf2_tool/settings/light_editor.lua",
            SERVER_DECLARED_TOOL,
        );
        let code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatch.get_name().to_string(),
        ));
        ws.analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .iter()
            .filter(|diagnostic| diagnostic.code == code)
            .count()
    }

    #[gtest]
    fn a_member_declared_only_in_another_realm_is_a_mismatch_on_a_closed_table() {
        assert_eq!(realm_reports_in_tool(false), 1);
    }

    #[gtest]
    fn a_member_declared_only_in_another_realm_may_come_from_a_function_index() {
        assert_eq!(realm_reports_in_tool(true), 0);
    }

    /// A workspace opened at the gamemode folder itself has no `gamemodes/`
    /// ancestor, so files outside `gamemode/` carry no GMod-relative path.
    /// Such a file named like `shared.lua` then has no realm hint to fall
    /// back on, its `include` edges carry no states, and the plugin's shared
    /// files keep only `AddCSLuaFile`'s client availability: a server-only
    /// call inside them reads as a cross-realm mismatch.
    #[gtest]
    fn no_realm_mismatch_for_files_a_dynamic_loader_loads_without_a_gmod_path_anchor() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::GmodRealmMismatchHeuristic);

        let callback_id = ws.def_file(
            "plugins/challenges/challenges/sh_data.lua",
            r#"
                ServerOnlyApi()
            "#,
        );
        ws.def_file(
            "plugins/challenges/sv_api.lua",
            r#"
                function ServerOnlyApi()
                end
            "#,
        );
        ws.def_file(
            "plugins/challenges/challenges/shared.lua",
            r#"
                AddCSLuaFile("sh_data.lua")
                include("sh_data.lua")
            "#,
        );
        ws.def_file(
            "plugins/challenges/sh_plugin.lua",
            r#"
                cityrp.util.Include("challenges/shared.lua")
            "#,
        );
        ws.def_file(
            "gamemode/sh_loader.lua",
            r#"
                local _, folders = file.Find("plugins/*", "LUA")
                for _, dir in ipairs(folders) do
                    AddCSLuaFile("plugins/" .. dir .. "/sh_plugin.lua")
                    include("plugins/" .. dir .. "/sh_plugin.lua")
                end
            "#,
        );
        ws.def_file("gamemode/init.lua", r#"include("sh_loader.lua")"#);
        ws.def_file("gamemode/cl_init.lua", r#"include("sh_loader.lua")"#);

        let code = Some(NumberOrString::String(
            DiagnosticCode::GmodRealmMismatchHeuristic
                .get_name()
                .to_string(),
        ));
        let messages = ws
            .analysis
            .diagnose_file(callback_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == code)
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert_that!(messages, is_empty());
    }
}
