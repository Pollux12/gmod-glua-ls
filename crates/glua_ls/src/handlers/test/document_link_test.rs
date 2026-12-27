#[cfg(test)]
mod tests {
    use crate::handlers::document_link::build_links;
    use crate::handlers::test_lib::ProviderVirtualWorkspace;
    use glua_parser::{LuaAstNode, LuaAstToken, LuaStringToken};
    use googletest::prelude::*;

    fn gmod_workspace() -> ProviderVirtualWorkspace {
        let mut ws = ProviderVirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/includes/glua_ls_gmod_call_arg_builtins.lua",
            glua_code_analysis::GMOD_CALL_ARG_BUILTINS_FIXTURE,
        );
        ws
    }

    fn links_at(ws: &ProviderVirtualWorkspace, file_id: glua_code_analysis::FileId) -> Vec<String> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let links = build_links(
            semantic_model.get_db(),
            semantic_model.get_root().syntax().clone(),
            &semantic_model.get_document(),
        )
        .unwrap_or_default();
        links
            .into_iter()
            .filter_map(|link| link.target)
            .map(|uri| uri.to_string())
            .collect()
    }

    fn string_value_at(
        ws: &ProviderVirtualWorkspace,
        file_id: glua_code_analysis::FileId,
        needle: &str,
    ) -> LuaStringToken {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        semantic_model
            .get_root()
            .syntax()
            .descendants_with_tokens()
            .filter_map(|it| it.into_token())
            .filter_map(LuaStringToken::cast)
            .find(|token| token.get_value().contains(needle))
            .expect("string token must exist")
    }

    #[gtest]
    fn include_path_links_to_its_target() -> Result<()> {
        let mut ws = gmod_workspace();
        ws.def_file("lua/mylib/mod.lua", "return {}\n");
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("mylib/mod.lua")
            "#,
        );

        let targets = links_at(&ws, file_id);
        expect_that!(targets.len(), eq(1));
        expect_that!(targets[0].contains("mylib/mod.lua"), eq(true));
        Ok(())
    }

    #[gtest]
    fn require_path_links_to_its_module() -> Result<()> {
        let mut ws = gmod_workspace();
        ws.def_file("lua/mylib/required.lua", "return {}\n");
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            local mod = require("mylib.required")
            "#,
        );

        let targets = links_at(&ws, file_id);
        expect_that!(targets.len(), eq(1));
        expect_that!(targets[0].contains("mylib/required.lua"), eq(true));
        Ok(())
    }

    #[gtest]
    fn unresolved_include_path_has_no_link() -> Result<()> {
        let mut ws = gmod_workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("mylib/missing.lua")
            "#,
        );

        expect_that!(links_at(&ws, file_id), is_empty());
        Ok(())
    }

    #[test]
    fn unresolved_load_does_not_fall_back_to_another_roots_assets() {
        let mut ws = gmod_workspace();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.workspace.enable_isolation = true;
        ws.update_emmyrc(emmyrc);
        let root = crate::util::TempDir::new("glua_ls_links_other_root");
        let lua_file = root.join("ui/shared.lua");
        std::fs::create_dir_all(lua_file.parent().unwrap()).unwrap();
        std::fs::write(&lua_file, "return {}").unwrap();
        std::fs::write(root.join("ui/icon.png"), "").unwrap();
        ws.analysis.add_main_workspace(root.to_path_buf());
        ws.analysis
            .update_file_by_uri(
                &glua_code_analysis::file_path_to_uri(&lua_file).unwrap(),
                Some("return {}".into()),
            )
            .unwrap();

        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("ui/shared.lua")
            local icon = "ui/icon.png"
            "#,
        );
        let token = string_value_at(&ws, file_id, "ui/shared.lua");
        assert_eq!(
            crate::handlers::document_link::linked_file(
                ws.analysis.compilation.get_db(),
                file_id,
                &token,
            ),
            None,
            "include must not resolve to another isolated main workspace"
        );
        let targets = links_at(&ws, file_id);
        assert_eq!(targets.len(), 1, "{targets:?}");
        assert!(targets[0].ends_with("/ui/icon.png"), "{targets:?}");
    }

    #[gtest]
    fn compilefile_path_links_to_its_target() -> Result<()> {
        let mut ws = gmod_workspace();
        ws.def_file("lua/mylib/compiled.lua", "return {}\n");
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            local chunk = CompileFile("mylib/compiled.lua")
            "#,
        );

        let targets = links_at(&ws, file_id);
        expect_that!(targets.len(), eq(1));
        expect_that!(targets[0].contains("mylib/compiled.lua"), eq(true));
        Ok(())
    }

    #[gtest]
    fn wrapper_load_links_each_call_to_its_own_target() -> Result<()> {
        let mut ws = gmod_workspace();
        ws.def_file(
            "lua/mylib/wrapper.lua",
            r#"
            function LoadEither(path)
                return include(path)
            end
            "#,
        );
        ws.def_file("lua/mylib/first.lua", "return {}\n");
        ws.def_file("lua/mylib/second.lua", "return {}\n");
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("mylib/wrapper.lua")
            local one = LoadEither("mylib/first.lua")
            local two = LoadEither("mylib/second.lua")
            "#,
        );

        let targets = links_at(&ws, file_id);
        expect_that!(targets.len(), eq(3));
        expect_that!(
            targets.iter().any(|uri| uri.contains("wrapper.lua")),
            eq(true)
        );
        expect_that!(
            targets.iter().any(|uri| uri.contains("first.lua")),
            eq(true)
        );
        expect_that!(
            targets.iter().any(|uri| uri.contains("second.lua")),
            eq(true)
        );
        Ok(())
    }

    /// `goto_module_file` and the document links both resolve their target
    /// through `linked_file`; the handler's on-disk guard cannot hold for
    /// virtual files, so the resolution is asserted directly.
    #[gtest]
    fn goto_module_file_resolves_include_and_require_paths() -> Result<()> {
        let mut ws = gmod_workspace();
        ws.def_file("lua/mylib/mod.lua", "return {}\n");
        ws.def_file("lua/mylib/required.lua", "return {}\n");
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("mylib/mod.lua")
            local mod = require("mylib.required")
            "#,
        );

        for (needle, expected) in [
            ("mod.lua", "lua/mylib/mod.lua"),
            ("mylib.required", "lua/mylib/required.lua"),
        ] {
            let token = string_value_at(&ws, file_id, needle);
            let linked = crate::handlers::document_link::linked_file(
                ws.analysis.compilation.get_db(),
                file_id,
                &token,
            );
            let target = linked.map(|id| {
                ws.analysis
                    .compilation
                    .get_db()
                    .get_vfs()
                    .get_uri(&id)
                    .expect("uri")
                    .to_string()
            });
            let expected_uri = ws.virtual_url_generator.new_uri(expected).to_string();
            assert_eq!(target.as_deref(), Some(expected_uri.as_str()));
        }
        Ok(())
    }

    #[gtest]
    fn goto_module_file_answers_nothing_for_unresolved_include_path() -> Result<()> {
        let mut ws = gmod_workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("mylib/missing.lua")
            "#,
        );

        let token = string_value_at(&ws, file_id, "missing.lua");
        let linked = crate::handlers::document_link::linked_file(
            ws.analysis.compilation.get_db(),
            file_id,
            &token,
        );
        expect_that!(linked, none());
        Ok(())
    }

    #[gtest]
    fn ambiguous_wrapper_load_answers_nothing() -> Result<()> {
        let mut ws = gmod_workspace();
        ws.def_file("lua/mylib/mod.lua", "return {}\n");
        ws.def_file(
            "lua/mylib/loader.lua",
            r#"
            ---@[call_arg("gmod.load", "require")]
            ---@[call_arg("gmod.load", "include")]
            ---@param path string
            function LoadDual(path) end
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            require("mylib.loader")
            LoadDual("mylib/mod.lua")
            "#,
        );

        let token = string_value_at(&ws, file_id, "mylib/mod.lua");
        let linked = crate::handlers::document_link::linked_file(
            ws.analysis.compilation.get_db(),
            file_id,
            &token,
        );
        expect_that!(linked, none());
        Ok(())
    }
}
