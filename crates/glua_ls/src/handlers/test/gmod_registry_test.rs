#[cfg(test)]
mod tests {
    use googletest::prelude::*;
    use lsp_types::{
        CompletionResponse, CompletionTriggerKind, GotoDefinitionResponse, HoverContents,
    };
    use tokio_util::sync::CancellationToken;

    use crate::handlers::completion::completion;
    use crate::handlers::test_lib::ProviderVirtualWorkspace;

    const CONFIG: &str = "addons/hud/lua/autorun/sh_config.lua";
    const FONTS: &str = "addons/hud/lua/autorun/client/cl_fonts.lua";
    const PROPERTIES: &str = "addons/hud/resource/localization/en/hud.properties";

    fn gmod_workspace() -> ProviderVirtualWorkspace {
        let mut ws = ProviderVirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            CONFIG,
            r#"
            CreateConVar("hud_scale", "1", 0, "Scales the HUD")
            concommand.Add("hud_reset", function() end, nil, "Resets the HUD")
            timer.Create("hud.refresh", 0.5, 0, function() end)
            "#,
        );
        ws.def_file(
            FONTS,
            r#"
            surface.CreateFont("Hud.Title", {
                font = "Roboto",
                size = 24,
            })
            language.Add("hud.title", "Heads-up display")
            "#,
        );
        ws
    }

    fn add_properties(ws: &mut ProviderVirtualWorkspace, content: &str) {
        let path = ws.virtual_url_generator.base.join(PROPERTIES);
        ws.analysis
            .compilation
            .get_db_mut()
            .get_localization_files_mut()
            .set_file(&path, Some(content));
    }

    fn hover_at(ws: &mut ProviderVirtualWorkspace, source: &str) -> Option<String> {
        let (content, position) = ProviderVirtualWorkspace::handle_file_content(source).ok()?;
        let file_id = ws.def_file("addons/hud/lua/autorun/client/cl_hud.lua", &content);
        let hover = crate::handlers::hover::hover(&ws.analysis, file_id, position, None)?;
        match hover.contents {
            HoverContents::Markup(markup) => Some(markup.value),
            _ => None,
        }
    }

    fn definitions_at(ws: &mut ProviderVirtualWorkspace, source: &str) -> Vec<(String, u32)> {
        let (content, position) = ProviderVirtualWorkspace::handle_file_content(source).unwrap();
        let file_id = ws.def_file("addons/hud/lua/autorun/client/cl_hud.lua", &content);
        let locations =
            match crate::handlers::definition::definition(&ws.analysis, file_id, position) {
                Some(GotoDefinitionResponse::Array(locations)) => locations,
                Some(GotoDefinitionResponse::Scalar(location)) => vec![location],
                _ => Vec::new(),
            };
        locations
            .iter()
            .map(|location| {
                let path = location.uri.get_file_path().unwrap();
                let name = path.file_name().unwrap().to_string_lossy().to_string();
                (name, location.range.start.line)
            })
            .collect()
    }

    fn completion_labels(ws: &mut ProviderVirtualWorkspace, source: &str) -> Vec<String> {
        completion_items(ws, source)
            .into_iter()
            .map(|item| item.label)
            .collect()
    }

    fn completion_items(
        ws: &mut ProviderVirtualWorkspace,
        source: &str,
    ) -> Vec<lsp_types::CompletionItem> {
        let (content, position) = ProviderVirtualWorkspace::handle_file_content(source).unwrap();
        let file_id = ws.def_file("addons/hud/lua/autorun/client/cl_hud.lua", &content);
        match completion(
            &ws.analysis,
            file_id,
            position,
            CompletionTriggerKind::INVOKED,
            CancellationToken::new(),
        ) {
            Some(CompletionResponse::Array(items)) => items,
            Some(CompletionResponse::List(list)) => list.items,
            None => Vec::new(),
        }
    }

    #[gtest]
    fn a_timer_reference_hovers_with_its_delay_and_repetitions() {
        let mut ws = gmod_workspace();
        let value = hover_at(&mut ws, r#"timer.Remove("hud.re<??>fresh")"#).unwrap_or_default();

        expect_that!(value, starts_with("**Timer** `hud.refresh`"));
        expect_that!(value, contains_substring("sh_config.lua:4"));
        expect_that!(value, contains_substring("- Delay: `0.5`"));
        expect_that!(value, contains_substring("- Repetitions: `0`"));
    }

    #[gtest]
    fn a_convar_definition_hovers_with_its_default_and_help() {
        let mut ws = gmod_workspace();
        let value =
            hover_at(&mut ws, r#"CreateClientConVar("hud_sc<??>ale", "1")"#).unwrap_or_default();

        expect_that!(value, starts_with("**ConVar** `hud_scale`"));
        expect_that!(value, contains_substring("- Default: `1`"));
        expect_that!(value, contains_substring("- Help: `Scales the HUD`"));
    }

    #[gtest]
    fn a_font_hovers_with_its_data_table() {
        let mut ws = gmod_workspace();
        let value = hover_at(&mut ws, r#"surface.SetFont("Hud.Ti<??>tle")"#).unwrap_or_default();

        expect_that!(value, starts_with("**Font** `Hud.Title`"));
        expect_that!(value, contains_substring("```lua\n{\n"));
        expect_that!(value, contains_substring("size = 24,"));
    }

    /// The engine's own fonts and commands are not registered in the
    /// workspace, so they get no registry hover, and a name two registries take
    /// is not shown as the wrong one.
    #[gtest]
    fn a_name_nothing_registers_has_no_registry_hover() {
        let mut ws = gmod_workspace();

        for source in [
            r#"surface.SetFont("Derma<??>Default")"#,
            r#"RunConsoleCommand("sa<??>y", "hi")"#,
        ] {
            let value = hover_at(&mut ws, source).unwrap_or_default();
            expect_that!(value, not(contains_substring("**Font**")));
            expect_that!(value, not(contains_substring("**ConVar**")));
            expect_that!(value, not(contains_substring("**Console command**")));
        }
    }

    /// A method's name argument is found after the receiver, and an optional
    /// argument after the first is found at its own index.
    #[gtest]
    fn method_and_later_arguments_name_fonts() {
        let mut ws = gmod_workspace();
        ws.def_file(
            "addons/hud/lua/includes/hud_api.lua",
            r#"
            ---@class HudLabel
            local HudLabel = {}

            ---@[call_arg("gmod.font", "reference")]
            ---@param fontName string
            function HudLabel:SetFont(fontName) end

            hud = {}

            ---@param text string
            ---@[call_arg("gmod.font", "reference")]
            ---@param font? string
            function hud.DrawText(text, font) end
            "#,
        );

        expect_eq!(
            definitions_at(
                &mut ws,
                r#"
                ---@type HudLabel
                local label
                label:SetFont("Hud.Ti<??>tle")
                "#
            ),
            [("cl_fonts.lua".to_string(), 1)]
        );
        expect_eq!(
            definitions_at(
                &mut ws,
                r#"
                ---@type HudLabel
                local label
                label.SetFont(label, "Hud.Ti<??>tle")
            "#
            ),
            [("cl_fonts.lua".to_string(), 1)]
        );
        expect_eq!(
            definitions_at(&mut ws, r#"hud.DrawText("Hud.Title", "Hud.Ti<??>tle")"#),
            [("cl_fonts.lua".to_string(), 1)]
        );
        expect_eq!(
            definitions_at(&mut ws, r#"hud.DrawText("Hud.Ti<??>tle", "Hud.Title")"#),
            []
        );
    }

    #[gtest]
    fn a_hash_phrase_hovers_with_each_language_text() {
        let mut ws = gmod_workspace();
        add_properties(&mut ws, "# HUD\nhud.title=Heads-up display (file)\n");
        let value = hover_at(&mut ws, r##"label:SetText("#hud.ti<??>tle")"##).unwrap_or_default();

        expect_that!(value, starts_with("**Phrase** `hud.title`"));
        expect_that!(value, contains_substring("- Text: `Heads-up display`"));
        expect_that!(
            value,
            contains_substring("`en` `Heads-up display (file)`: [`hud.properties:2`]")
        );
    }

    #[gtest]
    fn a_hash_string_naming_no_phrase_has_no_registry_hover() {
        let mut ws = gmod_workspace();
        let value = hover_at(&mut ws, r##"label:SetText("#not.a.phr<??>ase")"##);

        expect_that!(
            value.unwrap_or_default(),
            not(contains_substring("**Phrase**"))
        );
    }

    #[gtest]
    fn go_to_definition_finds_the_registering_call_and_the_localization_line() {
        let mut ws = gmod_workspace();
        add_properties(&mut ws, "# HUD\nhud.title=Heads-up display\n");

        expect_eq!(
            definitions_at(&mut ws, r#"surface.SetFont("Hud.Ti<??>tle")"#),
            [("cl_fonts.lua".to_string(), 1)]
        );
        expect_eq!(
            definitions_at(&mut ws, r#"language.GetPhrase("hud.ti<??>tle")"#),
            [
                ("cl_fonts.lua".to_string(), 5),
                ("hud.properties".to_string(), 1)
            ]
        );
    }

    /// Console commands and convars are case-insensitive in the engine.
    #[gtest]
    fn a_console_command_is_found_whatever_its_case() {
        let mut ws = gmod_workspace();

        expect_eq!(
            definitions_at(&mut ws, r#"concommand.Remove("HUD_RE<??>SET")"#),
            [("sh_config.lua".to_string(), 2)]
        );
    }

    #[gtest]
    fn a_registry_reference_completes_the_registered_names() {
        let mut ws = gmod_workspace();

        expect_eq!(
            completion_labels(&mut ws, r#"timer.Remove("<??>")"#),
            ["hud.refresh"]
        );
        expect_eq!(
            completion_labels(&mut ws, r#"surface.SetFont("<??>")"#),
            ["Hud.Title"]
        );
    }

    #[gtest]
    fn a_hash_string_completes_phrases_with_the_hash() {
        let mut ws = gmod_workspace();
        add_properties(&mut ws, "hud.hint=Press E\n");

        expect_eq!(
            completion_labels(&mut ws, r##"label:SetText("#<??>")"##),
            ["#hud.hint", "#hud.title"]
        );
    }

    /// `RunConsoleCommand` runs a command or sets a convar, so its name hovers
    /// as whichever the workspace registers.
    #[gtest]
    fn a_console_command_argument_names_a_command_or_a_convar() {
        let mut ws = gmod_workspace();

        expect_that!(
            hover_at(&mut ws, r#"RunConsoleCommand("hud_sc<??>ale", "2")"#).unwrap_or_default(),
            starts_with("**ConVar** `hud_scale`")
        );
        expect_that!(
            hover_at(&mut ws, r#"RunConsoleCommand("hud_re<??>set")"#).unwrap_or_default(),
            starts_with("**Console command** `hud_reset`")
        );
        expect_that!(
            completion_labels(&mut ws, r#"RunConsoleCommand("<??>")"#),
            unordered_elements_are![eq("hud_reset"), eq("hud_scale")]
        );
    }

    #[gtest]
    fn an_existence_check_names_a_timer() {
        let mut ws = gmod_workspace();

        expect_eq!(
            definitions_at(&mut ws, r#"if timer.Exists("hud.re<??>fresh") then end"#),
            [("sh_config.lua".to_string(), 3)]
        );
    }

    /// References list the registering call and every string naming the
    /// same convar, not unrelated strings with the same text.
    #[gtest]
    fn references_follow_the_registry_and_skip_lookalike_strings() {
        let mut ws = gmod_workspace();
        ws.def_file(
            "addons/hud/lua/autorun/client/cl_menu.lua",
            r#"
            print("hud_scale")
            RunConsoleCommand("hud_scale", "2")
            "#,
        );
        let (content, position) = ProviderVirtualWorkspace::handle_file_content(
            r#"cvars.AddChangeCallback("hud_sc<??>ale", function() end)"#,
        )
        .unwrap();
        let file_id = ws.def_file("addons/hud/lua/autorun/client/cl_hud.lua", &content);
        let mut found = crate::handlers::references::references(
            &ws.analysis,
            file_id,
            position,
            &CancellationToken::new(),
            true,
        )
        .unwrap_or_default()
        .iter()
        .map(|location| {
            let path = location.uri.get_file_path().unwrap();
            let name = path.file_name().unwrap().to_string_lossy().to_string();
            (name, location.range.start.line)
        })
        .collect::<Vec<_>>();
        found.sort();

        expect_eq!(
            found,
            [
                ("cl_hud.lua".to_string(), 0),
                ("cl_menu.lua".to_string(), 2),
                ("sh_config.lua".to_string(), 1),
            ]
        );
    }

    #[gtest]
    fn references_track_case_insensitive_uses_and_respect_include_declaration() {
        let mut ws = gmod_workspace();
        let (text, position) = ProviderVirtualWorkspace::handle_file_content(
            r#"CreateConVar("hud_sc<??>ale", "1")
            RunConsoleCommand("HUD_SCALE", "2")
            print("hud_scale")"#,
        )
        .unwrap();
        let file_id = ws.def_file(CONFIG, &text);
        let uses = |ws: &ProviderVirtualWorkspace| {
            crate::handlers::references::references(
                &ws.analysis,
                file_id,
                position,
                &CancellationToken::new(),
                false,
            )
            .unwrap_or_default()
            .into_iter()
            .map(|site| site.range.start.line)
            .collect::<Vec<_>>()
        };
        expect_eq!(uses(&ws), [1]);
        ws.def_file(CONFIG, &text.replace("HUD_SCALE", "another"));
        expect_that!(uses(&ws), is_empty());
    }

    #[gtest]
    fn phrase_references_include_hash_strings_outside_calls() {
        let mut ws = gmod_workspace();
        let (text, position) = ProviderVirtualWorkspace::handle_file_content(
            r##"local title = "#hud.ti<??>tle"
            language.GetPhrase("hud.title")
            print("hud.title")"##,
        )
        .unwrap();
        let file_id = ws.def_file(CONFIG, &text);
        let uses = crate::handlers::references::references(
            &ws.analysis,
            file_id,
            position,
            &CancellationToken::new(),
            false,
        )
        .unwrap_or_default()
        .into_iter()
        .map(|site| site.range.start.line)
        .collect::<Vec<_>>();
        expect_eq!(uses, [0, 1]);
        expect_eq!(
            completion_labels(&mut ws, r##"language.GetPhrase("#hud.<??>")"##),
            ["#hud.title"]
        );
    }
    #[gtest]
    fn typing_hash_in_a_local_assignment_completes_the_phrase_inside_the_quotes() {
        let mut ws = gmod_workspace();
        let (text, position) =
            ProviderVirtualWorkspace::handle_file_content(r##"local label = "#<??>""##).unwrap();
        let file_id = ws.def_file(CONFIG, &text);
        let response = completion(
            &ws.analysis,
            file_id,
            position,
            CompletionTriggerKind::TRIGGER_CHARACTER,
            CancellationToken::new(),
        );
        let Some(CompletionResponse::Array(items)) = response else {
            panic!("expected phrase completions");
        };
        let edit = items
            .iter()
            .find(|item| item.label == "#hud.title")
            .and_then(|item| item.text_edit.as_ref());
        let Some(lsp_types::CompletionTextEdit::Edit(edit)) = edit else {
            panic!("expected a phrase edit");
        };
        expect_eq!(edit.new_text.as_str(), "#hud.title");
        expect_eq!(edit.range.start.character, position.character - 1);
        expect_eq!(edit.range.end, position);
    }

    #[gtest]
    fn fields_and_explicit_receivers_register_fonts() {
        let mut ws = gmod_workspace();
        ws.def_file(
            FONTS,
            r#"
            ---@[call_arg_field("gmod.font", "define", "name")]
            ---@param data table
            function RegisterFont(data) end
            RegisterFont({ name = "Field" })
            Fonts = {}
            ---@[call_arg("gmod.font", "define")]
            ---@param name string
            function Fonts:Define(name) end
            Fonts.Define(Fonts, "Explicit")
            Fonts:Define("Implicit")
        "#,
        );
        expect_eq!(
            completion_labels(&mut ws, r#"surface.SetFont("<??>")"#),
            ["Explicit", "Field", "Implicit"]
        );
    }

    #[gtest]
    fn field_registration_navigates_only_to_its_font_uses() {
        let mut ws = gmod_workspace();
        let mut config = ws.get_emmyrc();
        config.references.short_string_search = false;
        ws.update_emmyrc(config);
        let source = r#"---@[call_arg_field("gmod.font", "define", "name")]
---@param data table
function RegisterFont(data) end
RegisterFont({ name = "Fi<??>eld", caption = "Field" })
surface.SetFont("Field")
print("Field")"#;
        expect_that!(
            hover_at(&mut ws, source).unwrap_or_default(),
            starts_with("**Font** `Field`")
        );
        expect_eq!(
            definitions_at(&mut ws, source),
            [("cl_hud.lua".to_string(), 3)]
        );
        let (text, position) = ProviderVirtualWorkspace::handle_file_content(source).unwrap();
        let file = ws.def_file("addons/hud/lua/autorun/client/cl_hud.lua", &text);
        let sites = crate::handlers::references::references(
            &ws.analysis,
            file,
            position,
            &CancellationToken::new(),
            false,
        )
        .unwrap_or_default();
        expect_eq!(
            sites
                .iter()
                .map(|site| site.range.start.line)
                .collect::<Vec<_>>(),
            [4]
        );
        let caption = text.replace(r#"caption = "Field""#, r#"caption = "Fi<??>eld""#);
        expect_that!(
            hover_at(&mut ws, &caption).unwrap_or_default(),
            not(contains_substring("**Font**"))
        );
    }

    #[gtest]
    fn alias_calls_are_references_but_shadowed_tables_are_not() {
        let mut ws = gmod_workspace();
        let (source, pos) = ProviderVirtualWorkspace::handle_file_content(
            r#"surface.CreateFont("Hud.Ti<??>tle", {})
local SetFont = surface.SetFont
SetFont("Hud.Title")
local surface = {}
local fake = surface.SetFont
fake("Hud.Title")"#,
        )
        .unwrap();
        let file = ws.def_file(FONTS, &source);
        let sites = crate::handlers::references::references(
            &ws.analysis,
            file,
            pos,
            &CancellationToken::new(),
            false,
        )
        .unwrap_or_default();
        expect_eq!(
            sites
                .iter()
                .map(|site| site.range.start.line)
                .collect::<Vec<_>>(),
            [2]
        );
    }

    #[gtest]
    fn completion_escapes_the_destination_quote_and_backslashes() {
        let mut ws = gmod_workspace();
        ws.def_file(FONTS, r#"surface.CreateFont("Bob's\\HUD", {})"#);
        let items = completion_items(&mut ws, "surface.SetFont('<??>')");
        let item = items.first().unwrap();
        expect_eq!(item.label.as_str(), r"Bob's\HUD");
        let Some(lsp_types::CompletionTextEdit::Edit(edit)) = &item.text_edit else {
            panic!("missing edit")
        };
        expect_eq!(edit.new_text.as_str(), r"Bob\'s\\HUD");
    }

    #[gtest]
    fn parenthesized_names_keep_the_surrounding_call() {
        let mut ws = gmod_workspace();
        ws.def_file(
            CONFIG,
            r#"util.AddNetworkString("HudUpdate")
hook.Add("HudUpdate", "hud", function() end)"#,
        );
        for source in [
            r#"net.Receive(("Hud<??>"))"#,
            r#"hook.Add((("Hud<??>")), "hud", function() end)"#,
            r#"hook.Run(("Hud<??>"))"#,
        ] {
            let item = completion_items(&mut ws, source)
                .into_iter()
                .find(|item| item.label == "HudUpdate")
                .unwrap();
            let Some(lsp_types::CompletionTextEdit::Edit(edit)) = item.text_edit else {
                panic!("missing name edit for {source}")
            };
            let mut result = source.replace("<??>", "");
            result.replace_range(
                edit.range.start.character as usize..edit.range.end.character as usize,
                &edit.new_text,
            );
            expect_eq!(result, source.replace("<??>", "Update"));
        }
    }

    #[gtest]
    fn hash_names_respect_the_argument_and_skip_phrase_declarations() {
        let mut ws = gmod_workspace();
        let (source, pos) = ProviderVirtualWorkspace::handle_file_content(
            r##"language.Add("#hud.title", "Title")
local label = "#hud.ti<??>tle"
util.AddNetworkString("#hud.message")
timer.Create("#hud.title", 1, 1, function() end)
net.Start(("#hud.title"))
timer.Remove("#hud.title")"##,
        )
        .unwrap();
        let file = ws.def_file(FONTS, &source);
        let sites = crate::handlers::references::references(
            &ws.analysis,
            file,
            pos,
            &CancellationToken::new(),
            false,
        )
        .unwrap_or_default();
        expect_eq!(
            sites
                .iter()
                .map(|site| site.range.start.line)
                .collect::<Vec<_>>(),
            [1]
        );
        expect_eq!(
            completion_labels(&mut ws, r##"net.Start((("#hud.<??>")))"##),
            ["#hud.message"]
        );
        add_properties(&mut ws, "hud.title=Title");
        expect_eq!(
            completion_labels(&mut ws, r##"net.Start("#hud.<??>")"##),
            ["#hud.message"]
        );
        expect_eq!(
            completion_labels(&mut ws, r##"local title = "#<??>""##),
            ["#hud.title"]
        );
        expect_eq!(
            completion_labels(&mut ws, r#"language.GetPhrase("<??>")"#),
            ["hud.title"]
        );
    }
}
