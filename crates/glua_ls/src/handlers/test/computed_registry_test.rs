#[cfg(test)]
mod tests {
    use googletest::prelude::*;
    use lsp_types::{CompletionResponse, CompletionTriggerKind, GotoDefinitionResponse};
    use tokio_util::sync::CancellationToken;

    use crate::handlers::{
        completion::completion, definition::definition, test_lib::ProviderVirtualWorkspace,
    };

    fn gmod_workspace() -> ProviderVirtualWorkspace {
        gmod_workspace_with_global(true)
    }

    fn gmod_workspace_with_global(dynamic_fields_global: bool) -> ProviderVirtualWorkspace {
        let mut ws = ProviderVirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.gmod.dynamic_fields_global = dynamic_fields_global;
        ws.update_emmyrc(emmyrc);
        ws
    }

    #[gtest]
    fn completion_lists_computed_registry_keys() -> Result<()> {
        let mut ws = gmod_workspace();
        let source = r#"local Registry = {}
local Siren = { Name = "Siren", Volume = 10 }
local Horn = { Name = "Horn", Volume = 20 }
local function Register(data)
    Registry[data.Name] = data
end
Register(Siren)
Register(Horn)
Registry.<??>
"#;
        let (content, position) = ProviderVirtualWorkspace::handle_file_content(source)?;
        let file_id = ws.def_file("lua/autorun/sh_registry_completion.lua", &content);
        let result = completion(
            &ws.analysis,
            file_id,
            position,
            CompletionTriggerKind::INVOKED,
            CancellationToken::new(),
        )
        .ok_or("failed to get completion")
        .or_fail()?;
        let items = match result {
            CompletionResponse::Array(items) => items,
            CompletionResponse::List(list) => list.items,
        };
        let labels = items
            .iter()
            .map(|item| item.label.as_str())
            .collect::<Vec<_>>();
        assert!(
            labels.contains(&"Siren"),
            "completion should list Siren: {labels:?}"
        );
        assert!(
            labels.contains(&"Horn"),
            "completion should list Horn: {labels:?}"
        );
        assert!(
            !labels.contains(&"Missing"),
            "completion should not list a missing key: {labels:?}"
        );
        Ok(())
    }

    #[gtest]
    fn definition_jumps_to_computed_registry_lhs_write() -> Result<()> {
        let mut ws = gmod_workspace();
        let source = r#"local Registry = {}
local Siren = { Name = "Siren", Volume = 10 }
local function Register(data)
    Registry[data.Name] = data
end
Register(Siren)
local volume = Registry.Sir<??>en.Volume
"#;
        let (content, position) = ProviderVirtualWorkspace::handle_file_content(source)?;
        let file_id = ws.def_file("lua/autorun/sh_registry_definition.lua", &content);
        let result = definition(&ws.analysis, file_id, position)
            .ok_or("failed to get definition")
            .or_fail()?;
        let locations = match result {
            GotoDefinitionResponse::Scalar(location) => vec![location],
            GotoDefinitionResponse::Array(locations) => locations,
            GotoDefinitionResponse::Link(_) => {
                return fail!("unexpected definition links");
            }
        };
        assert_eq!(locations.len(), 1, "expected one definition: {locations:?}");
        let location = &locations[0];
        assert_eq!(location.range.start.line, 3);
        assert_eq!(location.range.start.character, 4);
        assert!(
            location
                .uri
                .get_file_path()
                .is_some_and(|path| path.ends_with("sh_registry_definition.lua")),
            "definition should point into the registry file: {:?}",
            location.uri
        );
        Ok(())
    }

    #[gtest]
    fn definition_respects_file_scope_for_installed_dynamic_fields() -> Result<()> {
        let mut ws = gmod_workspace_with_global(false);
        ws.def_file(
            "lua/autorun/sh_scope_lib.lua",
            r#"M = M or {}
local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
M.Register = Register
M.Registry = Registry
"#,
        );
        let caller_source = r#"local Data = { Name = "Siren", Volume = 10 }
M.Register(Data)
local volume = M.Registry.Sir<??>en.Volume
"#;
        let (caller_content, caller_position) =
            ProviderVirtualWorkspace::handle_file_content(caller_source)?;
        let caller_id = ws.def_file("lua/autorun/sh_scope_caller.lua", &caller_content);
        let result = definition(&ws.analysis, caller_id, caller_position)
            .ok_or("expected a definition from the call-site file")
            .or_fail()?;
        let locations = match result {
            GotoDefinitionResponse::Scalar(location) => vec![location],
            GotoDefinitionResponse::Array(locations) => locations,
            GotoDefinitionResponse::Link(_) => {
                return fail!("unexpected definition links");
            }
        };
        assert_eq!(locations.len(), 1, "expected one definition: {locations:?}");
        assert_eq!(locations[0].range.start.line, 3);
        assert_eq!(locations[0].range.start.character, 4);
        assert!(
            locations[0]
                .uri
                .get_file_path()
                .is_some_and(|path| path.ends_with("sh_scope_lib.lua")),
            "definition should point to the installer write: {:?}",
            locations[0].uri
        );

        let other_source = "local volume = M.Registry.Sir<??>en.Volume\n";
        let (other_content, other_position) =
            ProviderVirtualWorkspace::handle_file_content(other_source)?;
        let other_id = ws.def_file("lua/autorun/sh_scope_other.lua", &other_content);
        verify_that!(definition(&ws.analysis, other_id, other_position), none())?;
        Ok(())
    }
}
