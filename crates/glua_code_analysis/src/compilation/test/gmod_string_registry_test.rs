#[cfg(test)]
mod test {
    use crate::{
        Emmyrc, GMOD_DOMAIN_CONVAR, GMOD_DOMAIN_FONT, GMOD_DOMAIN_LOCALIZATION, GMOD_DOMAIN_TIMER,
        VirtualWorkspace,
    };

    fn gmod_workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws
    }

    /// Each name the registry `domain` holds, with the text each definition's
    /// range covers.
    fn registered(ws: &mut VirtualWorkspace, domain: &str) -> Vec<(String, Vec<String>)> {
        let db = ws.get_db_mut();
        let Some(names) = db
            .get_gmod_infer_index()
            .get_system_aggregate()
            .registry_definitions(domain)
        else {
            return Vec::new();
        };
        names
            .iter()
            .map(|(name, sites)| {
                let texts = sites
                    .iter()
                    .map(|site| {
                        let text = db.get_vfs().get_file_content(&site.file_id).unwrap();
                        text[site.name_range].to_string()
                    })
                    .collect();
                (name.clone(), texts)
            })
            .collect()
    }

    const FONTS: &str = "addons/hud/lua/autorun/client/cl_fonts.lua";

    #[test]
    fn fonts_and_phrases_are_registered_where_their_calls_name_them() {
        let mut ws = gmod_workspace();
        ws.def_file(
            FONTS,
            r#"
            surface.CreateFont("Hud.Title", { font = "Roboto", size = 24 })
            language.Add("hud.title", "Heads-up display")
            surface.CreateFont(dynamic_name, {})
            "#,
        );

        assert_eq!(
            (
                registered(&mut ws, GMOD_DOMAIN_FONT),
                registered(&mut ws, GMOD_DOMAIN_LOCALIZATION),
            ),
            (
                vec![("Hud.Title".to_string(), vec!["\"Hud.Title\"".to_string()])],
                vec![("hud.title".to_string(), vec!["\"hud.title\"".to_string()])],
            )
        );
    }

    #[test]
    fn convars_and_timers_share_the_registry_with_their_own_sites() {
        let mut ws = gmod_workspace();
        ws.def_file(
            "addons/hud/lua/autorun/sh_config.lua",
            r#"
            CreateConVar("hud_scale", "1", 0, "Scales the HUD")
            timer.Create("hud.refresh", 1, 0, function() end)
            "#,
        );
        ws.def_file(
            "addons/hud/lua/autorun/client/cl_config.lua",
            r#"CreateClientConVar("hud_scale", "1")"#,
        );

        assert_eq!(
            (
                registered(&mut ws, GMOD_DOMAIN_CONVAR),
                registered(&mut ws, GMOD_DOMAIN_TIMER),
            ),
            (
                vec![(
                    "hud_scale".to_string(),
                    vec!["\"hud_scale\"".to_string(), "\"hud_scale\"".to_string()]
                )],
                vec![(
                    "hud.refresh".to_string(),
                    vec!["\"hud.refresh\"".to_string()]
                )],
            )
        );
    }

    /// A rename moves the font to its new name, deleting the file drops it,
    /// and reopening it brings it back, without a full reload.
    #[test]
    fn registered_fonts_follow_edits_deletes_and_reopens() {
        let mut ws = gmod_workspace();
        ws.def_file(FONTS, r#"surface.CreateFont("Hud.Title", {})"#);
        let before = registered(&mut ws, GMOD_DOMAIN_FONT);

        ws.def_file(FONTS, r#"  surface.CreateFont("Hud.Heading", {})"#);
        let after_edit = registered(&mut ws, GMOD_DOMAIN_FONT);

        let uri = ws.virtual_url_generator.new_uri(FONTS);
        ws.analysis.remove_file_by_uri(&uri);
        let after_delete = registered(&mut ws, GMOD_DOMAIN_FONT);

        ws.def_file(FONTS, r#"surface.CreateFont("Hud.Title", {})"#);
        let after_reopen = registered(&mut ws, GMOD_DOMAIN_FONT);

        assert_eq!(
            (before.clone(), after_edit, after_delete, after_reopen),
            (
                vec![("Hud.Title".to_string(), vec!["\"Hud.Title\"".to_string()])],
                vec![(
                    "Hud.Heading".to_string(),
                    vec!["\"Hud.Heading\"".to_string()]
                )],
                Vec::new(),
                before,
            )
        );
    }
}
