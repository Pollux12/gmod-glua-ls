#[cfg(test)]
mod test {
    use crate::{DiagnosticCode, Emmyrc, FileId, VirtualWorkspace};
    use tokio_util::sync::CancellationToken;

    fn load_workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws
    }

    /// `layers` files, each returning the previous one's value through
    /// `include`, on top of a base file returning a table. When `cyclic`,
    /// the base also includes the top, closing the chain.
    fn def_layers(ws: &mut VirtualWorkspace, layers: usize, cyclic: bool) -> FileId {
        let base = if cyclic {
            format!(
                "local top = include(\"layer_{layers}.lua\")\nreturn {{ tag = \"base\", top = top }}\n"
            )
        } else {
            "return { tag = \"base\" }\n".to_string()
        };
        ws.def_file("lua/layers/layer_0.lua", &base);
        for layer in 1..=layers {
            ws.def_file(
                &format!("lua/layers/layer_{layer}.lua"),
                &format!("return include(\"layer_{}.lua\")\n", layer - 1),
            );
        }
        ws.def_file(
            "lua/layers/sh_chain.lua",
            &format!("local chain = include(\"layer_{layers}.lua\")\nout_tag = chain.tag\n"),
        )
    }

    fn diagnose(ws: &mut VirtualWorkspace, file_id: FileId) {
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.is_empty(),
            "unexpected diagnostics {diagnostics:?}"
        );
    }

    fn out_tag(ws: &mut VirtualWorkspace) -> String {
        let ty = ws.expr_ty("out_tag");
        ws.humanize_type(ty)
    }

    #[test]
    fn load_layers_acyclic_carry_the_base_value_through_every_depth() {
        for layers in [1, 6, 12, 24] {
            let mut ws = load_workspace();
            def_layers(&mut ws, layers, false);

            assert_eq!(
                out_tag(&mut ws),
                "\"base\"",
                "layers {layers}: base value did not reach the top"
            );
        }
    }

    #[test]
    fn load_layers_cyclic_settle_without_hanging() {
        for layers in [1, 6, 12, 24] {
            let mut ws = load_workspace();
            let top = def_layers(&mut ws, layers, true);
            diagnose(&mut ws, top);
        }
    }

    #[test]
    fn editing_the_base_reaches_the_top_of_the_load_chain() {
        let mut ws = load_workspace();
        def_layers(&mut ws, 24, false);
        assert_eq!(out_tag(&mut ws), "\"base\"");

        let base_uri = ws.virtual_url_generator.new_uri("lua/layers/layer_0.lua");
        ws.analysis
            .update_file_by_uri(&base_uri, Some("return { tag = \"edited\" }\n".to_string()))
            .expect("base edit must stage");

        let chain_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&ws.virtual_url_generator.new_uri("lua/layers/sh_chain.lua"))
            .expect("chain file");
        diagnose(&mut ws, chain_id);
        assert_eq!(
            out_tag(&mut ws),
            "\"edited\"",
            "the edited base value did not reach the top"
        );
    }

    #[test]
    fn load_layers_keep_undefined_members_reported() {
        let mut ws = load_workspace();
        def_layers(&mut ws, 6, false);
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedField,
            r#"
            local chain = include("layer_6.lua")
            local _ = chain.missing_field
            "#,
        ));
    }

    /// Removing a module's top-level return must drop the loader's view of
    /// the include result to nil, warm as well as cold, and re-adding it
    /// must restore the table.
    #[test]
    fn removing_a_modules_return_drops_the_loaders_include_type() {
        let mut ws = load_workspace();
        let loader = ws.def_file(
            "lua/loader.lua",
            "local cfg = include(\"cfg.lua\")\nlocal _ = cfg.tag\n",
        );
        ws.def_file("lua/cfg.lua", "return { tag = \"x\" }\n");
        assert_eq!(ws.humanize_type(ws.local_ty(loader, "cfg")), "table");

        ws.def_file("lua/cfg.lua", "local unused = 1\n");
        assert_eq!(
            ws.humanize_type(ws.local_ty(loader, "cfg")),
            "nil",
            "warm view kept the removed module's return type"
        );

        ws.def_file("lua/cfg.lua", "return { tag = \"x\" }\n");
        assert_eq!(ws.humanize_type(ws.local_ty(loader, "cfg")), "table");
    }
}
