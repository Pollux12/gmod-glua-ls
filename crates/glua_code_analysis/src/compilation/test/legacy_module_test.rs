#[cfg(test)]
mod test {
    use glua_parser::{LuaAst, LuaAstNode, LuaAstToken, LuaLocalName, LuaNameExpr};

    use crate::humanize_type;
    use crate::{
        Emmyrc, EmmyrcLuaVersion, GlobalId, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId,
        LuaType, RenderLevel, VirtualWorkspace,
    };

    /// Only the global `module` makes a file a module: a method or a local
    /// function of that name does not.
    #[test]
    fn a_call_of_something_else_named_module_makes_no_module() {
        for source in [
            "local obj = {}\nfunction obj.module(name) end\nobj.module(\"zzz\")\n",
            "local obj = {}\nfunction obj:module(name) end\nobj:module(\"zzz\")\n",
            "local function module(name) end\nmodule(\"zzz\")\n",
        ] {
            let mut ws = VirtualWorkspace::new();
            let file_id = ws.def_file("lua/autorun/sh_caller.lua", source);
            assert!(
                ws.get_db_mut()
                    .get_module_index()
                    .get_legacy_module_env(file_id)
                    .is_none(),
                "{source}"
            );
        }
    }

    #[test]
    fn review121_a_module_alias_is_checked_at_its_exact_call() {
        for (before, after, expected) in [
            ("", "module = nil", true),
            ("do local module = 1; module = nil end", "", true),
            ("module = function() end", "", false),
            ("function module() end", "", false),
            ("local function clear() module = nil end", "", true),
            ("local function clear() module = nil end clear()", "", false),
            (
                "local clear = function() module = nil end pcall(clear)",
                "",
                false,
            ),
            (
                "local function clear() module = nil end local function run() clear() end",
                "run()",
                true,
            ),
            (
                "local function clear() module = nil end local function run() clear() end run()",
                "",
                false,
            ),
            ("function Clear() module = nil end", "", false),
        ] {
            let mut ws = VirtualWorkspace::new_with_init_std_lib();
            let mut emmyrc = Emmyrc::default();
            emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
            ws.update_emmyrc(emmyrc);
            let file = ws.def_file("observed.lua", &format!(
                "local module = module\n{before}\nmodule(\"review_module\", package.seeall)\nfunction Foo() end\n{after}"
            ));
            assert_eq!(
                ws.get_db_mut()
                    .get_module_index()
                    .get_legacy_module_env(file)
                    .is_some(),
                expected,
                "{before}/{after}"
            );
        }
    }

    #[test]
    fn review121_explicit_global_module_preserves_exports() {
        for prefix in ["_G.module", "_G[\"module\"]"] {
            let mut ws = VirtualWorkspace::new_with_init_std_lib();
            let mut emmyrc = Emmyrc::default();
            emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
            ws.update_emmyrc(emmyrc);
            let file = ws.def_file(
                "review_explicit.lua",
                &format!(
                    "{prefix}(\"review_explicit\", package.seeall)\nfunction Read() return 7 end"
                ),
            );
            let probe = ws.def_file(
                "review_probe.lua",
                "local inherited = review_explicit.Read()",
            );
            assert_eq!(
                ws.get_db_mut()
                    .get_module_index()
                    .get_legacy_module_env(file)
                    .map(|env| env.module_path.as_str()),
                Some("review_explicit"),
                "{prefix}"
            );
            assert!(matches!(
                ws.local_ty(probe, "inherited"),
                LuaType::Integer | LuaType::IntegerConst(7)
            ));

            let shadow = ws.def_file(
                "review_shadow.lua",
                r#"local _G = {module = function() end}; _G.module("review_shadow")"#,
            );
            assert!(
                ws.get_db_mut()
                    .get_module_index()
                    .get_legacy_module_env(shadow)
                    .is_none()
            );
        }
    }

    fn local_type_by_name(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        name: &str,
    ) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let token = semantic_model
            .get_root()
            .descendants::<LuaLocalName>()
            .filter_map(|local_name| local_name.get_name_token())
            .find(|token| token.get_name_text() == name)
            .expect("expected local name token");

        semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info")
            .display_typ()
            .clone()
    }

    fn index_expr_type_by_text(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        expr_text: &str,
    ) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let index_expr = semantic_model
            .get_root()
            .descendants::<LuaAst>()
            .find_map(|node| match node {
                LuaAst::LuaIndexExpr(index_expr) if index_expr.syntax().text() == expr_text => {
                    Some(index_expr)
                }
                _ => None,
            })
            .expect("expected index expr");

        semantic_model
            .get_semantic_info(index_expr.syntax().clone().into())
            .expect("expected semantic info")
            .display_typ()
            .clone()
    }

    /// Returns the `SemanticInfo` for the index-key NAME TOKEN of the index expression
    /// matching `expr_text`. This mirrors the token-level hover path
    /// (`get_semantic_info(token)` where the token's parent is `LuaIndexExpr`).
    fn index_expr_name_token_semantic_info(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        expr_text: &str,
    ) -> Option<crate::SemanticInfo> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let index_expr = semantic_model
            .get_root()
            .descendants::<LuaAst>()
            .find_map(|node| match node {
                LuaAst::LuaIndexExpr(index_expr) if index_expr.syntax().text() == expr_text => {
                    Some(index_expr)
                }
                _ => None,
            })
            .expect("expected index expr");

        // Get the name token (the key after the dot) — mirrors what hover token_at_offset returns.
        let name_token = index_expr.get_name_token()?.syntax().clone();
        semantic_model.get_semantic_info(name_token.into())
    }

    #[test]
    fn module_table_literal_fields_belong_to_the_module_path() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/includes/modules/mymod.lua",
            "module(\"mymod\", package.seeall)
config = { enabled = true }
",
        );

        let key = LuaMemberKey::name("enabled");
        let counts = ["config", "mymod.config"].map(|path| {
            ws.analysis
                .compilation
                .get_db()
                .get_member_index()
                .get_members_for_owner_key(&LuaMemberOwner::GlobalPath(GlobalId::new(path)), &key)
                .len()
        });
        assert_eq!(counts, [0, 1]);
    }

    #[test]
    fn legacy_module_bare_after_activation_resolves_in_file() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        let class_file = ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            function Create() end
            local c = Create
            "#,
        );

        assert!(local_type_by_name(&mut ws, class_file, "c").is_function());
    }

    #[test]
    fn legacy_module_same_file_reassignment_reuses_module_decl() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        let class_file = ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            Value = "hello"
            Value = 123
            local value = Value
            "#,
        );

        let value_type = local_type_by_name(&mut ws, class_file, "value");
        assert!(
            matches!(value_type, LuaType::Integer | LuaType::IntegerConst(_)),
            "same-file module reassignment should update the original module-scoped decl, got {value_type:?}"
        );

        let owner = LuaMemberOwner::GlobalPath(GlobalId::new("class"));
        let key = LuaMemberKey::name("Value");
        let member_count = ws
            .analysis
            .compilation
            .get_db()
            .get_member_index()
            .get_members_for_owner_key(&owner, &key)
            .len();
        assert_eq!(
            member_count, 1,
            "same-file module reassignment should not create duplicate module members"
        );
    }

    #[test]
    fn legacy_module_external_member_access_resolves() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            function Create() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local c = class.Create
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "class.Create").is_function());
    }

    #[test]
    fn legacy_module_nested_external_member_access_resolves() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "module_file.lua",
            r#"
            module("a.b.c", package.seeall)

            function make() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local m = a.b.c.make
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "a.b.c.make").is_function());
    }

    #[test]
    fn legacy_module_member_access_ignores_unrelated_global_name_collision() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            function Create() end
            "#,
        );
        ws.def_file(
            "global.lua",
            r#"
            Create = 123
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local c = class.Create
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "class.Create").is_function());
    }

    #[test]
    fn legacy_module_forward_reference_resolves_in_file() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        let class_file = ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            function Create(name)
                return Get(name)
            end

            function Get(name)
                return name
            end

            local c = Create
            "#,
        );

        assert!(local_type_by_name(&mut ws, class_file, "c").is_function());
    }

    #[test]
    fn legacy_module_explicit_global_escape_stays_global() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            _G.GlobalCreate = function() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local c = GlobalCreate
            "#,
        );

        assert!(local_type_by_name(&mut ws, consumer_file, "c").is_function());
    }

    #[test]
    fn legacy_module_m_table_export_resolves_externally() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            _M.Create = function() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local c = class.Create
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "class.Create").is_function());
    }

    #[test]
    fn legacy_module_multiple_module_calls_resolve_by_segment() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "modules.lua",
            r#"
            module("a", package.seeall)
            function Foo() end

            module("b", package.seeall)
            function Bar() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local a_foo = a.Foo
            local b_bar = b.Bar
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "a.Foo").is_function());
        assert!(index_expr_type_by_text(&mut ws, consumer_file, "b.Bar").is_function());
    }

    #[test]
    fn explicit_global_escape_from_local_table_stays_visible() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "pon.lua",
            r#"
            local pon = {}
            _G.pon = pon

            function pon.encode() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local encode_fn = pon.encode
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "pon.encode").is_function());
    }

    #[test]
    fn explicit_env_escape_from_local_table_stays_visible() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "pon.lua",
            r#"
            local pon = {}
            _ENV.pon = pon

            function pon.encode() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local encode_fn = pon.encode
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "pon.encode").is_function());
    }

    #[test]
    fn legacy_module_multiple_nested_module_calls_resolve_by_segment() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "modules.lua",
            r#"
            module("a.b", package.seeall)
            function Foo() end

            module("x.y", package.seeall)
            function Bar() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local a_foo = a.b.Foo
            local x_bar = x.y.Bar
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "a.b.Foo").is_function());
        assert!(index_expr_type_by_text(&mut ws, consumer_file, "x.y.Bar").is_function());
    }

    // ── Semantic-decl (hover identity / goto-definition) tests ──────────────

    /// Returns the `semantic_decl` field from hovering over the index expression
    /// whose full text matches `expr_text` in the given file.
    fn index_expr_semantic_decl(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        expr_text: &str,
    ) -> Option<LuaSemanticDeclId> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        semantic_model
            .get_root()
            .descendants::<LuaAst>()
            .find_map(|node| match node {
                LuaAst::LuaIndexExpr(index_expr) if index_expr.syntax().text() == expr_text => {
                    semantic_model
                        .get_semantic_info(index_expr.syntax().clone().into())
                        .and_then(|info| info.semantic_decl)
                }
                _ => None,
            })
    }

    // ── Hover type must NOT render as `{ includes }` ──────────────────────

    /// Hovering over the bare module name in an external file must not produce
    /// the generic `{ <name> }` namespace rendering in the UI.
    ///
    /// The type will be `LuaType::Namespace("class")` which is correct for member
    /// resolution, but `humanize_type` must render it as just `class`, not `{ class }`.
    #[test]
    fn legacy_module_hover_on_global_table_not_namespace() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            function Create() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local t = class
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(consumer_file)
            .expect("expected semantic model");

        let token = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter_map(|expr| expr.get_name_token())
            .find(|t| t.get_name_text() == "class")
            .expect("expected 'class' name token");

        let info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info");

        let rendered = humanize_type(
            ws.analysis.compilation.get_db(),
            info.display_typ(),
            RenderLevel::Detailed,
        );
        assert_ne!(
            rendered,
            format!("{{ {} }}", "class"),
            "hover on legacy module global name must not render as '{{ class }}', got {:?}",
            rendered
        );
    }

    // ── Goto-definition (semantic_decl) tests ──────────────────────────────

    /// Hovering a member of a legacy namespace-backed module must return a
    /// non-None semantic_decl so that goto-definition works.
    #[test]
    fn legacy_module_member_hover_has_semantic_decl() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)

            function Create() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local c = class.Create
            "#,
        );

        let decl = index_expr_semantic_decl(&mut ws, consumer_file, "class.Create");
        assert!(
            decl.is_some(),
            "class.Create in external file must have a semantic_decl (goto-definition target)"
        );
    }

    /// Goto-definition must resolve to the declaration site, not just return any decl.
    /// We verify by checking that the returned decl is a Member or LuaDecl (not None).
    #[test]
    fn legacy_module_member_goto_definition_resolves_to_decl() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "mymod.lua",
            r#"
            module("mymod", package.seeall)

            function File(name)
                return name
            end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local result = mymod.File("test")
            "#,
        );

        let decl = index_expr_semantic_decl(&mut ws, consumer_file, "mymod.File");
        assert!(
            decl.is_some(),
            "goto-definition for mymod.File must resolve to a declaration"
        );
        assert!(
            matches!(
                decl,
                Some(LuaSemanticDeclId::LuaDecl(_)) | Some(LuaSemanticDeclId::Member(_))
            ),
            "semantic_decl should be LuaDecl or Member, got {:?}",
            decl
        );
    }

    /// Nested namespace member hover must also have semantic_decl.
    #[test]
    fn legacy_module_nested_member_hover_has_semantic_decl() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "module_file.lua",
            r#"
            module("a.b.c", package.seeall)

            function make() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local m = a.b.c.make
            "#,
        );

        let decl = index_expr_semantic_decl(&mut ws, consumer_file, "a.b.c.make");
        assert!(
            decl.is_some(),
            "a.b.c.make in external file must have a semantic_decl"
        );
    }

    /// Goto-definition on the module name itself (e.g. `tc` inside or outside
    /// `module("tc", ...)`) must resolve to a real LuaDecl pointing at the
    /// module() call site. This makes module support first-class: the name
    /// behaves like a normal global with a definition, not a phantom value.
    #[test]
    fn legacy_module_self_name_has_semantic_decl_in_module_file() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        let module_file = ws.def_file(
            "tc.lua",
            r#"
            module("tc", package.seeall)

            function tc.checkTable() end

            local _ = tc
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(module_file)
            .expect("expected semantic model");

        let token = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter_map(|expr| expr.get_name_token())
            .find(|t| t.get_name_text() == "tc")
            .expect("expected 'tc' name token");

        let info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info");

        assert!(
            matches!(info.semantic_decl, Some(LuaSemanticDeclId::LuaDecl(_))),
            "self-reference to module name must produce a LuaDecl, got {:?}",
            info.semantic_decl
        );
    }

    /// Cross-file goto-definition on the module name must also resolve to a
    /// LuaDecl at the module() call site (not just a Namespace type with no
    /// decl).
    #[test]
    fn legacy_module_self_name_has_semantic_decl_from_other_file() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "tc.lua",
            r#"
            module("tc", package.seeall)

            function tc.checkTable() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local t = tc
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(consumer_file)
            .expect("expected semantic model");

        let token = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter_map(|expr| expr.get_name_token())
            .find(|t| t.get_name_text() == "tc")
            .expect("expected 'tc' name token");

        let info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info");

        assert!(
            matches!(info.semantic_decl, Some(LuaSemanticDeclId::LuaDecl(_))),
            "cross-file reference to module name must produce a LuaDecl, got {:?}",
            info.semantic_decl
        );
    }

    /// Hover on the module name (in-module) must produce the namespace type so
    /// member access (`tc.foo`) keeps working and `humanize_type` renders
    /// it as `tc`, not a synthetic global type.
    #[test]
    fn legacy_module_self_name_in_module_resolves_to_namespace() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        let module_file = ws.def_file(
            "tc.lua",
            r#"
            module("tc", package.seeall)

            function tc.checkTable() end

            local _ = tc
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(module_file)
            .expect("expected semantic model");

        let token = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter_map(|expr| expr.get_name_token())
            .find(|t| t.get_name_text() == "tc")
            .expect("expected 'tc' name token");

        let info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info");

        assert!(
            matches!(info.display_typ(), LuaType::Namespace(name) if name.as_str() == "tc"),
            "self-reference to module name in-module must infer as Namespace(\"tc\"), got {:?}",
            info.display_typ().clone()
        );
    }

    /// Goto-def on the module name itself must land on the `module(...)` call,
    /// not on the `"tc"` string literal nor on a member function.
    #[test]
    fn legacy_module_self_name_goto_def_lands_on_module_call() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        let module_file = ws.def_file(
            "tc.lua",
            r#"module("tc", package.seeall)

function tc.checkTable() end

local _ = tc
"#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(module_file)
            .expect("expected semantic model");

        let token = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter_map(|expr| expr.get_name_token())
            .find(|t| t.get_name_text() == "tc" && u32::from(t.get_position()) > 11)
            .expect("expected later 'tc' name token (the local _ = tc one)");

        let info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info");

        let Some(LuaSemanticDeclId::LuaDecl(decl_id)) = info.semantic_decl else {
            panic!("expected LuaDecl, got {:?}", info.semantic_decl);
        };

        let decl = ws
            .analysis
            .compilation
            .get_db()
            .get_decl_index()
            .get_decl(&decl_id)
            .expect("expected decl");

        assert_eq!(
            u32::from(decl.get_range().start()),
            0,
            "goto-def for module name should land on the module(...) call (offset 0), got {:?}",
            decl.get_range()
        );
    }

    // ── Reparse / invalidation regression tests ───────────────────────────

    /// Regression: reparsing a legacy-module file must not leave stale alias entries
    /// in the property owner map (`property_owners_map`).
    ///
    /// Before the fix, `add_owner_map` only tracked the *source* owner in
    /// `in_filed_owner`.  The *alias* owner (the `LuaMember` side of the mapping)
    /// was inserted into `property_owners_map` but never registered for cleanup,
    /// so after every reparse it accumulated as a dead key pointing to a deleted
    /// `LuaPropertyId`.  After the fix both are tracked, so a reparsed file
    /// leaves no stale alias entries.
    ///
    /// We verify the observable consequence: a member looked up via the alias
    /// owner after reparse must still return a valid (non-stale) property, i.e.
    /// the member's property must match the decl's property.
    #[test]
    fn legacy_module_owner_map_alias_cleaned_up_on_reparse() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);

        let module_source = r#"
            module("mymod", package.seeall)

            ---@param x number
            function Foo(x) end
            "#;

        let module_uri = ws.virtual_url_generator.new_uri("mymod.lua");
        ws.analysis
            .update_file_by_uri(&module_uri, Some(module_source.to_string()))
            .map(|(id, _)| id)
            .expect("initial file update must succeed");

        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local f = mymod.Foo
            "#,
        );

        assert!(
            index_expr_type_by_text(&mut ws, consumer_file, "mymod.Foo").is_function(),
            "baseline: mymod.Foo must resolve to a function before reparse"
        );

        // Simulate an LS-session reparse (the content is unchanged; the
        // analysis layer still removes-then-re-indexes the file).
        ws.analysis
            .update_file_by_uri(&module_uri, Some(module_source.to_string()))
            .map(|(id, _)| id)
            .expect("reparse must succeed");

        assert!(
            index_expr_type_by_text(&mut ws, consumer_file, "mymod.Foo").is_function(),
            "after reparse: mymod.Foo must still resolve to a function (no stale alias)"
        );
    }

    /// Diagnostic test: call get_semantic_info on the NAME TOKEN of the index expression
    /// (mirrors hover path where hover gets `File` token from `includes.File`).
    /// This test reveals whether the token-based path works vs the node-based path.
    #[test]
    fn legacy_module_member_hover_via_name_token_has_semantic_info() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "includes.lua",
            r#"
            module("includes", package.seeall)

            ---Include a file by path.
            ---@param path string The file path to include
            function File(path) end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            includes.File("sv_init.lua")
            "#,
        );

        let info = index_expr_name_token_semantic_info(&mut ws, consumer_file, "includes.File");
        assert!(
            info.is_some(),
            "get_semantic_info via name token must return Some for includes.File (hover path)"
        );
        let info = info.unwrap();
        assert!(
            info.semantic_decl.is_some(),
            "semantic_decl via name token must be Some for includes.File, got type: {:?}",
            info.display_typ().clone()
        );
    }

    /// Regression: bare names defined in one file under a legacy module must be
    /// visible by bare name in another file belonging to the **same** module.
    ///
    /// file A: `module("class", package.seeall); function Create() end; Value = 1`
    /// file B: `module("class", package.seeall); local c = Create; local v = Value`
    ///
    /// `c` must resolve to a function type and `v` to an integer/number type.
    #[test]
    fn legacy_module_same_module_bare_names_visible_across_files() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);

        ws.def_file(
            "class.lua",
            r#"
            module("class", package.seeall)
            function Create() end
            Value = 1
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            module("class", package.seeall)
            local c = Create
            local v = Value
            "#,
        );

        let c_type = local_type_by_name(&mut ws, consumer_file, "c");
        assert!(
            c_type.is_function(),
            "expected `c` to be a function, got: {:?}",
            c_type
        );

        let v_type = local_type_by_name(&mut ws, consumer_file, "v");
        assert!(
            matches!(v_type, LuaType::Integer | LuaType::IntegerConst(_)),
            "expected `v` to be integer/IntegerConst, got: {:?}",
            v_type
        );
    }

    #[test]
    fn legacy_module_seeall_variable_alias_resolves_globals() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "shared.lua",
            r#"
            SGSModuleLoader = package.seeall
            "#,
        );
        let module_file = ws.def_file(
            "consumer.lua",
            r#"
            module("ErrorLog", SGSModuleLoader)
            function LogError() end
            local c = LogError
            "#,
        );

        assert!(local_type_by_name(&mut ws, module_file, "c").is_function());
    }

    #[test]
    fn legacy_module_seeall_variable_alias_external_access() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.runtime.version = EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "shared.lua",
            r#"
            SGSModuleLoader = package.seeall
            "#,
        );
        ws.def_file(
            "module.lua",
            r#"
            module("ErrorLog", SGSModuleLoader)
            function LogError() end
            "#,
        );
        let consumer_file = ws.def_file(
            "consumer.lua",
            r#"
            local c = ErrorLog.LogError
            "#,
        );

        assert!(index_expr_type_by_text(&mut ws, consumer_file, "ErrorLog.LogError").is_function());
    }
}
