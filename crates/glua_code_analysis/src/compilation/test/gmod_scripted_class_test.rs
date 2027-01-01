#[cfg(test)]
mod test {
    use glua_parser::{
        LuaAst, LuaAstNode, LuaAstToken, LuaExpr, LuaFuncStat, LuaIndexKey, LuaLocalName,
        LuaNameExpr, LuaVarExpr,
    };
    use googletest::prelude::*;
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    use crate::{
        DiagnosticCode, Emmyrc, EmmyrcGmodScriptedClassScopeEntry, GlobalId, GmodClassCallLiteral,
        LuaMemberId, LuaMemberKey, LuaMemberOwner, LuaSemanticDeclId, LuaSignatureId, LuaType,
        LuaTypeDeclId, VirtualWorkspace,
    };

    fn legacy_scope(pattern: &str) -> EmmyrcGmodScriptedClassScopeEntry {
        EmmyrcGmodScriptedClassScopeEntry::LegacyGlob(pattern.to_string())
    }

    fn legacy_scopes(patterns: &[&str]) -> Vec<EmmyrcGmodScriptedClassScopeEntry> {
        patterns
            .iter()
            .map(|pattern| legacy_scope(pattern))
            .collect()
    }

    fn data_table_workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lua/includes/glua_ls_data_table_types.lua",
            &format!(
                r#"
            ---@meta
            ---@class Entity
            local Entity = {{}}
            ---@class Weapon: Entity
            local Weapon = {{}}
            ---@class Vector
            local Vector = {{}}
            ---@class Angle
            local Angle = {{}}
            {}
            "#,
                crate::test_lib::GMOD_CALL_ARG_BUILTINS_FIXTURE
            ),
        );
        ws
    }

    fn index_expr_type(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        expr_text: &str,
    ) -> LuaType {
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
                        .map(|info| info.display_typ().clone())
                }
                _ => None,
            })
            .expect("expected semantic info for index expr")
    }

    fn index_expr_prefix_type(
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
            .descendants::<glua_parser::LuaIndexExpr>()
            .find(|index_expr| index_expr.syntax().text() == expr_text)
            .expect("expected index expr");
        let prefix_expr = index_expr.get_prefix_expr().expect("expected prefix expr");

        semantic_model
            .infer_expr(prefix_expr)
            .expect("expected inferred prefix expr type")
    }

    fn assign_value_type(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        lhs_text: &str,
    ) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let assign_stat = semantic_model
            .get_root()
            .descendants::<glua_parser::LuaAssignStat>()
            .find(|assign_stat| {
                assign_stat
                    .get_var_and_expr_list()
                    .0
                    .into_iter()
                    .any(|var| var.syntax().text() == lhs_text)
            })
            .expect("expected assignment stat");
        let (vars, exprs) = assign_stat.get_var_and_expr_list();
        let index = vars
            .iter()
            .position(|var| var.syntax().text() == lhs_text)
            .expect("expected matching LHS variable");
        let expr = exprs
            .get(index)
            .cloned()
            .expect("expected corresponding assignment value");

        semantic_model
            .infer_expr(expr)
            .expect("expected inferred assignment value type")
    }

    fn local_name_type(ws: &mut VirtualWorkspace, file_id: crate::FileId, name: &str) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let local_name = semantic_model
            .get_root()
            .descendants::<LuaLocalName>()
            .find(|local_name| {
                local_name
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == name)
            })
            .expect("expected local name");
        let token = local_name
            .get_name_token()
            .expect("expected local name token");

        semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .map(|info| info.display_typ().clone())
            .expect("expected semantic info for local name")
    }

    fn local_assignment_value_type(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        name: &str,
    ) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let local_stat = semantic_model
            .get_root()
            .descendants::<glua_parser::LuaLocalStat>()
            .find(|local_stat| {
                local_stat.get_local_name_list().any(|local_name| {
                    local_name
                        .get_name_token()
                        .is_some_and(|token| token.get_name_text() == name)
                })
            })
            .expect("expected local assignment");
        let name_index = local_stat
            .get_local_name_list()
            .position(|local_name| {
                local_name
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == name)
            })
            .expect("expected local name in assignment");
        let expr = local_stat
            .get_value_exprs()
            .nth(name_index)
            .expect("expected local assignment value");

        semantic_model
            .infer_expr(expr)
            .expect("expected inferred local assignment value type")
    }

    fn super_types_of(ws: &mut VirtualWorkspace, class_name: &str) -> Vec<LuaType> {
        let db = ws.get_db_mut();
        db.get_type_index()
            .get_super_types_iter(&LuaTypeDeclId::global(class_name))
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default()
    }

    fn add_gamemode_gm_library(ws: &mut VirtualWorkspace) {
        let library_root = ws.virtual_url_generator.new_path("__test_library_gm");
        ws.analysis.add_library_workspace(library_root.clone());
        let library_uri =
            lsp_types::Uri::parse_from_file_path(&library_root.join("gm.lua")).unwrap();
        ws.analysis
            .update_file_by_uri(
                &library_uri,
                Some(
                    r#"
                ---@class GM
                function GM:SetupMove(ply, mv, cmd) end
                "#
                    .to_string(),
                ),
            )
            .map(|(id, _)| id);
    }

    #[gtest]
    fn test_extracts_scripted_class_call_literals() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        let file_id = ws.def_file(
            "lua/entities/entities_test.lua",
            r#"
            DEFINE_BASECLASS("base_anim")
            AccessorFunc(ENT, "m_iHealth", "Health", true)
            ENT:NetworkVar("Float", 0, "MoveSpeed", nil)
        "#,
        );

        let metadata = ws
            .get_db_mut()
            .get_gmod_class_metadata_index()
            .get_file_metadata(&file_id)
            .cloned()
            .expect("expected scripted class metadata");

        assert_eq!(metadata.define_baseclass_calls.len(), 1);
        assert_eq!(
            metadata.define_baseclass_calls[0].literal_args,
            vec![Some(GmodClassCallLiteral::String("base_anim".to_string()))]
        );

        assert_eq!(metadata.accessor_func_calls.len(), 1);
        assert_eq!(
            metadata.accessor_func_calls[0].literal_args,
            vec![
                Some(GmodClassCallLiteral::NameRef("ENT".to_string())),
                Some(GmodClassCallLiteral::String("m_iHealth".to_string())),
                Some(GmodClassCallLiteral::String("Health".to_string())),
                Some(GmodClassCallLiteral::Boolean(true))
            ]
        );

        assert_eq!(metadata.network_var_calls.len(), 1);
        assert_eq!(
            metadata.network_var_calls[0].literal_args,
            vec![
                Some(GmodClassCallLiteral::String("Float".to_string())),
                Some(GmodClassCallLiteral::Integer(0)),
                Some(GmodClassCallLiteral::String("MoveSpeed".to_string())),
                Some(GmodClassCallLiteral::Nil)
            ]
        );
    }

    #[gtest]
    fn test_scripted_class_index_clears_on_reparse_without_patterns() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        let file_name = "lua/entities/scripted.lua";

        let file_id = ws.def_file(file_name, r#"DEFINE_BASECLASS("base_anim")"#);
        assert!(
            ws.get_db_mut()
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .is_some()
        );

        ws.def_file(file_name, "local value = 1");
        assert!(
            ws.get_db_mut()
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .is_none()
        );
    }

    #[gtest]
    fn test_scripted_class_metadata_disabled_when_gmod_disabled() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = false;
        ws.update_emmyrc(emmyrc);
        let file_id = ws.def(r#"DEFINE_BASECLASS("base_anim")"#);
        assert!(
            ws.get_db_mut()
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .is_none()
        );
    }

    #[gtest]
    fn test_scripted_class_scope_filters_metadata_collection() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let allowed_file_id = ws.def_file(
            "lua/entities/entities_test.lua",
            r#"
            DEFINE_BASECLASS("base_anim")
            AccessorFunc(ENT, "m_iHealth", "Health", true)
        "#,
        );
        let denied_file_id = ws.def_file(
            "lua/autorun/ignored.lua",
            r#"
            DEFINE_BASECLASS("base_anim")
            AccessorFunc(ENT, "m_iHealth", "Health", true)
        "#,
        );

        let allowed_metadata = ws
            .get_db_mut()
            .get_gmod_class_metadata_index()
            .get_file_metadata(&allowed_file_id)
            .cloned()
            .expect("expected scoped metadata for allowed scripted-class file");
        assert_eq!(allowed_metadata.define_baseclass_calls.len(), 1);
        assert_eq!(allowed_metadata.accessor_func_calls.len(), 1);

        let denied_metadata = ws
            .get_db_mut()
            .get_gmod_class_metadata_index()
            .get_file_metadata(&denied_file_id)
            .cloned()
            .expect("expected DEFINE_BASECLASS metadata for out-of-scope file");
        assert_eq!(denied_metadata.define_baseclass_calls.len(), 1);
        // AccessorFunc is always collected regardless of scripted class scope,
        // since it's used by VGUI panels and other non-entity code.
        assert_eq!(denied_metadata.accessor_func_calls.len(), 1);
    }

    #[gtest]
    fn test_scripted_class_scope_matches_nested_entities_folder_anywhere() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "addons/mygamemode/gamemode/entities/entities_test/shared.lua",
            r#"DEFINE_BASECLASS("base_anim")"#,
        );

        assert!(
            ws.get_db_mut()
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .is_some()
        );
    }

    #[gtest]
    fn test_plugin_scope_binds_plugin_decl_to_scoped_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("plugins/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "plugins/vehicles/sh_plugin.lua",
            r#"
            local PLUGIN = {}

            function PLUGIN:PlayerSpawn(client)
            end
        "#,
        );

        let plugin_decl_id = {
            let db = ws.get_db_mut();
            let decl_tree = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("expected decl tree");
            decl_tree
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == "PLUGIN" && decl.is_local())
                .expect("expected local PLUGIN declaration")
                .get_id()
        };

        {
            let db = ws.get_db_mut();
            let type_cache = db
                .get_type_index()
                .get_type_cache(&plugin_decl_id.into())
                .expect("expected PLUGIN declaration type cache");
            assert_eq!(
                type_cache.as_type(),
                &LuaType::Def(LuaTypeDeclId::global("vehicles"))
            );

            let plugin_class_id = LuaTypeDeclId::global("vehicles");
            let plugin_class_decl = db
                .get_type_index()
                .get_type_decl(&plugin_class_id)
                .expect("expected inferred plugin class declaration");
            assert!(plugin_class_decl.is_class());

            let super_types = db
                .get_type_index()
                .get_super_types(&plugin_class_id)
                .expect("expected inferred plugin super types");
            assert!(
                super_types
                    .iter()
                    .any(|ty| ty == &LuaType::Ref(LuaTypeDeclId::global("PLUGIN")))
            );
            assert!(
                super_types
                    .iter()
                    .any(|ty| ty == &LuaType::Ref(LuaTypeDeclId::global("GM")))
            );
        }
    }

    #[gtest]
    fn test_schema_scope_binds_aliases_to_global_singleton() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        let file_id = ws.def_file(
            "lua/example_framework/modules/schema/sh_schema.lua",
            r#"
            Schema.name = "Example RP"
            function Schema:PlayerSpawn(client) end
            "#,
        );
        let class_id = LuaTypeDeclId::global("SCHEMA");

        let db = ws.get_db_mut();
        let scope_info = db
            .get_gmod_infer_index()
            .get_scoped_class_info(&file_id)
            .expect("expected schema scope info");
        assert_eq!(scope_info.class_name, "SCHEMA");
        let decl_tree = db
            .get_decl_index()
            .get_decl_tree(&file_id)
            .expect("expected schema declaration tree");
        for global_name in ["SCHEMA", "Schema"] {
            let decl = decl_tree
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == global_name && decl.is_global())
                .unwrap_or_else(|| panic!("expected synthetic {global_name} declaration"));
            let type_cache = db
                .get_type_index()
                .get_type_cache(&decl.get_id().into())
                .unwrap_or_else(|| panic!("expected {global_name} type cache"));
            assert_eq!(type_cache.as_type(), &LuaType::Def(class_id.clone()));
        }

        let class_decl = db
            .get_type_index()
            .get_type_decl(&class_id)
            .expect("expected inferred schema singleton class declaration");
        assert!(class_decl.is_class());
        let super_types = db
            .get_type_index()
            .get_super_types(&class_id)
            .expect("expected schema singleton super types");
        assert!(
            super_types
                .iter()
                .any(|typ| typ == &LuaType::Ref(LuaTypeDeclId::global("GM")))
        );
    }

    #[gtest]
    fn test_player_class_scope_binds_player_decl_to_scoped_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        // Use the DEFAULT scopes (which include the player_classes definition).
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        // The PlayerClass authoring annotation (mirrors custom/class.PlayerClass.lua).
        // Note the authoring class is named `PlayerClass`, not `PLAYER`, because
        // `PLAYER` is already a GMod enum alias (PLAYER_IDLE, ...).
        ws.def_file(
            "annotations/player.lua",
            r#"
            ---@meta
            ---@class Player
            local Player = {}
            function Player:GiveAmmo(amount, name) end

            ---@class PlayerClass
            ---@field Player Player
            PlayerClass = {}
        "#,
        );

        // The base player class — also authors `local PLAYER` and registers it,
        // reproducing the real two-file scenario (base + sandbox).
        ws.def_file(
            "garrysmod/gamemodes/base/gamemode/player_class/player_default.lua",
            r#"
            local PLAYER = {}
            PLAYER.WalkSpeed = 400

            function PLAYER:SetupDataTables()
            end

            function PLAYER:Loadout()
                self.Player:GiveAmmo(1, "Pistol")
            end

            player_manager.RegisterClass("player_default", PLAYER, nil)
        "#,
        );

        let file_id = ws.def_file(
            "garrysmod/gamemodes/sandbox/gamemode/player_class/player_sandbox.lua",
            r#"
            DEFINE_BASECLASS("player_default")
            local PLAYER = {}

            function PLAYER:SetupDataTables()
                BaseClass.SetupDataTables(self)
            end

            function PLAYER:Loadout()
                self.Player:GiveAmmo(1, "Pistol")
            end

            player_manager.RegisterClass("player_sandbox", PLAYER, "player_default")
        "#,
        );

        let player_decl_id = {
            let db = ws.get_db_mut();
            let decl_tree = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("expected decl tree");
            decl_tree
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == "PLAYER" && decl.is_local())
                .expect("expected local PLAYER declaration")
                .get_id()
        };

        let db = ws.get_db_mut();
        let type_cache = db
            .get_type_index()
            .get_type_cache(&player_decl_id.into())
            .expect("expected PLAYER declaration type cache");
        assert_eq!(
            type_cache.as_type(),
            &LuaType::Def(LuaTypeDeclId::global("player_sandbox"))
        );

        let player_class_id = LuaTypeDeclId::global("player_sandbox");
        let super_types = db
            .get_type_index()
            .get_super_types(&player_class_id)
            .expect("expected inferred player class super types");
        assert!(
            super_types
                .iter()
                .any(|ty| ty == &LuaType::Ref(LuaTypeDeclId::global("PlayerClass"))),
            "player_sandbox should inherit the PlayerClass authoring class, got {super_types:?}"
        );

        // `self.Player` inside a PLAYER method must resolve to the Player class
        // (inherited via the PLAYER authoring class).
        let self_player_ty = index_expr_type(&mut ws, file_id, "self.Player");
        assert_eq!(
            self_player_ty,
            LuaType::Ref(LuaTypeDeclId::global("Player")),
            "self.Player should resolve to Player, got {self_player_ty:?}"
        );
    }

    #[gtest]
    fn a_hook_two_plugins_override_types_each_override_from_the_hook() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_files(vec![
            (
                "lua/aaa_annotations/gm.lua",
                "---@class Player
---@param victim Player
function GM:PlayerDeath(victim, inflictor, attacker) end
",
            ),
            (
                "gamemodes/cityrp/gamemode/core/libraries/sh_plugin.lua",
                "--- @class PLUGIN
",
            ),
            (
                "gamemodes/cityrp/plugins/accessories/sv_plugin.lua",
                "---@type PLUGIN
local PLUGIN = PLUGIN
function PLUGIN:PlayerDeath(client)
    local _ = client
end
",
            ),
            (
                "gamemodes/cityrp/plugins/kevlar/sv_init.lua",
                "---@type PLUGIN
local PLUGIN = PLUGIN
function PLUGIN:PlayerDeath(ply)
    local _ = ply
end
",
            ),
        ]);

        let digest = ws.semantic_digest();
        for param in ["client", "ply"] {
            let suffix = format!(": {param} = Player");
            expect_true!(
                digest.iter().any(|line| line.ends_with(&suffix)),
                "{param} should take the hook's Player, digest: {digest:#?}"
            );
        }
    }

    #[gtest]
    fn test_plugin_scope_binds_plugin_decl_with_self_reference_initializer() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("plugins/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "plugins/vehicles/sh_plugin.lua",
            r#"
            local PLUGIN = PLUGIN ---@diagnostic disable-line: undefined-global

            function PLUGIN:PlayerSpawn(client)
            end
        "#,
        );

        let plugin_decl_id = {
            let db = ws.get_db_mut();
            let decl_tree = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("expected decl tree");
            decl_tree
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == "PLUGIN" && decl.is_local())
                .expect("expected local PLUGIN declaration")
                .get_id()
        };

        let db = ws.get_db_mut();
        let type_cache = db
            .get_type_index()
            .get_type_cache(&plugin_decl_id.into())
            .expect("expected PLUGIN declaration type cache");
        assert_eq!(
            type_cache.as_type(),
            &LuaType::Def(LuaTypeDeclId::global("vehicles"))
        );

        let local_name = ws.get_node::<LuaLocalName>(file_id);
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let token = local_name
            .get_name_token()
            .expect("expected local PLUGIN name token");
        let semantic_info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info for local PLUGIN name");
        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("vehicles"))
        );
    }

    #[gtest]
    fn test_plugin_scope_binding_respects_scope_filters() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "plugins/vehicles/sh_plugin.lua",
            r#"
            local PLUGIN = {}
        "#,
        );

        let plugin_decl_id = {
            let db = ws.get_db_mut();
            let decl_tree = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("expected decl tree");
            decl_tree
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == "PLUGIN" && decl.is_local())
                .expect("expected local PLUGIN declaration")
                .get_id()
        };

        let db = ws.get_db_mut();
        let type_cache = db
            .get_type_index()
            .get_type_cache(&plugin_decl_id.into())
            .expect("expected PLUGIN declaration type cache");
        assert_ne!(
            type_cache.as_type(),
            &LuaType::Def(LuaTypeDeclId::global("vehicles"))
        );
    }

    #[gtest]
    fn test_entity_scope_infers_ent_reference_to_scoped_class_without_local_decl() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "plugins/vehicles/entities/entities/vehicles_money/sh_init.lua",
            r#"
            ENT.Type = "anim"
            ENT.Base = "base_gmodentity"
        "#,
        );

        let name_expr = ws.get_node::<LuaNameExpr>(file_id);
        let token = name_expr.get_name_token().expect("expected ENT name token");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let semantic_info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info for ENT");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("vehicles_money"))
        );
    }

    /// Which files are scripted scopes is worked out again when a file joins
    /// the workspace after it loaded.
    #[gtest]
    fn an_entity_file_created_after_the_workspace_loaded_binds_its_ent() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/entities/first_entity/shared.lua",
            "ENT.Type = \"anim\"
",
        );

        let file_id = ws.def_file(
            "lua/entities/second_entity/shared.lua",
            "ENT.Type = \"anim\"
",
        );

        assert_eq!(
            index_expr_prefix_type(&mut ws, file_id, "ENT.Type"),
            LuaType::Def(LuaTypeDeclId::global("second_entity"))
        );
    }

    #[gtest]
    fn test_entity_scope_ent_decl_is_local_and_not_indexed_globally() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "entities/entities/cityrp_money/sh_init.lua",
            r#"
            ENT = ENT or {}
            ENT.Type = "anim"
            ENT.Base = "base_gmodentity"
        "#,
        );

        let db = ws.get_db_mut();
        let (ent_decl_id, ent_decl_is_local) = {
            let decl_tree = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("expected decl tree");
            let ent_decl = decl_tree
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == "ENT")
                .expect("expected ENT declaration");
            (ent_decl.get_id(), ent_decl.is_local())
        };

        assert!(ent_decl_is_local, "expected ENT declaration to be local");

        let has_ent_global_decl = db
            .get_global_index()
            .get_global_decl_ids("ENT")
            .is_some_and(|decl_ids| decl_ids.contains(&ent_decl_id));
        assert!(
            !has_ent_global_decl,
            "expected ENT declaration to be excluded from global index"
        );

        let has_ent_global_refs_in_file = db
            .get_reference_index()
            .get_global_file_references("ENT", file_id)
            .is_some_and(|refs| !refs.is_empty());
        assert!(
            !has_ent_global_refs_in_file,
            "expected no global ENT references for scripted-scope file"
        );
    }

    #[gtest]
    fn test_entity_scope_shadowed_ent_assignment_does_not_bind_scoped_class_member() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "entities/entities/shadowed_ent/init.lua",
            r#"
            local ENT = {}
            ENT.LocalOnly = 1
        "#,
        );

        let db = ws.get_db_mut();
        let member_names: Vec<_> = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("shadowed_ent")))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect()
            })
            .unwrap_or_default();

        assert!(
            !member_names.contains(&"LocalOnly".to_string()),
            "shadowed local ENT assignment should not bind to scripted class members: {member_names:?}"
        );
    }

    #[gtest]
    fn test_entity_scope_shadowed_ent_method_self_does_not_bind_scoped_class_member() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "entities/entities/shadowed_method_ent/init.lua",
            r#"
            local ENT = {}
            function ENT:Build()
                self.LocalOnly = 1
            end
        "#,
        );

        let db = ws.get_db_mut();
        let member_names: Vec<_> = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global(
                "shadowed_method_ent",
            )))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect()
            })
            .unwrap_or_default();

        assert!(
            !member_names.contains(&"Build".to_string())
                && !member_names.contains(&"LocalOnly".to_string()),
            "shadowed local ENT method should not bind to scripted class members: {member_names:?}"
        );
    }

    #[gtest]
    fn test_entity_scope_creates_class_decl_without_ent_base_assignment() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "entities/entities/cityrp_inventory/init.lua",
            r#"
            function ENT:Initialize()
            end
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("cityrp_inventory");
        let class_decl = db.get_type_index().get_type_decl(&class_id);
        assert!(class_decl.is_some(), "expected inferred class declaration");

        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();
        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("ENT"))),
            "expected ENT as super type, got {super_types:?}"
        );

        let name_expr = ws.get_node::<LuaNameExpr>(file_id);
        let token = name_expr.get_name_token().expect("expected ENT name token");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let semantic_info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info for ENT");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("cityrp_inventory"))
        );
    }

    #[gtest]
    fn test_entity_method_self_infers_scoped_class_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "entities/entities/cityrp_inventory/init.lua",
            r#"
            function ENT:Initialize()
                local self_copy = self
            end
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let self_name_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|name_expr| {
                name_expr
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == "self")
            })
            .expect("expected self name expr in method body");
        let self_token = self_name_expr
            .get_name_token()
            .expect("expected self token");
        let semantic_info = semantic_model
            .get_semantic_info(self_token.syntax().clone().into())
            .expect("expected semantic info for self");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("cityrp_inventory"))
        );
    }

    fn define_scripted_override_parent_signatures(ws: &mut VirtualWorkspace, multiple: bool) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);

        let parent = if multiple {
            r#"
                ---@meta
                ---@class Entity
                local Entity = {}
                ---@class ENTITY: Entity
                ENTITY = Entity
                ---@class ENT: ENTITY

                ---@param value_arg Entity
                function Entity:Use(value_arg) end

                ---@param value_arg string
                function Entity:Use(value_arg) end
            "#
        } else {
            r#"
                ---@meta
                ---@class Entity
                local Entity = {}
                ---@class ENTITY: Entity
                ENTITY = Entity
                ---@class ENT: ENTITY

                ---@param value_arg Entity
                function Entity:Use(value_arg) end
            "#
        };

        ws.def_files(vec![
            ("annotations/entity.lua", parent),
            (
                "entities/entities/test_override/shared.lua",
                r#"
                    function ENT:Use(value_arg)
                        inherited_value = value_arg
                    end
                "#,
            ),
        ]);
    }

    #[gtest]
    fn test_scripted_override_inherits_single_parent_signature() {
        let mut ws = VirtualWorkspace::new();
        define_scripted_override_parent_signatures(&mut ws, false);

        assert_eq!(ws.expr_ty("inherited_value"), ws.ty("Entity"));
    }

    #[gtest]
    fn test_scripted_override_inherits_multiple_parent_signatures() {
        let mut ws = VirtualWorkspace::new();
        define_scripted_override_parent_signatures(&mut ws, true);

        assert_eq!(ws.expr_ty("inherited_value"), ws.ty("Entity"));
    }

    #[gtest]
    fn test_accessor_func_synthesizes_get_set_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/my_entity/init.lua",
            r#"
            AccessorFunc(ENT, "m_iHealth", "Health", FORCE_NUMBER)
            AccessorFunc(ENT, "m_sName", "Name", FORCE_STRING)
            AccessorFunc(ENT, "m_bActive", "Active", true)
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("my_entity");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on my_entity class");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetHealth".to_string()),
            "missing GetHealth in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetHealth".to_string()),
            "missing SetHealth in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetName".to_string()),
            "missing GetName in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetName".to_string()),
            "missing SetName in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetActive".to_string()),
            "missing GetActive in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetActive".to_string()),
            "missing SetActive in {member_names:?}"
        );
        assert!(
            member_names.contains(&"m_iHealth".to_string()),
            "missing m_iHealth backing field in {member_names:?}"
        );
    }

    /// A function that makes a `Get`/`Set` pair from a name, as TTT's
    /// `AccessorFuncDT` does, synthesizes members at its calls as an
    /// `@accessorfunc` one does, from a function or a method.
    #[gtest]
    fn test_inferred_accessor_generator_synthesizes_get_set_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/autorun/sh_accessor_util.lua",
            r#"
            function AccessorFuncDT(tbl, varname, name)
               tbl["Get" .. name] = function(s) return s.dt and s.dt[varname] end
               tbl["Set" .. name] = function(s, v) if s.dt then s.dt[varname] = v end end
            end

            function NotAnAccessor(tbl, name)
               tbl[name] = function() end
            end
        "#,
        );
        ws.def_file(
            "lua/entities/my_entity/shared.lua",
            r#"
            function ENT:RegisterProperty(name)
               self["Get" .. name] = function(s) return s[name] end
               self["Set" .. name] = function(s, v) s[name] = v end
            end

            AccessorFuncDT(ENT, "armed", "Armed")
            NotAnAccessor(ENT, "Plain")
            ENT:RegisterProperty("Health")
        "#,
        );

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("my_entity"));
        let member_names: Vec<_> = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on my_entity class")
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        for expected in ["GetArmed", "SetArmed", "GetHealth", "SetHealth"] {
            assert!(
                member_names.iter().any(|name| name == expected),
                "missing {expected} in {member_names:?}"
            );
        }
        assert!(
            !member_names.iter().any(|name| name == "GetPlain"),
            "{member_names:?}"
        );
    }

    /// Generators that make accessors on a metatable a local holds, under prefixes a
    /// local holds, synthesize them at the calls of a function that passes its name on.
    #[gtest]
    fn test_split_accessor_generators_synthesize_members_on_a_named_metatable() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/annotations/meta.lua",
            r#"
            ---@meta
            ---@class Entity
            ---@class Player : Entity
            ---@generic T : table
            ---@param metaName `T`
            ---@return (definition) T
            function FindMetaTable(metaName) end
            "#,
        );
        let generators_path = "gamemodes/cityrp/gamemode/core/metatables/sh_player.lua";
        let generators = r#"
            function PlayerNSReader(name, key, iForce, default, prefix)
                local pMeta = FindMetaTable("Player")
                if iForce == FORCE_BOOL then
                    local fn = (prefix or "Is") .. name
                    pMeta[fn] = function(self) return self:GetNetVar(key, default) end
                    return
                end
                local fn = (prefix or "Get") .. name
                pMeta[fn] = function(self, def) return self:GetNetVar(key, def) end
            end

            function PlayerNSWriter(name, key)
                local pMeta = FindMetaTable("Player")
                local fn = "Set" .. name
                pMeta[fn] = function(self, value) self:SetNetVar(key, value) end
            end

            function PlayerNSAccessor(name, key, iForce, default, readPrefix)
                PlayerNSReader(name, key, iForce, default, readPrefix)
                PlayerNSWriter(name, key)
            end
        "#;
        ws.def_file(generators_path, generators);
        ws.def_file(
            "gamemodes/cityrp/gamemode/core/sh_accessors.lua",
            r#"
            PlayerNSAccessor("Pass", "pass")
            PlayerNSAccessor("AdminHelp", "AdminHelp", FORCE_BOOL, false, "Has")
            "#,
        );

        let member_names = |ws: &mut VirtualWorkspace| {
            let mut names: Vec<String> = ws
                .get_db_mut()
                .get_member_index()
                .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("Player")))
                .map(|members| {
                    members
                        .iter()
                        .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                        .collect()
                })
                .unwrap_or_default();
            names.sort();
            names
        };
        assert_eq!(
            member_names(&mut ws),
            [
                "GetPass",
                "HasAdminHelp",
                "IsPass",
                "SetAdminHelp",
                "SetPass"
            ]
        );
        assert!(ws.check_file_for(
            DiagnosticCode::UndefinedMethod,
            "gamemodes/cityrp/gamemode/core/sh_pass.lua",
            "---@param ent Entity\nlocal function Pass(ent) return ent:GetPass() end\nprint(Pass)\n",
        ));

        let uri = ws.virtual_url_generator.new_uri(generators_path);
        ws.analysis.update_file_by_uri(&uri, None);
        assert!(member_names(&mut ws).is_empty());
        ws.def_file(generators_path, generators);
        assert_eq!(
            member_names(&mut ws),
            [
                "GetPass",
                "HasAdminHelp",
                "IsPass",
                "SetAdminHelp",
                "SetPass"
            ]
        );
    }

    /// A generator that makes accessors itself and forwards its name makes both sets,
    /// through wrappers defined before what they wrap; `false` picks a prefix's default;
    /// a metatable from a local function of the same name names no class.
    #[gtest]
    fn test_accessor_generators_merge_forwarded_templates_in_any_order() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/annotations/meta.lua",
            r#"
            ---@meta
            ---@class Player
            ---@generic T : table
            ---@param metaName `T`
            ---@return (definition) T
            function FindMetaTable(metaName) end
            ---@generic T
            ---@param className `T`
            ---@return table
            function NewTable(className) end
            "#,
        );
        ws.def_file(
            "gamemodes/cityrp/gamemode/core/sh_generators.lua",
            r#"
            function Wrap(name) Mixed(name) end

            function Mixed(name)
                local meta = FindMetaTable("Player")
                meta["Get" .. name] = function() end
                Writer(name)
            end

            function Writer(name)
                local meta = FindMetaTable("Player")
                meta["Set" .. name] = function() end
            end

            function Reader(name, prefix)
                local meta = FindMetaTable("Player")
                meta[(prefix or "Is") .. name] = function() end
            end

            local function LocalWriter(name)
                local meta = FindMetaTable("Player")
                meta["Set" .. name] = function() end
            end
            function LocalWrap(name) LocalWriter(name) end

            function ShadowedWrap(name, Writer) Writer(name) end

            function Swapped(t, a, b)
                t["Get" .. a] = function() end
                SwappedBack(t, b, a)
            end
            function SwappedBack(t, a, b) Swapped(t, a, b) end

            function CycleA(t, n) CycleB(t, n) MakeGet(t, n) end
            function CycleB(t, n) CycleC(t, n) MakeSet(t, n) end
            function CycleC(t, n) CycleA(t, n) MakeIs(t, n) end
            function MakeGet(t, n) t["Get" .. n] = function() end end
            function MakeSet(t, n) t["Set" .. n] = function() end end
            function MakeIs(t, n) t["Is" .. n] = function() end end

            function LoopA(t, n) LoopB(t, n) LoopD(t, n, n) end
            function LoopB(t, n) LoopC(t, n) end
            function LoopC(t, n) LoopA(t, n) end
            function LoopD(t, a, b) t["Get" .. a] = function() end LoopE(t, b) end
            function LoopE(t, n) t["Set" .. n] = function() end end

            function OrderA(t, a, b) t["Is" .. a] = function() end OrderD(t, b, a) end
            function OrderD(t, a, b) t["Get" .. a] = function() end OrderE(t, b) end
            function OrderE(t, n) t["Set" .. n] = function() end end
            function ReverseE(t, n) t["Set" .. n] = function() end end
            function ReverseD(t, a, b) t["Get" .. a] = function() end ReverseE(t, b) end
            function ReverseA(t, a, b) t["Is" .. a] = function() end ReverseD(t, b, a) end

            function Reprefix(name, prefix)
                local meta = FindMetaTable("Player")
                prefix = "Is"
                meta[(prefix or "Get") .. name] = function() end
            end

            function PlainTable(name)
                local meta = NewTable("Player")
                meta["Get" .. name] = function() end
            end

            function LoopName(name)
                local meta = FindMetaTable("Player")
                for name in pairs({ Actual = true }) do
                    meta["Get" .. name] = function() end
                end
            end

            local function LocalSetter(name)
                local meta = FindMetaTable("Player")
                meta["Set" .. name] = function() end
            end
            LocalSetter = function() end
            function ReassignedWrap(name) LocalSetter(name) end

            function GlobalWriter(name)
                local meta = FindMetaTable("Player")
                meta["Set" .. name] = function() end
            end
            GlobalWriter = function() end
            function GlobalWrap(name) GlobalWriter(name) end

            function Player:Remake(name)
                self = {}
                self["Is" .. name] = function() end
            end

            local function DirectSetter(name)
                local meta = FindMetaTable("Player")
                meta["Set" .. name] = function() end
            end
            DirectSetter("Direct")
            do
                local Wrap = function() end
                Wrap("SameFileShadow")
            end
            "#,
        );
        ws.def_file(
            "gamemodes/cityrp/gamemode/core/sh_shadowed.lua",
            r#"
            local FindMetaTable = function() return {} end
            function LocalReader(name)
                local meta = FindMetaTable("Player")
                meta["Get" .. name] = function() end
            end
            "#,
        );
        ws.def_file(
            "gamemodes/cityrp/gamemode/core/sh_accessors.lua",
            r#"
            Wrap("Pass")
            Reader("Hidden", false)
            LocalReader("Shadow")
            LocalWrap("Local")
            ShadowedWrap("Ghost", function() end)
            Reprefix("Changed")
            PlainTable("Fake")
            LoopName("Loop")
            ReassignedWrap("Again")
            do
                local Wrap = function() end
                Wrap("Shadowed")
            end
            "#,
        );

        let accessors = ws.get_db_mut().get_accessor_func_index();
        for name in [
            "Swapped",
            "SwappedBack",
            "ShadowedWrap",
            "LoopD",
            "OrderA",
            "OrderD",
            "ReverseA",
            "ReverseD",
            "Reprefix",
            "LoopName",
            "ReassignedWrap",
            "GlobalWrap",
            "Remake",
        ] {
            assert!(!accessors.contains_name(name), "{name}");
        }
        let accessor_count = |name: &str| {
            accessors
                .get_annotations(name)
                .and_then(|annotations| annotations.first())
                .map(|annotation| annotation.accessors.len())
        };
        for (name, count) in [
            ("CycleA", 3),
            ("CycleB", 3),
            ("CycleC", 3),
            ("LoopA", 2),
            ("LoopB", 2),
            ("LoopC", 2),
            ("OrderE", 1),
            ("ReverseE", 1),
        ] {
            assert_eq!(accessor_count(name), Some(count), "{name}");
        }
        let mut names: Vec<String> = ws
            .get_db_mut()
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("Player")))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                    .collect()
            })
            .unwrap_or_default();
        names.sort();
        assert_eq!(
            names,
            ["GetPass", "IsHidden", "SetDirect", "SetLocal", "SetPass"]
        );
    }

    /// The accessors of a generator call keep their identities when an edit moves the
    /// call, so a shift settles as a cold analysis of the moved text does.
    #[gtest]
    fn test_accessor_generator_members_survive_a_shift() {
        let setup = |ws: &mut VirtualWorkspace| {
            let mut emmyrc = Emmyrc::default();
            emmyrc.gmod.enabled = true;
            ws.update_emmyrc(emmyrc);
        };
        let generator = r#"
            function G(name)
                local player = FindMetaTable("Player")
                player["Get" .. name] = function() return 1 end
                player["Set" .. name] = function() end
                player["Is" .. name] = function() return true end
                player["Has" .. name] = function() return "" end
            end
            G("X")
            "#;
        let shifted = format!("\n\n{generator}");
        VirtualWorkspace::assert_warm_matches_cold(
            setup,
            &[
                (
                    "lua/annotations/meta.lua",
                    "---@meta\n---@class Player\n---@generic T : table\n---@param metaName `T`\n---@return (definition) T\nfunction FindMetaTable(metaName) end\n",
                ),
                ("lua/autorun/sh_generate.lua", generator),
                (
                    "lua/autorun/sh_use.lua",
                    "---@param ply Player\nfunction UseX(ply) return ply:GetX(), ply:IsX(), ply:HasX() end\n",
                ),
            ],
            &[("lua/autorun/sh_generate.lua", &shifted)],
        );
    }

    const HELIX_CHARACTER_META: &str = r#"
        ix = ix or {}
        ix.meta = ix.meta or {}
        ix.char = ix.char or {}
        ix.char.vars = ix.char.vars or {}

        local CHAR = ix.meta.character or {}
        CHAR.__index = CHAR

        function CHAR:GetID() return self.id end

        function ix.char.RegisterVar(key, data)
            ix.char.vars[key] = data
            local upperName = key:sub(1, 1):upper() .. key:sub(2)
            if (SERVER) then
                if (data.bNoNetworking) then
                    CHAR["Set" .. upperName] = function(self, value) self.vars[key] = value end
                else
                    CHAR["Set" .. upperName] = function(self, value) self.vars[key] = value end
                end
            end
            if (data.OnGet) then
                CHAR["Get" .. upperName] = data.OnGet
            else
                CHAR["Get" .. upperName] = function(self, default) return self.vars[key] end
            end
        end

        ix.meta.character = CHAR
    "#;
    const HELIX_CHARACTER_META_PATH: &str = "gamemodes/helix/gamemode/core/meta/sh_character.lua";
    const HELIX_CHARACTER_LIB: &str = r#"
        function ix.char.New(data, id)
            local character = setmetatable({vars = {}}, ix.meta.character)
            character.id = id
            return character
        end

        ix.char.RegisterVar("name", { default = "" })
        ix.char.RegisterVar("Inventory", {
            OnGet = function(character, index) return character.vars.inv end
        })
    "#;
    const HELIX_CHARACTER_LIB_PATH: &str = "gamemodes/helix/gamemode/core/libs/sh_character.lua";
    const HELIX_CHARACTER_PROBE: &str = r#"
        local character = ix.char.New({}, 1)
        local get_name = character.GetName
        local set_name = character.SetName
        local get_inventory = character.GetInventory
        local uncapitalised = character.Getname
    "#;
    const HELIX_CHARACTER_PROBE_PATH: &str = "gamemodes/ixhl2rp/schema/sh_probe.lua";

    fn is_function_type(typ: &LuaType) -> bool {
        matches!(typ, LuaType::Signature(_) | LuaType::DocFunction(_))
    }

    /// A generator that writes capitalised accessors on a table it closes over, as
    /// Helix's `ix.char.RegisterVar` does on `CHAR`, makes them on that table at
    /// each call, so instances of the table's metatable see them.
    #[gtest]
    fn test_generator_on_a_closed_over_table_makes_capitalised_accessors() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(HELIX_CHARACTER_META_PATH, HELIX_CHARACTER_META);
        ws.def_file(HELIX_CHARACTER_LIB_PATH, HELIX_CHARACTER_LIB);
        let probe = ws.def_file(HELIX_CHARACTER_PROBE_PATH, HELIX_CHARACTER_PROBE);

        for accessor in ["get_name", "set_name", "get_inventory"] {
            let typ = ws.local_ty(probe, accessor);
            assert!(is_function_type(&typ), "{accessor}: {typ:?}");
        }
        let uncapitalised = ws.local_ty(probe, "uncapitalised");
        assert!(!is_function_type(&uncapitalised), "{uncapitalised:?}");
    }

    /// The capitalisation may be written inline with `string.upper` and
    /// `string.sub`.
    #[gtest]
    fn test_generator_capitalises_a_name_through_the_string_library() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/autorun/sh_things.lua",
            r#"
            local Thing = {}
            function RegisterThing(name)
                Thing["Get" .. string.upper(string.sub(name, 1, 1)) .. string.sub(name, 2)] = function() end
            end
            RegisterThing("health")
            THING = Thing
            "#,
        );
        let probe = ws.def_file(
            "lua/autorun/sh_probe.lua",
            "local get_health = THING.GetHealth\n",
        );

        let typ = ws.local_ty(probe, "get_health");
        assert!(is_function_type(&typ), "{typ:?}");
    }

    /// A table the generator makes afresh, or a closed-over local that is later
    /// replaced, is not a table the accessors can land on.
    #[gtest]
    fn test_generator_on_a_fresh_or_reassigned_table_makes_no_accessors() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "lua/autorun/sh_things.lua",
            r#"
            function MakeFresh(name)
                local fresh = {}
                fresh["Get" .. name] = function() end
                return fresh
            end

            local Swapped = {}
            function RegisterSwapped(name)
                Swapped["Get" .. name] = function() end
            end
            Swapped = {}
            "#,
        );

        let generators = ws.get_db_mut().get_accessor_func_index();
        assert!(generators.get_annotations("MakeFresh").is_none());
        assert!(generators.get_annotations("RegisterSwapped").is_none());
    }

    /// The accessors follow an edit that renames a call's variable and a later one
    /// that moves the generator's table, as a cold analysis of the edited text has them.
    #[gtest]
    fn test_closed_over_table_accessors_settle_across_shift_and_rename() {
        let shifted_meta = format!("\n\n{HELIX_CHARACTER_META}");
        let renamed_lib = HELIX_CHARACTER_LIB.replace("\"name\"", "\"title\"");
        let probe_text =
            "local character = ix.char.New({}, 1)\nlocal get_title = character.GetTitle\n";
        let mut ws = VirtualWorkspace::assert_warm_matches_cold(
            |_| {},
            &[
                (HELIX_CHARACTER_META_PATH, HELIX_CHARACTER_META),
                (HELIX_CHARACTER_LIB_PATH, HELIX_CHARACTER_LIB),
                (HELIX_CHARACTER_PROBE_PATH, probe_text),
            ],
            &[
                (HELIX_CHARACTER_LIB_PATH, &renamed_lib),
                (HELIX_CHARACTER_META_PATH, &shifted_meta),
            ],
        );
        let probe = ws.def_file(HELIX_CHARACTER_PROBE_PATH, probe_text);
        let typ = ws.local_ty(probe, "get_title");
        assert!(is_function_type(&typ), "{typ:?}");
    }

    /// Removing the file that calls the generator takes its accessors away, and
    /// reopening it brings them back.
    #[gtest]
    fn test_closed_over_table_accessors_follow_delete_and_reopen_of_the_call() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(HELIX_CHARACTER_META_PATH, HELIX_CHARACTER_META);
        ws.def_file(HELIX_CHARACTER_LIB_PATH, HELIX_CHARACTER_LIB);
        let probe = ws.def_file(HELIX_CHARACTER_PROBE_PATH, HELIX_CHARACTER_PROBE);
        assert!(is_function_type(&ws.local_ty(probe, "get_name")));

        let lib_uri = ws.virtual_url_generator.new_uri(HELIX_CHARACTER_LIB_PATH);
        ws.analysis
            .remove_file_by_uri(&lib_uri)
            .0
            .expect("character library must be removed");
        let removed = ws.local_ty(probe, "get_name");
        assert!(!is_function_type(&removed), "{removed:?}");

        ws.def_file(HELIX_CHARACTER_LIB_PATH, HELIX_CHARACTER_LIB);
        let reopened = ws.local_ty(probe, "get_name");
        assert!(is_function_type(&reopened), "{reopened:?}");
    }

    /// An inferred generator's accessors take whatever its functions do, whichever
    /// prefix a call gives them.
    #[gtest]
    fn test_inferred_accessors_accept_the_arguments_their_functions_take() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/annotations/meta.lua",
            "---@meta\n---@class Player\n---@generic T : table\n---@param metaName `T`\n---@return (definition) T\nfunction FindMetaTable(metaName) end\n",
        );
        ws.def_file(
            "lua/autorun/sh_accessors.lua",
            r#"
            function Writer(name, prefix)
                local meta = FindMetaTable("Player")
                meta[(prefix or "Set") .. name] = function(self, value) end
            end
            function Reader(name)
                local meta = FindMetaTable("Player")
                meta["Get" .. name] = function(self, default) return default end
            end
            Writer("Health", "Write")
            Reader("Pass")
            "#,
        );
        assert!(ws.check_file_for(
            DiagnosticCode::RedundantParameter,
            "lua/autorun/sh_use.lua",
            "---@param ply Player\nfunction UseAccessors(ply) ply:WriteHealth(100) return ply:GetPass(\"none\") end\n",
        ));
    }

    /// Each call makes every member its generator does, more than the call has
    /// nodes, and a call nested in another's arguments keeps its own.
    #[gtest]
    fn test_accessor_generator_calls_make_every_member_nested_or_not() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/annotations/meta.lua",
            r#"
            ---@meta
            ---@class Player
            ---@class Weapon
            ---@class NPC
            ---@generic T : table
            ---@param metaName `T`
            ---@return (definition) T
            function FindMetaTable(metaName) end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_generate.lua",
            r#"
            function G(name)
                local player = FindMetaTable("Player")
                local weapon = FindMetaTable("Weapon")
                local npc = FindMetaTable("NPC")
                player["Get" .. name] = function() end
                player["Set" .. name] = function() end
                player["Is" .. name] = function() end
                player["Has" .. name] = function() end
                weapon["Get" .. name] = function() end
                weapon["Set" .. name] = function() end
                weapon["Is" .. name] = function() end
                weapon["Has" .. name] = function() end
                npc["Get" .. name] = function() end
                npc["Set" .. name] = function() end
                npc["Is" .. name] = function() end
                npc["Has" .. name] = function() end
            end
            G("X")
            G("Outer", G("Inner"))
            "#,
        );

        for class in ["Player", "Weapon", "NPC"] {
            let mut names: Vec<String> = ws
                .get_db_mut()
                .get_member_index()
                .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global(class)))
                .map(|members| {
                    members
                        .iter()
                        .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                        .collect()
                })
                .unwrap_or_default();
            names.sort();
            assert_eq!(
                names,
                [
                    "GetInner", "GetOuter", "GetX", "HasInner", "HasOuter", "HasX", "IsInner",
                    "IsOuter", "IsX", "SetInner", "SetOuter", "SetX"
                ],
                "{class}"
            );
        }
    }

    #[gtest]
    fn test_accessor_func_force_type_resolves_correctly() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/typed_ent/init.lua",
            r#"
            AccessorFunc(ENT, "m_vPos", "Position", FORCE_VECTOR)
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("typed_ent");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on typed_ent class");

        let getter = members
            .iter()
            .find(|m| m.get_key().get_name() == Some("GetPosition"))
            .expect("expected GetPosition member");

        let getter_type = db.get_type_index().get_type_cache(&getter.get_id().into());
        assert!(
            getter_type.is_some(),
            "GetPosition should have a type bound"
        );
    }

    #[gtest]
    fn test_accessor_func_forced_setter_accepts_uncoerced_inputs() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::AssignTypeMismatch);
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);

        let file_id = ws.def_file(
            "lua/entities/accessor_input/init.lua",
            r#"
            AccessorFunc(ENT, "m_bChecked", "Checked", FORCE_BOOL)

            function ENT:SetValue(val)
                if (tonumber(val) == 0) then val = 0 end
                val = tobool(val)

                self:SetChecked(val)

                if (val) then val = "1" else val = "0" end
                self:SetChecked("1")
                self:SetChecked(0)
            end
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let assign_type_mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::AssignTypeMismatch.get_name().to_string(),
        ));
        let param_type_mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let mismatch_diags = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code == assign_type_mismatch_code
                    || diagnostic.code == param_type_mismatch_code
            })
            .collect::<Vec<_>>();

        assert!(
            mismatch_diags.is_empty(),
            "AccessorFunc forced setters should accept raw values before coercion: {mismatch_diags:?}"
        );
    }

    #[gtest]
    fn test_network_var_synthesizes_get_set_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/nw_entity/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:NetworkVar("Float", 0, "Speed")
                self:NetworkVar("String", 0, "Label")
                self:NetworkVar("Entity", 0, "Owner")
            end
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("nw_entity");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on nw_entity class");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetSpeed".to_string()),
            "missing GetSpeed in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetSpeed".to_string()),
            "missing SetSpeed in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetLabel".to_string()),
            "missing GetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetLabel".to_string()),
            "missing SetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetOwner".to_string()),
            "missing GetOwner in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetOwner".to_string()),
            "missing SetOwner in {member_names:?}"
        );
    }

    #[gtest]
    fn test_data_table_network_var_slots_have_declared_types() {
        let mut ws = data_table_workspace();
        let file_id = ws.def_file(
            "addons/dt_slots/lua/entities/dt_entity/shared.lua",
            r#"
            function ENT:SetupDataTables()
                self:NetworkVar("Bool", 0, "Enabled")
                self:NetworkVar("Int", 0, "Count")
                self:NetworkVar("Float", "Speed")
                self:NetworkVar("String", 0, "Label")
                self:NetworkVar("Entity", 0, "Owner")
                self:NetworkVar("Vector", 0, "Offset")
                self:NetworkVar("Angle", 0, "Direction")
            end
            function ENT:ReadSlots()
                return self.dt.Enabled, self.dt.Count, self.dt.Speed, self.dt.Label,
                    self.dt.Owner, self.dt.Offset, self.dt.Direction
            end
            ---@param ent dt_entity
            local function _read(ent)
                return ent.dt.Speed
            end
            "#,
        );
        for (expr, expected) in [
            ("self.dt.Enabled", LuaType::Boolean),
            ("self.dt.Count", LuaType::Integer),
            ("self.dt.Speed", LuaType::Number),
            ("self.dt.Label", LuaType::String),
            (
                "self.dt.Owner",
                LuaType::Ref(LuaTypeDeclId::global("Entity")),
            ),
            (
                "self.dt.Offset",
                LuaType::Ref(LuaTypeDeclId::global("Vector")),
            ),
            (
                "self.dt.Direction",
                LuaType::Ref(LuaTypeDeclId::global("Angle")),
            ),
            ("ent.dt.Speed", LuaType::Number),
        ] {
            assert_eq!(index_expr_type(&mut ws, file_id, expr), expected, "{expr}");
        }
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap();
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[gtest]
    fn test_data_table_slots_inherit_through_weapon_bases() {
        let mut ws = data_table_workspace();
        ws.def_files(vec![
            (
                "addons/dt_slots/lua/weapons/weapon_dt_base.lua",
                r#"
                function SWEP:SetupDataTables()
                    self:NetworkVar("Bool", 0, "ironsights")
                end
                "#,
            ),
            (
                "addons/dt_slots/lua/weapons/weapon_dt_middle.lua",
                r#"SWEP.Base = "weapon_dt_base""#,
            ),
        ]);
        let file_id = ws.def_file(
            "addons/dt_slots/lua/weapons/weapon_dt_child.lua",
            r#"
            SWEP.Base = "weapon_dt_middle"
            function SWEP:SetupDataTables()
                self.BaseClass.SetupDataTables(self)
                self:NetworkVar("Float", 0, "charge")
            end
            function SWEP:ReadSlots()
                return self.dt.ironsights, self.dt.charge
            end
            "#,
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.ironsights"),
            LuaType::Boolean
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.charge"),
            LuaType::Number
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap();
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[gtest]
    fn test_data_table_slots_inherit_through_configured_scope() {
        let mut ws = data_table_workspace();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.scripted_class_scopes = serde_json::from_str(
            r#"{
                "include": [{
                    "id": "custom-entities",
                    "label": "Custom entities",
                    "classGlobal": "SCRIPT",
                    "path": ["custom", "entities"],
                    "include": ["custom/entities/**"],
                    "superTypes": ["Entity"]
                }]
            }"#,
        )
        .unwrap();
        ws.update_emmyrc(emmyrc);
        ws.def_files(vec![
            (
                "addons/dt_slots/lua/custom/entities/dt_base/shared.lua",
                r#"
                function SCRIPT:SetupDataTables()
                    self:NetworkVar("Bool", 0, "armed")
                end
                "#,
            ),
            (
                "addons/dt_slots/lua/custom/entities/dt_middle/shared.lua",
                r#"SCRIPT.Base = "dt_base""#,
            ),
        ]);
        let file_id = ws.def_file(
            "addons/dt_slots/lua/custom/entities/dt_child/shared.lua",
            r#"
            SCRIPT.Base = "dt_middle"
            function SCRIPT:SetupDataTables()
                self:NetworkVar("Float", 0, "charge")
            end
            function SCRIPT:ReadSlots() return self.dt.armed, self.dt.charge end
            "#,
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.armed"),
            LuaType::Boolean
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.charge"),
            LuaType::Number
        );
        let empty_file = ws.def_file(
            "addons/dt_slots/lua/custom/entities/dt_empty/shared.lua",
            "function SCRIPT:Initialize() end",
        );
        assert!(
            ws.get_db_mut()
                .get_member_index()
                .get_file_members(empty_file)
                .iter()
                .all(|member| member.get_key().get_name().is_none_or(|name| name != "dt"))
        );
    }

    #[gtest]
    fn test_data_table_dtvar_roles_register_slots_without_accessors() {
        let mut ws = data_table_workspace();
        let file_id = ws.def_file(
            "addons/dt_slots/lua/entities/dt_bomb/shared.lua",
            r#"
            function ENT:SetupDataTables()
                self:DTVar("Bool", 0, "armed")
                self:DTVar("Int", "charge")
                self:DTVar("Float", nil, "explode_time")
            end
            function ENT:ReadSlots()
                return self.dt.armed, self.dt.charge, self.dt.explode_time
            end
            "#,
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.armed"),
            LuaType::Boolean
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.charge"),
            LuaType::Integer
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.explode_time"),
            LuaType::Number
        );
        let db = ws.get_db_mut();
        let calls = &db
            .get_gmod_class_metadata_index()
            .get_file_metadata(&file_id)
            .unwrap()
            .network_var_calls;
        assert_eq!(calls.len(), 3);
        assert!(
            calls
                .iter()
                .all(|call| call.network_var_roles.is_some_and(|roles| roles.slot_only))
        );
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("dt_bomb"));
        let members = db.get_member_index().get_members(&owner).unwrap();
        for name in [
            "Getarmed",
            "Setarmed",
            "Getcharge",
            "Setcharge",
            "Getexplode_time",
            "Setexplode_time",
        ] {
            assert!(
                members
                    .iter()
                    .all(|member| member.get_key().get_name() != Some(name)),
                "unexpected accessor {name}"
            );
        }
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap();
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[gtest]
    fn test_data_table_slot_removal_edit_delete_and_reopen() {
        let mut ws = data_table_workspace();
        let path = "addons/dt_slots/lua/entities/dt_edit/shared.lua";
        let source = r#"
            function ENT:SetupDataTables()
                self:NetworkVar("Bool", 0, "Enabled")
                self:NetworkVar("Float", 0, "Speed")
            end
        "#;
        ws.def_file(path, source);
        let reader_id = ws.def_file(
            "addons/dt_slots/lua/entities/dt_edit/cl_init.lua",
            "function ENT:ReadSpeed() return self.dt.Speed end",
        );
        assert_eq!(
            index_expr_type(&mut ws, reader_id, "self.dt.Speed"),
            LuaType::Number
        );
        ws.def_file(
            path,
            &source.replace("self:NetworkVar(\"Float\", 0, \"Speed\")", ""),
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(reader_id, CancellationToken::new())
            .unwrap();
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains("Speed")
                    && diagnostic.code
                        == Some(NumberOrString::String(
                            DiagnosticCode::UndefinedField.get_name().to_string()
                        ))),
            "{diagnostics:?}"
        );
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("dt_edit.dt"));
        assert!(
            ws.get_db_mut()
                .get_member_index()
                .get_members(&owner)
                .unwrap()
                .iter()
                .all(|member| member.get_key().get_name() != Some("Speed"))
        );
        ws.def_file(path, source);
        assert_eq!(
            index_expr_type(&mut ws, reader_id, "self.dt.Speed"),
            LuaType::Number
        );
        let uri = ws.virtual_url_generator.new_uri(path);
        ws.analysis.update_file_by_uri(&uri, None);
        assert!(
            ws.get_db_mut()
                .get_member_index()
                .get_members(&owner)
                .is_none()
        );
        ws.def_file(path, source);
        assert_eq!(
            index_expr_type(&mut ws, reader_id, "self.dt.Speed"),
            LuaType::Number
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(reader_id, CancellationToken::new())
            .unwrap();
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[gtest]
    fn test_data_table_slot_role_on_custom_receiver_method() {
        let mut ws = data_table_workspace();
        let file_id = ws.def_file(
            "addons/dt_slots/lua/entities/dt_wrapper/shared.lua",
            r#"
            ---@[call_arg("gmod.network_var", "type")]
            ---@param type string
            ---@[call_arg("gmod.network_var", "define_slot")]
            ---@param name string
            function ENT:RegisterSlot(type, name) end
            function ENT:SetupDataTables()
                self:RegisterSlot("Bool", "armed")
            end
            function ENT:ReadArmed() return self.dt.armed end
            "#,
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.armed"),
            LuaType::Boolean
        );
    }

    #[gtest]
    fn test_data_table_unannotated_dtvar_override_does_not_register_slots() {
        let mut ws = data_table_workspace();
        ws.def_file(
            "addons/dt_slots/lua/entities/dt_override/shared.lua",
            r#"
            function ENT:DTVar(type, slot, name) end
            function ENT:SetupDataTables()
                self:DTVar("Bool", 0, "armed")
            end
            "#,
        );
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("dt_override.dt"));
        assert!(
            ws.get_db_mut()
                .get_member_index()
                .get_members(&owner)
                .is_none()
        );
    }

    #[gtest]
    fn test_data_table_registration_preserves_surrounding_array_type() {
        let mut ws = data_table_workspace();
        let file_id = ws.def_file(
            "addons/dt_slots/lua/entities/dt_array/shared.lua",
            r#"
            ---@[call_arg("gmod.network_var", "type")]
            ---@param type string
            ---@[call_arg("gmod.network_var", "define_slot")]
            ---@param name string
            ---@return integer
            function ENT:RegisterSlot(type, name) return 1 end
            function ENT:SetupDataTables()
                self.Registered = { self:RegisterSlot("Bool", "armed") }
                local _value = self.Registered[1]
            end
            function ENT:ReadArmed() return self.dt.armed end
            "#,
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.Registered[1]"),
            LuaType::Integer
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.armed"),
            LuaType::Boolean
        );
    }

    #[gtest]
    fn test_data_table_slots_follow_weapon_rename_in_analysis_fork() {
        let mut ws = data_table_workspace();
        let old_path = "addons/dt_slots/lua/weapons/weapon_dt_original.lua";
        let new_path = "addons/dt_slots/lua/weapons/weapon_dt_renamed.lua";
        let source = r#"
            function SWEP:SetupDataTables()
                self:NetworkVar("Float", 0, "Speed")
            end
            function SWEP:ReadSpeed() return self.dt.Speed end
        "#;
        ws.def_file(old_path, source);
        let old_uri = ws.virtual_url_generator.new_uri(old_path);
        let new_uri = ws.virtual_url_generator.new_uri(new_path);
        ws.analysis = ws.analysis.fork();
        ws.analysis.update_files_by_uri(vec![
            (old_uri, None),
            (new_uri.clone(), Some(source.to_string())),
        ]);
        let file_id = ws.analysis.get_file_id(&new_uri).unwrap();
        assert_eq!(
            index_expr_type(&mut ws, file_id, "self.dt.Speed"),
            LuaType::Number
        );
        let db = ws.get_db_mut();
        let old_owner = LuaMemberOwner::Type(LuaTypeDeclId::global("weapon_dt_original.dt"));
        let new_owner = LuaMemberOwner::Type(LuaTypeDeclId::global("weapon_dt_renamed.dt"));
        assert!(db.get_member_index().get_members(&old_owner).is_none());
        assert!(
            db.get_member_index()
                .get_members(&new_owner)
                .unwrap()
                .iter()
                .any(|member| member.get_key().get_name() == Some("Speed"))
        );
    }

    #[gtest]
    fn test_define_baseclass_sets_super_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/derived_ent/init.lua",
            r#"
            DEFINE_BASECLASS("base_anim")
            ENT.Type = "anim"
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("derived_ent");
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("base_anim"))),
            "expected base_anim super type, got {super_types:?}"
        );
    }

    #[gtest]
    fn test_define_baseclass_infers_baseclass_local_and_no_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedGlobal);

        let file_id = ws.def_file(
            "lua/entities/fl_dodge_charger/shared.lua",
            r#"
            DEFINE_BASECLASS("base_glide")
            local _ = BaseClass
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let baseclass_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|name_expr| name_expr.get_name_text().as_deref() == Some("BaseClass"))
            .expect("expected BaseClass name expression");
        let baseclass_token = baseclass_expr
            .get_name_token()
            .expect("expected BaseClass token");
        let semantic_info = semantic_model
            .get_semantic_info(baseclass_token.syntax().clone().into())
            .expect("expected semantic info for BaseClass");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Ref(LuaTypeDeclId::global("base_glide")),
            "expected BaseClass to resolve to base_glide"
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_global_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedGlobal.get_name().to_string(),
        ));

        assert!(
            diagnostics.iter().all(|diag| {
                diag.code != undefined_global_code || !diag.message.contains("BaseClass")
            }),
            "unexpected undefined-global diagnostic for BaseClass: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_define_baseclass_infers_baseclass_outside_scripted_scope_and_no_undefined_global() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedGlobal);

        let file_id = ws.def_file(
            "lua/vgui/test_panel.lua",
            r#"
            DEFINE_BASECLASS("base_panel")
            local _ = BaseClass
        "#,
        );

        {
            let metadata = ws
                .get_db_mut()
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .cloned()
                .expect("expected scripted class metadata for out-of-scope DEFINE_BASECLASS");
            assert_eq!(metadata.define_baseclass_calls.len(), 1);
            assert_eq!(metadata.accessor_func_calls.len(), 0);
        }

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let baseclass_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|name_expr| name_expr.get_name_text().as_deref() == Some("BaseClass"))
            .expect("expected BaseClass name expression");
        let baseclass_token = baseclass_expr
            .get_name_token()
            .expect("expected BaseClass token");
        let semantic_info = semantic_model
            .get_semantic_info(baseclass_token.syntax().clone().into())
            .expect("expected semantic info for BaseClass");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Ref(LuaTypeDeclId::global("base_panel")),
            "expected BaseClass to resolve to base_panel"
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_global_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedGlobal.get_name().to_string(),
        ));

        assert!(
            diagnostics.iter().all(|diag| {
                diag.code != undefined_global_code || !diag.message.contains("BaseClass")
            }),
            "unexpected undefined-global diagnostic for BaseClass: {diagnostics:?}"
        );
    }

    fn gmod_baseclass_workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws
    }

    fn baseclass_reference_types(ws: &VirtualWorkspace, file_id: crate::FileId) -> Vec<LuaType> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter(|name_expr| name_expr.get_name_text().as_deref() == Some("BaseClass"))
            .map(|name_expr| {
                semantic_model
                    .infer_expr(LuaExpr::NameExpr(name_expr))
                    .unwrap_or(LuaType::Unknown)
            })
            .collect()
    }

    fn global_ref(name: &str) -> LuaType {
        LuaType::Ref(LuaTypeDeclId::global(name))
    }

    #[gtest]
    fn test_define_baseclass_each_top_level_call_scopes_baseclass_until_the_next() {
        let mut ws = gmod_baseclass_workspace();
        let file_id = ws.def_file(
            "gamemodes/cityrp/gamemode/core/derma/cl_panels.lua",
            r#"
            ---@class BaseA
            ---@class BaseB

            DEFINE_BASECLASS("BaseA")
            local FIRST = {}
            function FIRST:Init()
                local _ = BaseClass
            end
            vgui.Register("cityrpFirst", FIRST, "BaseA")

            DEFINE_BASECLASS("BaseB")
            local SECOND = {}
            function SECOND:Init()
                local _ = BaseClass
            end
            vgui.Register("cityrpSecond", SECOND, "BaseB")
        "#,
        );

        assert_eq!(
            baseclass_reference_types(&ws, file_id),
            vec![global_ref("BaseA"), global_ref("BaseB")]
        );
    }

    #[gtest]
    fn test_define_baseclass_inside_function_body_stays_in_that_function() {
        let mut ws = gmod_baseclass_workspace();
        let file_id = ws.def_file(
            "gamemodes/cityrp/gamemode/core/derma/cl_builder.lua",
            r#"
            ---@class OuterBase
            ---@class InnerBase

            DEFINE_BASECLASS("OuterBase")
            local function build()
                DEFINE_BASECLASS("InnerBase")
                local _ = BaseClass
            end
            local _ = BaseClass
        "#,
        );

        assert_eq!(
            baseclass_reference_types(&ws, file_id),
            vec![global_ref("InnerBase"), global_ref("OuterBase")]
        );
    }

    #[gtest]
    fn test_define_baseclass_method_called_with_subclass_self_has_no_param_type_mismatch() {
        let mut ws = gmod_baseclass_workspace();
        ws.def_file(
            "lua/includes/extensions/client/panel.lua",
            r#"
            ---@class Panel
            local Panel = {}
            function Panel:Remove() end

            ---@class EditablePanel : Panel

            ---@class DScrollPanel : Panel
            local DScrollPanel = {}
            function DScrollPanel:Remove() end
        "#,
        );

        assert!(ws.check_file_for(
            DiagnosticCode::ParamTypeMismatch,
            "gamemodes/cityrp/gamemode/core/derma/cl_settings.lua",
            r#"
            DEFINE_BASECLASS("Panel")
            local ROW = {}
            function ROW:Remove()
                BaseClass.Remove(self)
            end
            vgui.Register("cityrpSettingsRow", ROW, "EditablePanel")

            DEFINE_BASECLASS("DScrollPanel")
            local LIST = {}
            function LIST:Remove()
                BaseClass.Remove(self)
            end
            vgui.Register("cityrpSettingsList", LIST, "DScrollPanel")
        "#,
        ));
    }

    // `PANEL = Panel` types the global every derma file reuses, so each
    // `function PANEL:Add` fills its params from the base `Panel:Add`.
    const PANEL_ADD_LIBRARY: &str = r#"
            ---@meta
            ---@class Panel
            Panel = Panel or {}

            ---@class PANEL : Panel
            PANEL = Panel

            ---@generic T : Panel
            ---@overload fun(self: Panel, panel: Panel): Panel
            ---@overload fun(self: Panel, panelTable: table): Panel
            ---@overload fun(self: Panel, className: `T`, parent: Panel): T
            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@[call_arg("gmod.vgui_panel", "parent_self")]
            ---@param className `T`
            ---@return (instance) T
            function Panel:Add(className) end

            ---@param painted boolean
            function Panel:SetPaintedManually(painted) end

            ---@param x number
            function Panel:SetWide(x) end

            ---@param name string
            ---@param func function
            ---@param menu? table
            function Panel:Receiver(name, func, menu) end

            ---@param text string
            function Panel:SetText(text) end

            ---@param childIndex integer
            ---@return Panel
            function Panel:GetChild(childIndex) end

            ---@class DPanel : Panel
            local DPanel = {}

            ---@param color table
            function DPanel:SetBackgroundColor(color) end

            vgui = vgui or {}

            ---@generic T : Panel
            ---@param classname `T`
            ---@param parent? Panel
            ---@param name? string
            ---@return T
            function vgui.Create(classname, parent, name) end
        "#;

    const VARARG_TOOLTIP_PATH: &str = "gamemodes/cityrp/gamemode/core/derma/cl_tooltip.lua";

    const VARARG_TOOLTIP: &str = r#"
            DEFINE_BASECLASS("Panel")
            PANEL = {} ---@class cityrpTooltip : Panel

            function PANEL:Add(...)
                local panel = BaseClass.Add(self, ...)
                panel:SetPaintedManually(true)
                return panel
            end

            vgui.Register("cityrpTooltip", PANEL, "Panel")

            PANEL = {}
            vgui.Register("cityrpTooltipMinimalRow", PANEL, "Panel")

            DEFINE_BASECLASS("cityrpTooltip")
            PANEL = {}

            function PANEL:Add(...)
                local panel = BaseClass.Add(self, ...)
                panel:SetPaintedManually(false)
                return panel
            end

            function PANEL:AddRow(id)
                local panel = self:Add("cityrpTooltipMinimalRow")
                panel.id = id
                panel:SetPaintedManually(true)
                added_row = panel
                return panel
            end

            vgui.Register("cityrpTooltipMinimal", PANEL, "cityrpTooltip")
        "#;

    fn panel_library_workspace(ws: &mut VirtualWorkspace, panel_library: &str) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);
        ws.def_file("library/panel.lua", panel_library);
    }

    fn vararg_override_param_types(ws: &VirtualWorkspace, file_id: crate::FileId) -> Vec<LuaType> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let signature_index = semantic_model.get_db().get_signature_index();
        semantic_model
            .get_root()
            .descendants::<glua_parser::LuaClosureExpr>()
            .filter_map(|closure| {
                let signature =
                    signature_index.get(&LuaSignatureId::from_closure(file_id, &closure))?;
                (signature.params.first()? == "...")
                    .then(|| signature.get_type_params()[0].1.clone())
                    .flatten()
            })
            .collect()
    }

    #[gtest]
    fn test_vararg_override_of_generic_base_method_takes_every_base_form() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);
        let file_id = ws.def_file(VARARG_TOOLTIP_PATH, VARARG_TOOLTIP);

        expect_that!(
            vararg_override_param_types(&ws, file_id),
            elements_are![eq(&LuaType::Any), eq(&LuaType::Any)]
        );
    }

    #[gtest]
    fn test_vararg_override_takes_every_remaining_base_param() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);
        let file_id = ws.def_file(
            "gamemodes/cityrp/gamemode/core/derma/cl_dropzone.lua",
            r#"
            DEFINE_BASECLASS("Panel")
            PANEL = {}
            function PANEL:Receiver(...)
                BaseClass.Receiver(self, ...)
            end
        "#,
        );

        expect_that!(
            vararg_override_param_types(&ws, file_id),
            elements_are![eq(&LuaType::Any)]
        );
    }

    #[gtest]
    fn test_override_param_is_any_where_base_forms_disagree() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);

        expect_true!(ws.check_file_for(
            DiagnosticCode::ParamTypeMismatch,
            "gamemodes/cityrp/gamemode/core/derma/cl_category.lua",
            r#"
            PANEL = {}
            function PANEL:Add(strName)
                local button = vgui.Create("Panel", self)
                button:SetText(strName)
                return button
            end
        "#,
        ));
    }

    #[gtest]
    fn test_any_argument_keeps_the_main_signature_return() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);

        expect_false!(ws.check_file_for(
            DiagnosticCode::InferUnguardedChild,
            "gamemodes/cityrp/gamemode/core/derma/cl_any_child.lua",
            r#"
            ---@param parent Panel
            ---@param child any
            function AddAnyChild(parent, child)
                local panel = parent:Add(child)
                any_child_result = panel
                panel:SetBackgroundColor({})
            end
        "#,
        ));
        let typ = ws.expr_ty("any_child_result");
        expect_that!(ws.humanize_type(typ), eq("Panel"));
    }

    #[gtest]
    fn test_unguarded_child_reached_by_two_definitions_reports_once() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::InferUnguardedChild);
        let file_id = ws.def_file(
            "gamemodes/cityrp/plugins/vehicles/cl_hooks.lua",
            r#"
            ---@param tooltip Panel
            function UpdateRow(tooltip)
                local row = tooltip:GetChild(0)
                if not row then
                    row = tooltip:GetChild(1)
                end
                row:SetBackgroundColor({})
            end
        "#,
        );

        let code = Some(NumberOrString::String(
            DiagnosticCode::InferUnguardedChild.get_name().to_string(),
        ));
        let found = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == code)
            .count();
        expect_that!(found, eq(1));
    }

    #[gtest]
    fn test_override_param_accepts_every_base_overload() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);

        expect_true!(ws.check_file_for(
            DiagnosticCode::AssignTypeMismatch,
            "gamemodes/cityrp/plugins/images/library/ui_nstable.lua",
            r#"
            PANEL = {}
            function PANEL:Add(comp)
                if not comp then
                    comp = vgui.Create("Panel")
                end
                return comp
            end
        "#,
        ));
    }

    #[gtest]
    fn test_vararg_override_of_generic_base_method_returns_the_base_panel() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);
        ws.def_file(VARARG_TOOLTIP_PATH, VARARG_TOOLTIP);

        let added_row = ws.expr_ty("added_row");
        expect_false!(
            added_row.is_nullable() || added_row.is_unknown(),
            "{}",
            ws.humanize_type(added_row.clone())
        );
        for code in [
            DiagnosticCode::UncheckedNilAccess,
            DiagnosticCode::NeedCheckNil,
        ] {
            expect_true!(
                ws.check_file_for(code, VARARG_TOOLTIP_PATH, VARARG_TOOLTIP),
                "unexpected {code:?}"
            );
        }
    }

    #[gtest]
    fn test_vararg_override_forwarding_to_string_template_base_has_no_constraint_mismatch() {
        let mut ws = VirtualWorkspace::new();
        let without_overloads = PANEL_ADD_LIBRARY
            .lines()
            .filter(|line| !line.trim_start().starts_with("---@overload"))
            .collect::<Vec<_>>()
            .join("\n");
        panel_library_workspace(&mut ws, &without_overloads);

        expect_true!(ws.check_file_for(
            DiagnosticCode::GenericConstraintMismatch,
            VARARG_TOOLTIP_PATH,
            VARARG_TOOLTIP,
        ));
    }

    #[gtest]
    fn test_override_filled_from_annotated_base_keeps_its_body_return() {
        let mut ws = VirtualWorkspace::new();
        panel_library_workspace(&mut ws, PANEL_ADD_LIBRARY);
        ws.def_file(
            "gamemodes/cityrp/gamemode/core/derma/cl_width.lua",
            r#"
            PANEL = {}
            function PANEL:SetWide(x)
                return x > 10
            end
            wide_result = PANEL:SetWide(20)
        "#,
        );

        expect_that!(ws.expr_ty("wide_result"), eq(&LuaType::Boolean));
    }

    #[gtest]
    fn test_vararg_override_of_generic_base_method_matches_cold_after_edit() {
        let edited = VARARG_TOOLTIP.replace("panel:SetPaintedManually(false)", "");
        VirtualWorkspace::assert_warm_matches_cold(
            |ws| panel_library_workspace(ws, PANEL_ADD_LIBRARY),
            &[(VARARG_TOOLTIP_PATH, VARARG_TOOLTIP)],
            &[(VARARG_TOOLTIP_PATH, &edited)],
        );
    }

    #[gtest]
    fn test_define_baseclass_local_is_neither_unused_nor_redefined() {
        const PANELS: &str = r#"
            DEFINE_BASECLASS("BaseA")
            local FIRST = {}
            vgui.Register("cityrpFirst", FIRST, "BaseA")

            DEFINE_BASECLASS("BaseB")
            local SECOND = {}
            vgui.Register("cityrpSecond", SECOND, "BaseB")
        "#;
        let mut ws = gmod_baseclass_workspace();
        assert!(ws.check_file_for(
            DiagnosticCode::Unused,
            "gamemodes/cityrp/gamemode/core/derma/cl_unused.lua",
            PANELS,
        ));
        assert!(ws.check_file_for(
            DiagnosticCode::RedefinedLocal,
            "gamemodes/cityrp/gamemode/core/derma/cl_redefined.lua",
            PANELS,
        ));
    }

    #[gtest]
    fn test_define_baseclass_scope_follows_edit_delete_and_reopen() {
        const PATH: &str = "gamemodes/cityrp/gamemode/core/derma/cl_edit.lua";
        const FIRST: &str = r#"
            DEFINE_BASECLASS("BaseA")
            local _ = BaseClass
            DEFINE_BASECLASS("BaseB")
            local _ = BaseClass
        "#;
        const EDITED: &str = r#"
            DEFINE_BASECLASS("BaseC")
            local _ = BaseClass
            local function build()
                DEFINE_BASECLASS("BaseB")
            end
            local _ = BaseClass
        "#;
        let mut ws = gmod_baseclass_workspace();
        let file_id = ws.def_file(PATH, FIRST);
        assert_eq!(
            baseclass_reference_types(&ws, file_id),
            vec![global_ref("BaseA"), global_ref("BaseB")]
        );

        let file_id = ws.def_file(PATH, EDITED);
        assert_eq!(
            baseclass_reference_types(&ws, file_id),
            vec![global_ref("BaseC"), global_ref("BaseC")]
        );

        let uri = ws.virtual_url_generator.new_uri(PATH);
        ws.analysis.remove_file_by_uri(&uri);
        let file_id = ws.def_file(PATH, EDITED);
        assert_eq!(
            baseclass_reference_types(&ws, file_id),
            vec![global_ref("BaseC"), global_ref("BaseC")]
        );

        VirtualWorkspace::assert_warm_matches_cold(
            |ws| {
                let mut emmyrc = Emmyrc::default();
                emmyrc.gmod.enabled = true;
                ws.update_emmyrc(emmyrc);
                ws.def_gmod_call_arg_builtins();
            },
            &[(PATH, FIRST)],
            &[(PATH, EDITED)],
        );
    }

    #[gtest]
    fn test_derma_define_control_baseclass_member_uses_base_arg_syntax_id() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/baseclass_source_anchor.lua",
            r#"
            local PANEL = {}
            derma.DefineControl("AnchorPanel", "", PANEL, "EditablePanel")
        "#,
        );

        let db = ws.get_db_mut();
        let metadata = db
            .get_gmod_class_metadata_index()
            .get_file_metadata(&file_id)
            .expect("expected gmod metadata");
        let call = metadata
            .derma_define_control_calls
            .first()
            .expect("expected derma.DefineControl call metadata");
        let expected_member_id = LuaMemberId::new(
            call.args
                .get(3)
                .expect("expected base panel arg metadata")
                .syntax_id,
            file_id,
        );

        let member_item = db
            .get_member_index()
            .get_member_item(
                &LuaMemberOwner::Type(LuaTypeDeclId::global("AnchorPanel")),
                &LuaMemberKey::name("BaseClass"),
            )
            .expect("expected synthesized BaseClass member");

        assert_eq!(
            *member_item,
            crate::LuaMemberIndexItem::One(expected_member_id),
            "BaseClass member should be anchored to the base-panel arg syntax id"
        );
    }

    #[gtest]
    fn test_annotated_vgui_registration_wrapper_creates_panel_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/annotated_wrapper.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)
            ---@class Panel

            ---@generic T: Panel
            ---@[call_arg("gmod.vgui_panel", "define")]
            ---@param name string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName string
            ---@return T
            local function register_panel(name, panelTable, baseName)
                return panelTable
            end

            local PANEL = {}
            function PANEL:Paint() end

            register_panel("AnnotatedPanel", PANEL, "DFrame")
        "#,
        );

        let db = ws.get_db_mut();
        let definitions = db
            .get_gmod_class_metadata_index()
            .find_vgui_panel_definitions(db.get_vfs(), "AnnotatedPanel");
        assert_eq!(definitions.len(), 1);
        assert_eq!(
            db.get_gmod_class_metadata_index()
                .get_vgui_panel_base(db.get_vfs(), "AnnotatedPanel"),
            Some(Some("DFrame".to_string()))
        );

        let paint_member = db.get_member_index().get_member_item(
            &LuaMemberOwner::Type(LuaTypeDeclId::global("AnnotatedPanel")),
            &LuaMemberKey::name("Paint"),
        );
        assert!(
            paint_member.is_some(),
            "expected annotated wrapper to synthesize panel members for file {file_id:?}"
        );
    }

    #[gtest]
    fn test_cross_file_annotated_vgui_registration_wrapper_creates_panel_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/includes/modules/panel_registry.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)
            PanelRegistry = {}

            ---@generic T: Panel
            ---@[call_arg("gmod.vgui_panel", "define")]
            ---@param name string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName string
            ---@return T
            function PanelRegistry.Register(name, panelTable, baseName)
                return panelTable
            end
        "#,
        );

        ws.def_file(
            "lua/vgui/cross_file_annotated_wrapper.lua",
            r#"
            local PANEL = {}
            function PANEL:Paint() end

            PanelRegistry.Register("CrossFilePanel", PANEL, "DFrame")
        "#,
        );

        let db = ws.get_db_mut();
        let definitions = db
            .get_gmod_class_metadata_index()
            .find_vgui_panel_definitions(db.get_vfs(), "CrossFilePanel");
        assert_eq!(definitions.len(), 1);
        assert_eq!(
            db.get_gmod_class_metadata_index()
                .get_vgui_panel_base(db.get_vfs(), "CrossFilePanel"),
            Some(Some("DFrame".to_string()))
        );

        let paint_member = db.get_member_index().get_member_item(
            &LuaMemberOwner::Type(LuaTypeDeclId::global("CrossFilePanel")),
            &LuaMemberKey::name("Paint"),
        );
        assert!(
            paint_member.is_some(),
            "expected cross-file annotated wrapper to synthesize panel members"
        );
    }

    #[gtest]
    fn test_colon_annotated_vgui_registration_wrapper_maps_self_parameter() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/colon_annotated_wrapper.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)
            local registry = {}

            ---@generic T: Panel
            ---@[call_arg("gmod.vgui_panel", "define")]
            ---@param name string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName string
            ---@return T
            function registry:Register(name, panelTable, baseName)
                return panelTable
            end

            local PANEL = {}
            function PANEL:Paint() end

            registry:Register("ColonPanel", PANEL, "DFrame")
        "#,
        );

        let db = ws.get_db_mut();
        let definitions = db
            .get_gmod_class_metadata_index()
            .find_vgui_panel_definitions(db.get_vfs(), "ColonPanel");
        assert_eq!(definitions.len(), 1);
        assert_eq!(
            db.get_gmod_class_metadata_index()
                .get_vgui_panel_base(db.get_vfs(), "ColonPanel"),
            Some(Some("DFrame".to_string()))
        );

        let paint_member = db.get_member_index().get_member_item(
            &LuaMemberOwner::Type(LuaTypeDeclId::global("ColonPanel")),
            &LuaMemberKey::name("Paint"),
        );
        assert!(
            paint_member.is_some(),
            "expected colon-call annotated wrapper to synthesize panel members"
        );
    }

    const SHARED_PANEL_A: &str = "lua/vgui/a_panel.lua";
    const SHARED_PANEL_A_TEXT: &str = r#"
            local PANEL = {}
            function PANEL:Init() end
            vgui.Register("SharedPanel", PANEL, "DFrame")
        "#;
    const SHARED_PANEL_B: &str = "lua/vgui/b_panel.lua";
    const SHARED_PANEL_B_TEXT: &str = r#"
            local PANEL = {}
            function PANEL:Init() end
            vgui.Register("SharedPanel", PANEL, "DPanel")
        "#;

    fn shared_panel_workspace(ws: &mut VirtualWorkspace) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
    }

    fn shared_panel_base(ws: &VirtualWorkspace) -> Option<Option<String>> {
        let db = ws.analysis.compilation.get_db();
        db.get_gmod_class_metadata_index()
            .get_vgui_panel_base(db.get_vfs(), "SharedPanel")
    }

    fn shared_panel_definition_files(ws: &VirtualWorkspace) -> Vec<crate::FileId> {
        let db = ws.analysis.compilation.get_db();
        db.get_gmod_class_metadata_index()
            .find_vgui_panel_definitions(db.get_vfs(), "SharedPanel")
            .into_iter()
            .map(|(file_id, _)| file_id)
            .collect()
    }

    /// Two files registering one panel elect the base of the one first by
    /// path, whichever was defined first.
    #[gtest]
    fn test_duplicate_vgui_panel_base_follows_file_path_not_definition_order() {
        for files in [
            [
                (SHARED_PANEL_A, SHARED_PANEL_A_TEXT),
                (SHARED_PANEL_B, SHARED_PANEL_B_TEXT),
            ],
            [
                (SHARED_PANEL_B, SHARED_PANEL_B_TEXT),
                (SHARED_PANEL_A, SHARED_PANEL_A_TEXT),
            ],
        ] {
            let mut ws = VirtualWorkspace::new();
            shared_panel_workspace(&mut ws);
            for (path, text) in files {
                ws.def_file(path, text);
            }
            let a_panel = ws
                .analysis
                .get_file_id(&ws.virtual_url_generator.new_uri(SHARED_PANEL_A))
                .expect("a_panel file id");
            let b_panel = ws
                .analysis
                .get_file_id(&ws.virtual_url_generator.new_uri(SHARED_PANEL_B))
                .expect("b_panel file id");

            assert_eq!(shared_panel_base(&ws), Some(Some("DFrame".to_string())));
            assert_eq!(shared_panel_definition_files(&ws), vec![a_panel, b_panel]);
        }
    }

    /// Deleting and re-creating the file first by path gives it the larger
    /// id; its base still wins, and the workspace matches a cold build.
    #[gtest]
    fn test_duplicate_vgui_panel_base_survives_recreating_the_earlier_file() {
        let shifted_a = format!("\n{SHARED_PANEL_A_TEXT}");
        let mut warm = VirtualWorkspace::assert_warm_matches_cold(
            shared_panel_workspace,
            &[
                (SHARED_PANEL_A, SHARED_PANEL_A_TEXT),
                (SHARED_PANEL_B, SHARED_PANEL_B_TEXT),
            ],
            &[(SHARED_PANEL_A, shifted_a.as_str())],
        );
        assert_eq!(shared_panel_base(&warm), Some(Some("DFrame".to_string())));

        let a_uri = warm.virtual_url_generator.new_uri(SHARED_PANEL_A);
        let old_a_panel = warm
            .analysis
            .remove_file_by_uri(&a_uri)
            .0
            .expect("a_panel should be removed");
        assert_eq!(shared_panel_base(&warm), Some(Some("DPanel".to_string())));

        let a_panel = warm.def_file(SHARED_PANEL_A, SHARED_PANEL_A_TEXT);
        let b_panel = warm
            .analysis
            .get_file_id(&warm.virtual_url_generator.new_uri(SHARED_PANEL_B))
            .expect("b_panel file id");
        assert_ne!(a_panel, old_a_panel);
        assert!(a_panel.id > b_panel.id);
        assert_eq!(shared_panel_base(&warm), Some(Some("DFrame".to_string())));
        assert_eq!(shared_panel_definition_files(&warm), vec![a_panel, b_panel]);

        let mut cold = VirtualWorkspace::new();
        shared_panel_workspace(&mut cold);
        cold.def_files(vec![
            (SHARED_PANEL_A, SHARED_PANEL_A_TEXT),
            (SHARED_PANEL_B, SHARED_PANEL_B_TEXT),
        ]);
        assert_eq!(shared_panel_base(&cold), shared_panel_base(&warm));
        assert_eq!(warm.semantic_digest(), cold.semantic_digest());
        assert!(warm.stale_derivations().is_empty());
    }

    #[gtest]
    fn test_annotated_network_var_wrapper_synthesizes_get_set_with_reordered_args() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/annotated_network/shared.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)

            ---@[call_arg("gmod.network_var", "define")]
            ---@param name string
            ---@[call_arg("gmod.network_var", "type")]
            ---@param typeName string
            local function addNetworkVar(name, typeName)
            end

            function ENT:SetupDataTables()
                addNetworkVar("Enabled", "Bool")
            end
        "#,
        );

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("annotated_network"));
        let getter = db
            .get_member_index()
            .get_member_item(&owner, &LuaMemberKey::name("GetEnabled"));
        let setter = db
            .get_member_index()
            .get_member_item(&owner, &LuaMemberKey::name("SetEnabled"));

        assert!(getter.is_some(), "expected annotated wrapper getter");
        assert!(setter.is_some(), "expected annotated wrapper setter");
    }

    #[gtest]
    fn test_annotated_network_var_overload_roles_synthesize_omitted_slot_form() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/annotated_network_overload/shared.lua",
            r#"
            ---@attribute overload_call_arg(param: integer, domain: string, role: string, priority: integer?)

            ---@[overload_call_arg(0, "gmod.network_var", "type")]
            ---@[overload_call_arg(1, "gmod.network_var", "define")]
            ---@overload fun(type: string, name: string, extended?: table)
            ---@[call_arg("gmod.network_var", "type")]
            ---@param type string
            ---@param slot number
            ---@[call_arg("gmod.network_var", "define")]
            ---@param name string
            ---@param extended? table
            local function DefineNetworkVar(type, slot, name, extended)
            end

            function ENT:SetupDataTables()
                DefineNetworkVar("Bool", "Active")
                DefineNetworkVar("Float", 0, "Speed")
            end
        "#,
        );

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("annotated_network_overload"));
        for name in ["GetActive", "SetActive", "GetSpeed", "SetSpeed"] {
            let member = db
                .get_member_index()
                .get_member_item(&owner, &LuaMemberKey::name(name));
            assert!(
                member.is_some(),
                "expected annotated NetworkVar overload to synthesize {name}"
            );
        }
    }

    #[gtest]
    fn test_annotated_network_var_element_wrapper_synthesizes_number_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/entities/annotated_network_element/shared.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)

            ---@[call_arg("gmod.network_var", "define_element")]
            ---@param name string
            ---@[call_arg("gmod.network_var", "type")]
            ---@param typeName string
            local function addNetworkElement(name, typeName)
            end

            function ENT:SetupDataTables()
                addNetworkElement("VelocityX", "Vector")
            end

            local value = ENT:GetVelocityX()
        "#,
        );

        let value_type = local_name_type(&mut ws, file_id, "value");
        assert!(
            matches!(value_type, LuaType::Number | LuaType::Integer),
            "NetworkVarElement wrapper should synthesize numeric getter, got {value_type:?}"
        );
    }

    #[gtest]
    fn test_annotated_network_var_element_overload_roles_synthesize_omitted_slot_form() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/entities/annotated_network_element_overload/shared.lua",
            r#"
            ---@attribute overload_call_arg(param: integer, domain: string, role: string, priority: integer?)

            ---@[overload_call_arg(0, "gmod.network_var", "type")]
            ---@[overload_call_arg(2, "gmod.network_var", "define_element")]
            ---@overload fun(type: string, element: string, name: string, extended?: table)
            ---@[call_arg("gmod.network_var", "type")]
            ---@param type string
            ---@param slot number
            ---@param element string
            ---@[call_arg("gmod.network_var", "define_element")]
            ---@param name string
            ---@param extended? table
            local function DefineNetworkVarElement(type, slot, element, name, extended)
            end

            function ENT:SetupDataTables()
                DefineNetworkVarElement("Vector", "x", "OffsetX")
                DefineNetworkVarElement("Vector", 0, "y", "OffsetY")
            end

            local x = ENT:GetOffsetX()
            local y = ENT:GetOffsetY()
        "#,
        );

        for name in ["x", "y"] {
            let value_type = local_name_type(&mut ws, file_id, name);
            assert!(
                matches!(value_type, LuaType::Number | LuaType::Integer),
                "NetworkVarElement overload wrapper should synthesize numeric getter for {name}, got {value_type:?}"
            );
        }
    }

    #[gtest]
    fn test_annotated_derma_skin_wrapper_records_skin_definition() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/skins/annotated_skin_wrapper.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)
            ---@[call_arg("gmod.derma_skin", "define")]
            ---@param skinName string
            ---@param description string
            ---@param skin table
            local function define_skin(skinName, description, skin) end

            define_skin("AnnotatedSkin", "test skin", {})
        "#,
        );

        let db = ws.get_db_mut();
        let definitions = db
            .get_gmod_class_metadata_index()
            .find_derma_skin_definitions(db.get_vfs(), "AnnotatedSkin");

        assert_eq!(definitions.len(), 1);
    }

    #[gtest]
    fn test_scripted_class_detection_does_not_match_lookalike_builtin_paths() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/lookalike_paths.lua",
            r#"
            mylib = { vgui = {}, derma = {} }
            function mylib.vgui.Register(name, panel, base) end
            function mylib.derma.DefineControl(name, description, panel, base) end
            function mylib.derma.DefineSkin(name, description, skin) end

            local PANEL = {}
            mylib.vgui.Register("LookalikePanel", PANEL, "DPanel")
            mylib.derma.DefineControl("LookalikeControl", "desc", PANEL, "DPanel")
            mylib.derma.DefineSkin("LookalikeSkin", "desc", {})
        "#,
        );

        let db = ws.get_db_mut();
        assert!(
            db.get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .is_none()
        );
        assert!(
            db.get_gmod_class_metadata_index()
                .find_vgui_panel_definitions(db.get_vfs(), "LookalikePanel")
                .is_empty()
        );
        assert!(
            db.get_gmod_class_metadata_index()
                .find_vgui_panel_definitions(db.get_vfs(), "LookalikeControl")
                .is_empty()
        );
        assert!(
            db.get_gmod_class_metadata_index()
                .find_derma_skin_definitions(db.get_vfs(), "LookalikeSkin")
                .is_empty()
        );
    }

    #[gtest]
    fn test_ent_base_from_shared_file_sets_folder_class_super_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "entities/entities/cityrp_money/sh_init.lua",
            r#"
            ENT.Base = "cityrp_base"
        "#,
        );

        let file_id = ws.def_file(
            "entities/entities/cityrp_money/init.lua",
            r#"
            function ENT:Initialize()
            end
        "#,
        );

        {
            let db = ws.get_db_mut();
            let class_id = LuaTypeDeclId::global("cityrp_money");
            let super_types: Vec<_> = db
                .get_type_index()
                .get_super_types_iter(&class_id)
                .map(|iter| iter.cloned().collect())
                .unwrap_or_default();

            assert!(
                super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("cityrp_base"))),
                "expected cityrp_base super type, got {super_types:?}"
            );
        }

        let name_expr = ws.get_node::<LuaNameExpr>(file_id);
        let token = name_expr.get_name_token().expect("expected ENT name token");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let semantic_info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info for ENT");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("cityrp_money"))
        );
    }

    #[gtest]
    fn test_ent_base_known_gmod_bases_preserve_named_super_type() {
        for (class_name, base_name) in [
            ("mapped_anim", "base_anim"),
            ("mapped_brush", "base_brush"),
            ("mapped_filter", "base_filter"),
            ("mapped_gmodentity", "base_gmodentity"),
            ("mapped_nextbot", "base_nextbot"),
            ("mapped_point", "base_point"),
        ] {
            let mut ws = VirtualWorkspace::new();
            let mut emmyrc = Emmyrc::default();
            emmyrc.gmod.enabled = true;
            emmyrc
                .gmod
                .scripted_class_scopes
                .set_include(vec![legacy_scope("entities/**")]);
            ws.update_emmyrc(emmyrc);
            ws.def_gmod_call_arg_builtins();

            ws.def_file(
                &format!("lua/entities/{class_name}/shared.lua"),
                &format!(r#"ENT.Base = "{base_name}""#),
            );

            let db = ws.get_db_mut();
            let class_id = LuaTypeDeclId::global(class_name);
            let super_types: Vec<_> = db
                .get_type_index()
                .get_super_types_iter(&class_id)
                .map(|iter| iter.cloned().collect())
                .unwrap_or_default();

            assert!(
                super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("ENT"))),
                "expected ENT super type for {class_name}, got {super_types:?}"
            );
            assert!(
                super_types.contains(&LuaType::Ref(LuaTypeDeclId::global(base_name))),
                "expected named {base_name} super type for {class_name}, got {super_types:?}"
            );
        }
    }

    /// Verifies that `ENT.Type = "nextbot"` injects `NextBot` as a super-type
    /// on the synthesized entity class. This mirrors C++ metatable injection
    /// where `NextBot` methods (StartActivity, loco, etc.) become available on
    /// entities with `Type = "nextbot"`.
    #[gtest]
    fn test_ent_type_nextbot_injects_nextbot_super_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/base_nextbot/shared.lua",
            r#"
            ENT.Base = "base_entity"
            ENT.Type = "nextbot"
            "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("base_nextbot");
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("NextBot"))),
            "expected NextBot super type for base_nextbot (legacy ENT.Type assignment), got {super_types:?}"
        );
    }

    #[gtest]
    fn registered_entity_keeps_its_base_while_typing_an_empty_define_baseclass() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        ws.def("---@class audit_parent\nlocal Parent = {}");
        let path = "lua/autorun/register_entity.lua";
        let uri = ws.virtual_url_generator.new_uri(path);
        let base = "DEFINE_BASECLASS(\"audit_parent\")\n";
        let registration =
            "local ENT = {Type = \"anim\"}\nscripted_ents.Register(ENT, \"audit_child\")\n";
        let class = LuaTypeDeclId::global("audit_child");
        let expected = Some(vec![global_ref("audit_parent")]);

        for call in ["", "DEFINE_BASECLASS()\n", ""] {
            ws.def_file(path, &format!("{base}{call}{registration}"));
            assert_eq!(
                ws.get_db_mut().get_type_index().get_super_types(&class),
                expected
            );
        }

        ws.analysis.remove_file_by_uri(&uri);
        ws.def_file(path, &format!("{base}DEFINE_BASECLASS()\n{registration}"));
        assert_eq!(
            ws.get_db_mut().get_type_index().get_super_types(&class),
            expected
        );
    }

    /// Verifies that `ENT.Type = "nextbot"` in a `scripted_ents.Register` table
    /// literal also injects `NextBot` as a super-type. Uses a non-scoped path so
    /// the `scripted_ents.Register` synthesis path runs (scoped `ENT` tables
    /// are handled by `synthesize_scoped_base_assignments_with`).
    #[gtest]
    fn test_ent_type_nextbot_in_register_table_injects_nextbot_super_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/my_nextbot_init.lua",
            r#"
            local ENT = {
                Base = "base_entity",
                Type = "nextbot",
            }

            scripted_ents.Register(ENT, "my_nextbot")
            "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("my_nextbot");
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("NextBot"))),
            "expected NextBot super type for my_nextbot (scripted_ents.Register table), got {super_types:?}"
        );
    }

    /// `scripted_ents.Register` gives a table that sets no `Base` the base its
    /// `Type` names, reading the table as it stands at the call.
    #[gtest]
    fn test_register_without_base_inherits_the_base_its_type_assignment_names() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/weapons/gmod_tool/stools/resizer.lua",
            r#"
            local ENT = {}
            ENT.Type = "anim"

            scripted_ents.Register(ENT, "size_handler")
            "#,
        );

        let db = ws.get_db_mut();
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&LuaTypeDeclId::global("size_handler"))
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("base_anim"))),
            "expected base_anim super type for size_handler, got {super_types:?}"
        );
    }

    /// A `Base` assigned before `scripted_ents.Register` wins over the base the
    /// table's `Type` would select.
    #[gtest]
    fn test_register_with_an_assigned_base_ignores_the_type_fallback() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/weapons/gmod_tool/stools/resizer.lua",
            r#"
            local ENT = {}
            ENT.Type = "anim"
            ENT.Base = "base_gmodentity"

            scripted_ents.Register(ENT, "size_handler")
            "#,
        );

        let db = ws.get_db_mut();
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&LuaTypeDeclId::global("size_handler"))
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert_eq!(
            super_types,
            vec![LuaType::Ref(LuaTypeDeclId::global("base_gmodentity"))]
        );
    }

    /// A registered class is named by its id's last segment, like a doc class,
    /// whichever site created its declaration.
    #[gtest]
    fn test_registered_namespaced_panel_class_is_named_by_its_last_segment() {
        const REGISTER_PATH: &str = "plugins/contextmenu/derma/cl_singlestringentry.lua";
        const REGISTER: &str = "local PANEL = {}
function PANEL:SetText(text) end
vgui.Register(\"FL.SingleStringEntry\", PANEL, \"EditablePanel\")
";
        let class_name = |ws: &mut VirtualWorkspace| {
            ws.get_db_mut()
                .get_type_index()
                .get_type_decl(&LuaTypeDeclId::global("FL.SingleStringEntry"))
                .expect("registered class")
                .get_name()
                .to_string()
        };
        for create_sites in [false, true] {
            let mut ws = VirtualWorkspace::new();
            let mut emmyrc = Emmyrc::default();
            emmyrc.gmod.enabled = true;
            ws.update_emmyrc(emmyrc);
            let mut files = vec![
                (
                    "lua/includes/builtins.lua",
                    crate::GMOD_CALL_ARG_BUILTINS_FIXTURE,
                ),
                (
                    "lua/includes/panels.lua",
                    "---@class Panel
---@class EditablePanel: Panel
",
                ),
                (REGISTER_PATH, REGISTER),
            ];
            if create_sites {
                files.push((
                    "plugins/contextmenu/contexts/sh_admin.lua",
                    "if CLIENT then
    first_reason = vgui.Create(\"FL.SingleStringEntry\")
    second_reason = vgui.Create(\"FL.SingleStringEntry\")
end
",
                ));
            }
            ws.def_files(files);
            assert_eq!(class_name(&mut ws), "SingleStringEntry", "{create_sites}");

            ws.def_file(
                REGISTER_PATH,
                &format!(
                    "{REGISTER}
"
                ),
            );
            assert_eq!(class_name(&mut ws), "SingleStringEntry", "{create_sites}");
        }
    }

    /// Verifies that `SWEP.Type = "nextbot"` does NOT inject `NextBot` as a
    /// super-type. The `Type` field on non-entity scripted classes has
    /// different semantics and should not trigger entity framework injection.
    #[gtest]
    fn test_sweapon_type_nextbot_does_not_inject_nextbot_super_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("weapons/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/weapons/my_sweapon/shared.lua",
            r#"
            SWEP.Type = "nextbot"
            "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("my_sweapon");
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert!(
            !super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("NextBot"))),
            "NextBot should NOT be a super-type for SWEP.Type='nextbot', got {super_types:?}"
        );
    }

    #[gtest]
    fn test_ent_base_ai_preserves_named_super_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/mapped_npc/shared.lua",
            r#"
            ENT.Base = "base_ai"
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("mapped_npc");
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("ENT"))),
            "expected ENT super type, got {super_types:?}"
        );
        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("base_ai"))),
            "expected named base_ai super type, got {super_types:?}"
        );
    }

    #[gtest]
    fn test_named_gmod_entity_bases_provide_base_specific_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_ids = ws.def_files(vec![
            (
                "annotations/custom_classes.lua",
                r#"
                ---@class Entity
                ---@class NPC : Entity

                ---@class base_gmodentity : Entity
                local base_gmodentity = {}

                ---@param ply? Player|NULL
                function base_gmodentity:SetPlayer(ply) end
                ---@return Player|NULL
                function base_gmodentity:GetPlayer() end

                ---@class base_ai : NPC
                local base_ai = {}

                ---@return number
                function base_ai:GetNPCClass() end
                ---@param class number
                function base_ai:SetNPCClass(class) end
            "#,
            ),
            (
                "lua/entities/mapped_ent/shared.lua",
                r#"
                ENT.Base = "base_gmodentity"

                function ENT:Initialize()
                    self:SetPlayer(nil)
                    local ply = self:GetPlayer()
                end
            "#,
            ),
            (
                "lua/entities/mapped_npc/shared.lua",
                r#"
                ENT.Base = "base_ai"

                function ENT:Initialize()
                    local class = self:GetNPCClass()
                    self:SetNPCClass(class)
                end
            "#,
            ),
        ]);

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        for file_id in file_ids.into_iter().skip(1) {
            let diagnostics = ws
                .analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default();
            let undefined_fields: Vec<_> = diagnostics
                .into_iter()
                .filter(|diagnostic| diagnostic.code == undefined_field_code)
                .collect();
            assert!(
                undefined_fields.is_empty(),
                "unexpected undefined-field diagnostics: {undefined_fields:?}"
            );
        }
    }

    #[gtest]
    fn test_scripted_entity_self_baseclass_calls_are_non_nil() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.enable_check(DiagnosticCode::NeedCheckNil);

        let file_id = ws.def_file(
            "gamemodes/terrortown/entities/entities/tot_smokenade/cl_init.lua",
            r#"
            ---@class Entity
            ---@class base_anim : Entity
            local base_anim = {}

            function base_anim:Draw(flags) end
            function base_anim:DrawTranslucent(flags) end

            ENT.Base = "base_anim"

            function ENT:Draw(flags)
                self.BaseClass.Draw(self, flags)
            end

            function ENT:DrawTranslucent(flags)
                self.BaseClass.DrawTranslucent(self, flags)
            end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let false_positive_codes = [DiagnosticCode::UndefinedField, DiagnosticCode::NeedCheckNil]
            .map(|code| Some(NumberOrString::String(code.get_name().to_string())));

        assert!(
            diagnostics
                .iter()
                .all(|diag| !false_positive_codes.contains(&diag.code)),
            "unexpected self.BaseClass diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_gamemode_self_baseclass_members_resolve_in_gm_methods() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_ids = ws.def_files(vec![
            (
                "garrysmod/gamemodes/base/gamemode/cl_init.lua",
                r#"
                ---@class GM
                function GM:Initialize() end
                function GM:HUDShouldDraw(name) return true end
                function GM:UpdateAnimation(ply, vel, maxseqgroundspeed) end
                "#,
            ),
            (
                "gamemodes/terrortown/gamemode/cl_init.lua",
                r#"
                DEFINE_BASECLASS("gamemode_base")

                function GM:Initialize()
                    self.BaseClass:Initialize()
                end
                "#,
            ),
            (
                "gamemodes/terrortown/gamemode/cl_hud.lua",
                r#"
                function GM:HUDShouldDraw(name)
                    return self.BaseClass.HUDShouldDraw(self, name)
                end
                "#,
            ),
            (
                "gamemodes/terrortown/gamemode/player_ext_shd.lua",
                r#"
                function GM:UpdateAnimation(ply, vel, maxseqgroundspeed)
                    return self.BaseClass.UpdateAnimation(self, ply, vel, maxseqgroundspeed)
                end
                "#,
            ),
        ]);

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        for file_id in file_ids.into_iter().skip(1) {
            let diagnostics = ws
                .analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default();
            let undefined_fields: Vec<_> = diagnostics
                .into_iter()
                .filter(|diag| diag.code == undefined_field_code)
                .collect();
            assert!(
                undefined_fields.is_empty(),
                "unexpected gamemode BaseClass undefined-field diagnostics: {undefined_fields:?}"
            );
        }
    }

    /// A workspace that *is* a gamemode checkout (`gamemode/` directly under
    /// the workspace root, e.g. opening `gamemodes/<name>` itself in the
    /// editor) has no `gamemodes/` path segment for the scope rules to anchor
    /// on, but its `gamemode/**` files author the `GM` table all the same.
    /// `DeriveGamemode` must still synthesize `BaseClass` on the scoped class.
    #[gtest]
    fn test_gamemode_self_baseclass_members_resolve_in_root_gamemode_layout() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        let file_ids = ws.def_files(vec![
            (
                "gamemodes/sandbox/gamemode/init.lua",
                r#"
                function GM:Initialize() end
                function GM:HUDShouldDraw(name) return true end
                "#,
            ),
            (
                "gamemode/shared.lua",
                r#"
                DeriveGamemode("sandbox")

                function GM:DrawInformation() end
                "#,
            ),
            (
                "gamemode/init.lua",
                r#"
                function GM:Initialize()
                    self.BaseClass:Initialize()
                end
                "#,
            ),
            (
                "gamemode/cl_hud.lua",
                r#"
                function GM:HUDShouldDraw(name)
                    return self.BaseClass.HUDShouldDraw(self, name)
                end
                "#,
            ),
            // `GAMEMODE` is the runtime global for the current gamemode
            // table, so plugin files must see the gamemode class members too.
            (
                "plugins/foo/sh_main.lua",
                r#"
                GAMEMODE = GM
                function PLUGIN:Init()
                    GAMEMODE:DrawInformation()
                    GAMEMODE.BaseClass:Initialize()
                end
                "#,
            ),
        ]);

        let checked_codes = [
            NumberOrString::String(DiagnosticCode::UndefinedField.get_name().to_string()),
            NumberOrString::String(DiagnosticCode::UndefinedMethod.get_name().to_string()),
        ];

        for (index, file_id) in file_ids.into_iter().enumerate() {
            let db = ws.get_db_mut();
            if index < 4 {
                let scope_info = db
                    .get_gmod_infer_index()
                    .get_scoped_class_info(&file_id)
                    .expect("expected gamemode scope info");
                assert_eq!(scope_info.global_name, "GM");
                assert!(
                    scope_info.class_name.starts_with("gamemode_"),
                    "expected gamemode_* class name, got {:?}",
                    scope_info.class_name
                );
            }

            let diagnostics = ws
                .analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default();
            let flagged: Vec<_> = diagnostics
                .into_iter()
                .filter(|diag| {
                    diag.code
                        .as_ref()
                        .is_some_and(|code| checked_codes.contains(code))
                })
                .collect();
            assert!(
                flagged.is_empty(),
                "unexpected gamemode diagnostics in file {index}: {flagged:?}"
            );
        }
    }

    /// A workspace rooted at `garrysmod/` holds many gamemodes. `GAMEMODE` in
    /// a file under `gamemodes/<name>/` outside `gamemode/**` (a schema
    /// plugin) is that gamemode's table, so the hooks its base gamemode
    /// defines resolve there.
    #[gtest]
    fn test_gamemode_global_in_game_root_plugin_resolves_derived_gamemode_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        let annotations_root = ws.virtual_url_generator.base.join("annotations");
        ws.analysis.add_library_workspace(annotations_root);

        let file_ids = ws.def_files(vec![
            (
                "annotations/gm.lua",
                r#"
                ---@meta
                ---@class GM
                GM = {}

                ---@type GM
                GAMEMODE = nil
                "#,
            ),
            (
                "gamemodes/helix/gamemode/init.lua",
                r#"
                function GM:CanPlayerTakeItem(client, item) return true end
                "#,
            ),
            (
                "gamemodes/ixhl2rp/gamemode/init.lua",
                r#"
                DeriveGamemode("helix")
                "#,
            ),
            (
                "gamemodes/ixhl2rp/plugins/writing/sv_hooks.lua",
                r#"
                function PLUGIN:Init()
                    return GAMEMODE:CanPlayerTakeItem(nil, nil)
                end
                "#,
            ),
        ]);

        let checked_codes = [
            NumberOrString::String(DiagnosticCode::UndefinedField.get_name().to_string()),
            NumberOrString::String(DiagnosticCode::UndefinedMethod.get_name().to_string()),
        ];
        let flagged: Vec<_> = ws
            .analysis
            .diagnose_file(file_ids[3], CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diag| {
                diag.code
                    .as_ref()
                    .is_some_and(|code| checked_codes.contains(code))
            })
            .collect();
        assert!(
            flagged.is_empty(),
            "unexpected gamemode diagnostics in the plugin: {flagged:?}"
        );
    }

    /// `DeriveGamemode` runs once per realm entry file (`init.lua`
    /// server-side, `cl_init.lua` client-side). The synthesized `BaseClass`
    /// member must exist per realm: a bare existence dedup lets whichever
    /// file analyzes first own the only record, and that record's realm then
    /// hides the base edge from the other realm's readers — so the answer
    /// depends on analysis order.
    #[gtest]
    fn test_derive_gamemode_baseclass_member_is_filed_per_realm() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        // Sorted order: cl_hud, cl_init, init, sv_main, sandbox init. The
        // client entry analyzes ahead of the server entry, so a first-writer
        // dedup would leave only the client member.
        let file_ids = ws.def_files(vec![
            (
                "gamemodes/sandbox/gamemode/init.lua",
                r#"
                function GM:Initialize() end
                "#,
            ),
            (
                "gamemode/cl_init.lua",
                r#"
                DeriveGamemode("sandbox")
                "#,
            ),
            (
                "gamemode/init.lua",
                r#"
                DeriveGamemode("sandbox")
                "#,
            ),
            (
                "gamemode/cl_hud.lua",
                r#"
                function GM:Draw()
                    local clientBase = self.BaseClass
                end
                "#,
            ),
            (
                "gamemode/sv_main.lua",
                r#"
                function GM:Init()
                    local serverBase = self.BaseClass
                end
                "#,
            ),
        ]);

        let (cl_hud_id, cl_init_id, init_id, sv_main_id) =
            (file_ids[0], file_ids[1], file_ids[2], file_ids[3]);

        let class_name = {
            let db = ws.get_db_mut();
            db.get_gmod_infer_index()
                .get_scoped_class_info(&init_id)
                .expect("expected gamemode scope info")
                .class_name
                .clone()
        };

        // Both derives file a member under the scoped class — one per realm —
        // and each realm's reader resolves it to the same base class.
        {
            let db = ws.get_db_mut();
            let owner = LuaMemberOwner::Type(LuaTypeDeclId::global(&class_name));
            let member_files: Vec<crate::FileId> = db
                .get_member_index()
                .get_member_item(&owner, &LuaMemberKey::name("BaseClass"))
                .map(|item| {
                    item.get_member_ids()
                        .iter()
                        .map(|member_id| member_id.file_id)
                        .collect()
                })
                .unwrap_or_default();
            assert_eq!(
                {
                    let mut sorted = member_files.clone();
                    sorted.sort();
                    sorted
                },
                vec![cl_init_id, init_id],
                "expected one BaseClass member per realm entry file"
            );
        }

        for (reader_id, local) in [(cl_hud_id, "clientBase"), (sv_main_id, "serverBase")] {
            let typ = local_name_type(&mut ws, reader_id, local);
            assert_eq!(
                ws.humanize_type(typ),
                "gamemode_sandbox",
                "BaseClass must resolve in the reader's own realm"
            );
        }
    }

    /// A table a loader publishes under two scope globals is the base of
    /// both scopes' classes.
    #[gtest]
    fn test_a_table_published_under_two_scope_globals_declares_both_classes() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "gamemode/core/libs/sh_plugin.lua",
            r#"
            local PLUGIN = {}
            _G["PLUGIN"] = PLUGIN
            _G["SCHEMA"] = PLUGIN
            "#,
        );

        let type_index = ws.get_db_mut().get_type_index();
        let declared = ["PLUGIN", "SCHEMA"].map(|name| {
            type_index
                .get_type_decl(&LuaTypeDeclId::global(name))
                .is_some()
        });
        expect_that!(declared, eq([true, true]));
    }

    #[gtest]
    fn test_scoped_class_helpers_target_only_scope_table() {
        // A gamemode-scope file can author other scripted tables (panels,
        // skins). AccessorFunc/NetworkVar/DEFINE_BASECLASS inside it must
        // target the table the file registers, not leak onto the scope's
        // class (gamemode_*): otherwise the gamemode type gains panel
        // members and panel supertypes it does not have at runtime.
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_ids = ws.def_files(vec![
            (
                "gamemode/init.lua",
                r#"
                DeriveGamemode("sandbox")
                AccessorFunc(GM, "m_GamemodeKey", "GamemodeKey", FORCE_BOOL)
                "#,
            ),
            (
                "gamemode/core/derma/cl_row.lua",
                r#"
                DEFINE_BASECLASS("EditablePanel")
                local PANEL = {}
                AccessorFunc(PANEL, "backgroundIndex", "BackgroundIndex", FORCE_NUMBER)
                vgui.Register("cityrpRow", PANEL, "EditablePanel")
                "#,
            ),
            // Same shapes in a `gamemodes/*` layout: the leaks must not
            // depend on where the workspace root sits.
            (
                "gamemodes/ttt/gamemode/cl_row.lua",
                r#"
                DEFINE_BASECLASS("DPanel")
                local PANEL = {}
                AccessorFunc(PANEL, "otherKey", "OtherKey", FORCE_NUMBER)
                vgui.Register("tttRow", PANEL, "DPanel")
                "#,
            ),
        ]);

        let db = ws.get_db_mut();
        let root_class_name = db
            .get_gmod_infer_index()
            .get_scoped_class_info(&file_ids[0])
            .expect("expected gamemode scope info")
            .class_name
            .clone();
        let members_of = |name: &str| -> Vec<String> {
            db.get_member_index()
                .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global(name)))
                .map(|members| {
                    members
                        .iter()
                        .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                        .collect()
                })
                .unwrap_or_default()
        };
        let supers_of = |name: &str| -> Vec<String> {
            db.get_type_index()
                .get_super_types(&LuaTypeDeclId::global(name))
                .unwrap_or_default()
                .iter()
                .map(|typ| format!("{typ:?}"))
                .collect()
        };

        for gamemode_class in [root_class_name.as_str(), "gamemode_ttt"] {
            let members = members_of(gamemode_class);
            for leaked in [
                "GetBackgroundIndex",
                "SetBackgroundIndex",
                "backgroundIndex",
                "GetOtherKey",
                "SetOtherKey",
                "otherKey",
            ] {
                assert!(
                    !members.iter().any(|m| m == leaked),
                    "{gamemode_class} must not gain panel member {leaked}: {members:?}"
                );
            }
            let supers = supers_of(gamemode_class);
            for leaked_super in ["EditablePanel", "DPanel"] {
                assert!(
                    !supers.iter().any(|s| s.contains(leaked_super)),
                    "{gamemode_class} must not gain panel supertype {leaked_super}: {supers:?}"
                );
            }
        }

        // GM-targeted AccessorFunc still attaches to the scope class.
        let members = members_of(&root_class_name);
        for wanted in ["GetGamemodeKey", "SetGamemodeKey", "m_GamemodeKey"] {
            assert!(
                members.iter().any(|m| m == wanted),
                "gamemode class lost its own accessor member {wanted}: {members:?}"
            );
        }

        // Panel tables still receive their accessor members via the
        // arg0-typed accessor index.
        for panel in ["cityrpRow", "tttRow"] {
            let members = members_of(panel);
            assert!(
                !members.is_empty(),
                "{panel} kept its accessor members: {members:?}"
            );
        }
    }

    #[gtest]
    fn test_doc_param_resolves_scoped_entity_type_without_type_not_found() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::TypeNotFound);

        ws.def_files(vec![
            (
                "lua/entities/base_glide_car/shared.lua",
                r#"
                function ENT:Initialize()
                end
            "#,
            ),
            (
                "lua/autorun/use_base.lua",
                r#"
                ---@param ent base_glide_car
                local function consume(ent)
                end
            "#,
            ),
        ]);

        let param_uri = ws.virtual_url_generator.new_uri("lua/autorun/use_base.lua");
        let param_file_id = ws
            .analysis
            .get_file_id(&param_uri)
            .expect("expected test file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(param_file_id, CancellationToken::new())
            .unwrap_or_default();

        let type_not_found_code = Some(NumberOrString::String(
            DiagnosticCode::TypeNotFound.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != type_not_found_code),
            "unexpected type-not-found diagnostics: {diagnostics:?}"
        );
    }

    fn vgui_table_class_setup(ws: &mut VirtualWorkspace) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
    }

    const VGUI_PANEL_FILE: &str = "lua/vgui/panel_table.lua";
    const VGUI_PANEL_UNREGISTERED: &str = r#"
            local PANEL = {}
            function PANEL:Init() end
            MYPANEL = PANEL
        "#;
    const VGUI_PANEL_REGISTERED: &str = r#"
            local PANEL = {}
            function PANEL:Init() end
            MYPANEL = PANEL
            vgui.Register("MyPanel", PANEL, "DPanel")
        "#;
    const VGUI_PANEL_READER: (&str, &str) = (
        "lua/vgui/panel_reader.lua",
        r#"
            local panel = MYPANEL
            panel:Init()
        "#,
    );

    fn reader_names_my_panel(ws: &VirtualWorkspace) -> bool {
        ws.semantic_digest()
            .iter()
            .any(|line| line.contains("panel_reader") && line.contains("MyPanel"))
    }

    /// Dropping the registration turns another file's view of the table back
    /// into the table, as in a build that never saw it.
    #[gtest]
    fn removing_a_vgui_registration_unclasses_the_table_elsewhere() {
        let warm = VirtualWorkspace::assert_warm_matches_cold(
            vgui_table_class_setup,
            &[(VGUI_PANEL_FILE, VGUI_PANEL_REGISTERED), VGUI_PANEL_READER],
            &[(VGUI_PANEL_FILE, VGUI_PANEL_UNREGISTERED)],
        );
        expect_false!(reader_names_my_panel(&warm));
    }

    /// Adding the registration classes another file's view of the table, as
    /// in a build that saw it from the start.
    #[gtest]
    fn adding_a_vgui_registration_classes_the_table_elsewhere() {
        let warm = VirtualWorkspace::assert_warm_matches_cold(
            vgui_table_class_setup,
            &[
                (VGUI_PANEL_FILE, VGUI_PANEL_UNREGISTERED),
                VGUI_PANEL_READER,
            ],
            &[(VGUI_PANEL_FILE, VGUI_PANEL_REGISTERED)],
        );
        expect_true!(reader_names_my_panel(&warm));
    }

    #[gtest]
    fn test_vgui_register_creates_panel_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/my_panel.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
            end

            function PANEL:Paint(w, h)
            end

            vgui.Register("MyPanel", PANEL, "DPanel")
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("MyPanel");

        let decl = db.get_type_index().get_type_decl(&class_id);
        assert!(decl.is_some(), "MyPanel class should be created");

        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();

        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("DPanel"))),
            "expected DPanel super type, got {super_types:?}"
        );
    }

    /// A library localised for speed, `local vgui = vgui`, registers panels as
    /// the global does.
    #[gtest]
    fn test_vgui_register_through_a_localised_library_creates_panel_class() {
        for alias in ["local vgui = vgui", "local vgui = _G.vgui"] {
            let mut ws = VirtualWorkspace::new();
            let mut emmyrc = Emmyrc::default();
            emmyrc.gmod.enabled = true;
            ws.update_emmyrc(emmyrc);
            ws.def_gmod_call_arg_builtins();

            let file_id = ws.def_file(
                "lua/vgui/localised_panel.lua",
                &format!(
                    r#"
                    {alias}

                    local PANEL = {{}}
                    function PANEL:Init()
                    end
                    vgui.Register("LocalisedPanel", PANEL, "DPanel")
                "#
                ),
            );

            let db = ws.get_db_mut();
            let class_id = LuaTypeDeclId::global("LocalisedPanel");
            let super_types: Vec<_> = db
                .get_type_index()
                .get_super_types_iter(&class_id)
                .map(|iter| iter.cloned().collect())
                .unwrap_or_default();
            assert!(
                super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("DPanel"))),
                "{alias}: expected DPanel super type, got {super_types:?}"
            );
            let panel_decl = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("expected decl tree")
                .get_decls()
                .values()
                .find(|decl| decl.get_name() == "PANEL" && decl.is_local())
                .map(|decl| decl.get_id())
                .expect("expected the PANEL local");
            let panel_type = db
                .get_type_index()
                .get_type_cache(&panel_decl.into())
                .map(|cache| cache.as_type().clone());
            assert_eq!(panel_type, Some(LuaType::Def(class_id)), "{alias}");
        }
    }

    #[gtest]
    fn test_vgui_register_multiple_panels_bind_nearest_panel_decl() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/multi_panel.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
            end

            vgui.Register("MyPanelOne", PANEL, "DFrame")

            local PANEL = {}

            function PANEL:Paint(w, h)
            end

            vgui.Register("MyPanelTwo", PANEL, "EditablePanel")
        "#,
        );

        let db = ws.get_db_mut();

        let first_class_id = LuaTypeDeclId::global("MyPanelOne");
        let second_class_id = LuaTypeDeclId::global("MyPanelTwo");

        assert!(
            db.get_type_index().get_type_decl(&first_class_id).is_some(),
            "MyPanelOne class should be created"
        );
        assert!(
            db.get_type_index()
                .get_type_decl(&second_class_id)
                .is_some(),
            "MyPanelTwo class should be created"
        );

        let first_supers: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&first_class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();
        assert!(
            first_supers.contains(&LuaType::Ref(LuaTypeDeclId::global("DFrame"))),
            "expected DFrame super type for MyPanelOne, got {first_supers:?}"
        );

        let second_supers: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&second_class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();
        assert!(
            second_supers.contains(&LuaType::Ref(LuaTypeDeclId::global("EditablePanel"))),
            "expected EditablePanel super type for MyPanelTwo, got {second_supers:?}"
        );

        let first_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(first_class_id.clone()))
            .expect("expected members on MyPanelOne");
        let first_member_names: Vec<_> = first_members
            .iter()
            .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
            .collect();

        assert!(
            first_member_names.contains(&"Init".to_string()),
            "expected Init on MyPanelOne, got {first_member_names:?}"
        );
        assert!(
            !first_member_names.contains(&"Paint".to_string()),
            "MyPanelOne should not inherit PANEL:Paint from second panel, got {first_member_names:?}"
        );

        let second_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(second_class_id.clone()))
            .expect("expected members on MyPanelTwo");
        let second_member_names: Vec<_> = second_members
            .iter()
            .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
            .collect();

        assert!(
            second_member_names.contains(&"Paint".to_string()),
            "expected Paint on MyPanelTwo, got {second_member_names:?}"
        );
        assert!(
            !second_member_names.contains(&"Init".to_string()),
            "MyPanelTwo should not inherit PANEL:Init from first panel, got {second_member_names:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_reassigned_local_panel_transfers_members_per_register() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/reassigned_panel.lua",
            r#"
            local PANEL = {}
            function PANEL:Init() end
            vgui.Register("PanelA", PANEL, "DFrame")

            PANEL = {}
            function PANEL:Paint(w, h) end
            vgui.Register("PanelB", PANEL, "EditablePanel")
        "#,
        );

        let db = ws.get_db_mut();
        let panel_a_id = LuaTypeDeclId::global("PanelA");
        let panel_b_id = LuaTypeDeclId::global("PanelB");

        let panel_a_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(panel_a_id.clone()))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();

        assert!(
            panel_a_members.contains(&"Init".to_string()),
            "expected Init on PanelA, got {panel_a_members:?}"
        );
        assert!(
            !panel_a_members.contains(&"Paint".to_string()),
            "PanelA should not inherit Paint from reassigned PANEL, got {panel_a_members:?}"
        );

        let panel_b_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(panel_b_id.clone()))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();

        assert!(
            panel_b_members.contains(&"Paint".to_string()),
            "expected Paint on PanelB, got {panel_b_members:?}"
        );
        assert!(
            !panel_b_members.contains(&"Init".to_string()),
            "PanelB should not inherit Init from first PANEL table, got {panel_b_members:?}"
        );
    }

    #[gtest]
    fn test_vgui_reassigned_panel_accessor_func_stays_in_own_region() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/reassigned_panel_accessors.lua",
            r#"
            local PANEL = {}
            AccessorFunc(PANEL, "m_a", "A")
            vgui.Register("PanelA", PANEL, "DPanel")

            PANEL = {}
            AccessorFunc(PANEL, "m_b", "B")
            vgui.Register("PanelB", PANEL, "DPanel")
        "#,
        );

        let db = ws.get_db_mut();
        let panel_a_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("PanelA")))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let panel_b_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("PanelB")))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();

        assert!(
            panel_a_members.contains(&"GetA".to_string())
                && panel_a_members.contains(&"SetA".to_string()),
            "PanelA should contain only A accessors, got {panel_a_members:?}"
        );
        assert!(
            !panel_a_members.contains(&"GetB".to_string())
                && !panel_a_members.contains(&"SetB".to_string()),
            "PanelA should not inherit B accessors, got {panel_a_members:?}"
        );

        assert!(
            panel_b_members.contains(&"GetB".to_string())
                && panel_b_members.contains(&"SetB".to_string()),
            "PanelB should contain only B accessors, got {panel_b_members:?}"
        );
        assert!(
            !panel_b_members.contains(&"GetA".to_string())
                && !panel_b_members.contains(&"SetA".to_string()),
            "PanelB should not inherit A accessors, got {panel_b_members:?}"
        );
    }

    #[gtest]
    fn test_vgui_accessor_func_with_annotation_is_visible_cross_file() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "annotations/global.lua",
            r#"
            ---@meta
            ---@accessorfunc 3
            ---@param tab table
            ---@param key any
            ---@param name string
            function _G.AccessorFunc(tab, key, name, force) end
        "#,
        );
        ws.def_file(
            "annotations/panel.lua",
            r#"
            ---@meta
            ---@class Panel
            Panel = Panel or {}
        "#,
        );

        ws.def_file(
            "library/terrortown/gamemode/vgui/coloredbox.lua",
            r#"
            local PANEL = {}
            AccessorFunc(PANEL, "m_bBorder", "Border")
            AccessorFunc(PANEL, "m_Color", "Color")

            function PANEL:Init()
                self:SetBorder(true)
                self:SetColor(Color(0, 255, 0, 255))
            end

            derma.DefineControl("ColoredBox", "", PANEL, "DPanel")
        "#,
        );

        let usage_file_id = ws.def_file(
            "gamemodes/terrortown/entities/entities/ttt_c4/cl_init.lua",
            r#"
            local box = vgui.Create("ColoredBox")
            box:SetColor(Color(50, 50, 50))
        "#,
        );

        let prefix_type = index_expr_prefix_type(&mut ws, usage_file_id, "box:SetColor");
        let mut base_type = &prefix_type;
        while let LuaType::Instance(instance) = base_type {
            base_type = instance.get_base();
        }
        assert_eq!(
            base_type,
            &LuaType::Ref(LuaTypeDeclId::global("ColoredBox"))
        );

        let colored_box_owner = LuaMemberOwner::Type(LuaTypeDeclId::global("ColoredBox"));
        let db = ws.analysis.compilation.get_db();
        let colored_box_members = db
            .get_member_index()
            .get_members(&colored_box_owner)
            .expect("expected members on ColoredBox");
        let member_names = colored_box_members
            .iter()
            .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
            .collect::<Vec<_>>();
        assert_that!(
            member_names,
            contains_each![
                "m_bBorder",
                "GetBorder",
                "SetBorder",
                "m_Color",
                "GetColor",
                "SetColor"
            ]
        );
        assert!(!member_names.iter().any(|name| name == "Getm_Color"));
        assert!(!member_names.iter().any(|name| name == "Setm_Color"));

        let set_color = colored_box_members
            .iter()
            .find(|member| {
                member
                    .get_key()
                    .get_name()
                    .is_some_and(|name| name == "SetColor")
            })
            .map(|member| member.get_id())
            .expect("expected AccessorFunc to synthesize ColoredBox:SetColor");
        assert_eq!(
            db.get_member_index().get_current_owner(&set_color),
            Some(&colored_box_owner)
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(usage_file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        assert_that!(
            diagnostics
                .iter()
                .filter(|diagnostic| diagnostic.code == undefined_method_code)
                .collect::<Vec<_>>(),
            is_empty()
        );
    }

    #[gtest]
    fn test_vgui_register_reassigned_local_panel_stress_three_panels() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/reassigned_panel_stress.lua",
            r#"
            local PANEL = {}
            function PANEL:Alpha() end
            vgui.Register("PA", PANEL, "Panel")

            PANEL = {}
            function PANEL:Beta() end
            vgui.Register("PB", PANEL, "DFrame")

            PANEL = {}
            function PANEL:Gamma() end
            vgui.Register("PC", PANEL, "EditablePanel")
        "#,
        );

        let db = ws.get_db_mut();
        let pa_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("PA")))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let pb_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("PB")))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let pc_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("PC")))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();

        assert!(
            pa_members.contains(&"Alpha".to_string()),
            "expected Alpha on PA, got {pa_members:?}"
        );
        assert!(
            !pa_members.contains(&"Beta".to_string()) && !pa_members.contains(&"Gamma".to_string()),
            "PA should only contain Alpha, got {pa_members:?}"
        );

        assert!(
            pb_members.contains(&"Beta".to_string()),
            "expected Beta on PB, got {pb_members:?}"
        );
        assert!(
            !pb_members.contains(&"Alpha".to_string())
                && !pb_members.contains(&"Gamma".to_string()),
            "PB should only contain Beta, got {pb_members:?}"
        );

        assert!(
            pc_members.contains(&"Gamma".to_string()),
            "expected Gamma on PC, got {pc_members:?}"
        );
        assert!(
            !pc_members.contains(&"Alpha".to_string()) && !pc_members.contains(&"Beta".to_string()),
            "PC should only contain Gamma, got {pc_members:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_panel_decl_inside_closed_do_block_does_not_leak_to_outer_register() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/panel_do_scope.lua",
            r#"
            do
                local PANEL = {}
                function PANEL:Init() end
                vgui.Register("InnerPanel", PANEL, "DFrame")
            end

            local PANEL = {}
            function PANEL:Paint(w, h) end
            vgui.Register("OuterPanel", PANEL, "EditablePanel")
        "#,
        );

        let db = ws.get_db_mut();
        let inner_class_id = LuaTypeDeclId::global("InnerPanel");
        let outer_class_id = LuaTypeDeclId::global("OuterPanel");

        assert!(
            db.get_type_index().get_type_decl(&inner_class_id).is_some(),
            "InnerPanel class should be created"
        );
        assert!(
            db.get_type_index().get_type_decl(&outer_class_id).is_some(),
            "OuterPanel class should be created"
        );

        let inner_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(inner_class_id.clone()))
            .expect("expected members on InnerPanel");
        let inner_member_names: Vec<_> = inner_members
            .iter()
            .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
            .collect();

        assert!(
            inner_member_names.contains(&"Init".to_string()),
            "expected Init on InnerPanel, got {inner_member_names:?}"
        );
        assert!(
            !inner_member_names.contains(&"Paint".to_string()),
            "InnerPanel should not inherit outer PANEL:Paint, got {inner_member_names:?}"
        );

        let outer_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(outer_class_id.clone()))
            .expect("expected members on OuterPanel");
        let outer_member_names: Vec<_> = outer_members
            .iter()
            .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
            .collect();

        assert!(
            outer_member_names.contains(&"Paint".to_string()),
            "expected Paint on OuterPanel, got {outer_member_names:?}"
        );
        assert!(
            !outer_member_names.contains(&"Init".to_string()),
            "OuterPanel should not inherit inner PANEL:Init, got {outer_member_names:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_outside_closed_do_block_ignores_inner_panel_decl() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/panel_orphan_scope.lua",
            r#"
            do
                local PANEL = {}
                function PANEL:Init() end
            end

            vgui.Register("OrphanPanel", PANEL, "DFrame")
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("OrphanPanel");

        assert!(
            db.get_type_index().get_type_decl(&class_id).is_some(),
            "OrphanPanel class should be created"
        );

        let member_names: Vec<_> = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(class_id))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();

        assert!(
            !member_names.contains(&"Init".to_string()),
            "OrphanPanel should not inherit members from out-of-scope PANEL, got {member_names:?}"
        );
    }

    #[gtest]
    fn test_vgui_registration_name_resolves_constant_table_field() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        let file_id = ws.def_file(
            "lua/vgui/constant_registration_name.lua",
            r#"
            ---@class DPanel
            ---@field Dock fun(self: DPanel, dock: integer)

            local TabHandler = {
                ControlName = "ConstantFieldPanel",
                DermaName = "ConstantFieldControl"
            }
            local PANEL = {}
            function PANEL:Init()
                self:Dock(1)
            end
            vgui.Register(TabHandler.ControlName, PANEL, "DPanel")

            local CONTROL = {}
            function CONTROL:Init()
                self:Dock(2)
            end
            derma.DefineControl(TabHandler.DermaName, "", CONTROL, "DPanel")

            local Mutable = {
                ControlName = "MutableFieldPanel"
            }
            Mutable.ControlName = get_runtime_name()
            vgui.Register(Mutable.ControlName, {}, "DPanel")

            local NonString = {
                ControlName = 42
            }
            vgui.Register(NonString.ControlName, {}, "DPanel")

            local Unresolved = {}
            vgui.Register(Unresolved.ControlName, {}, "DPanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        assert_that!(
            diagnostics
                .iter()
                .filter(|diagnostic| diagnostic.code == undefined_method_code)
                .collect::<Vec<_>>(),
            is_empty()
        );

        let type_index = ws.get_db_mut().get_type_index();
        assert!(
            type_index
                .get_type_decl(&LuaTypeDeclId::global("ConstantFieldPanel"))
                .is_some(),
            "constant table field should supply the VGUI registration name"
        );
        assert!(
            type_index
                .get_type_decl(&LuaTypeDeclId::global("ConstantFieldControl"))
                .is_some(),
            "constant table field should supply the Derma control name"
        );
        for unsupported_name in ["MutableFieldPanel", "42"] {
            assert!(
                type_index
                    .get_type_decl(&LuaTypeDeclId::global(unsupported_name))
                    .is_none(),
                "unsafe registration name {unsupported_name:?} should not be synthesized"
            );
        }
    }

    #[gtest]
    fn test_vgui_register_panel_local_name_resolves_to_correct_panel_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/panel_hover_type.lua",
            r#"
            local PANEL = {}
            vgui.Register("HoverPanelOne", PANEL, "DPanel")

            local PANEL = {}
            vgui.Register("HoverPanelTwo", PANEL, "EditablePanel")
        "#,
        );

        let first_class_id = LuaTypeDeclId::global("HoverPanelOne");
        let second_class_id = LuaTypeDeclId::global("HoverPanelTwo");

        {
            let db = ws.get_db_mut();
            let decl_tree = db
                .get_decl_index()
                .get_decl_tree(&file_id)
                .expect("expected decl tree");
            let mut panel_decl_ids = decl_tree
                .get_decls()
                .values()
                .filter(|decl| decl.get_name() == "PANEL" && decl.is_local())
                .map(|decl| (decl.get_position(), decl.get_id()))
                .collect::<Vec<_>>();
            panel_decl_ids.sort_by_key(|(position, _)| *position);

            assert_eq!(
                panel_decl_ids.len(),
                2,
                "expected two local PANEL declarations, got {panel_decl_ids:?}"
            );

            let first_panel_type = db
                .get_type_index()
                .get_type_cache(&panel_decl_ids[0].1.into())
                .expect("expected first PANEL type cache")
                .as_type()
                .clone();
            assert_eq!(first_panel_type, LuaType::Def(first_class_id.clone()));

            let second_panel_type = db
                .get_type_index()
                .get_type_cache(&panel_decl_ids[1].1.into())
                .expect("expected second PANEL type cache")
                .as_type()
                .clone();
            assert_eq!(second_panel_type, LuaType::Def(second_class_id.clone()));
        }

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let mut panel_local_types = semantic_model
            .get_root()
            .descendants::<LuaLocalName>()
            .filter_map(|local_name| {
                let token = local_name.get_name_token()?;
                if token.get_name_text() != "PANEL" {
                    return None;
                }

                let semantic_info =
                    semantic_model.get_semantic_info(token.syntax().clone().into())?;
                Some((token.get_position(), semantic_info.display_typ().clone()))
            })
            .collect::<Vec<_>>();
        panel_local_types.sort_by_key(|(position, _)| *position);

        assert_eq!(
            panel_local_types.len(),
            2,
            "expected semantic info for two local PANEL names, got {panel_local_types:?}"
        );
        assert_eq!(panel_local_types[0].1, LuaType::Def(first_class_id));
        assert_eq!(panel_local_types[1].1, LuaType::Def(second_class_id));
    }

    #[gtest]
    fn test_vgui_register_table_self_uses_base_panel_type_for_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "lua/vgui/register_table_panel.lua",
            r#"
            ---@class Panel
            ---@field SetTitle fun(self: Panel, title: string)
            ---@class DFrame: Panel

            vgui = {}

            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@param className string
            ---@param parent Panel?
            ---@return Panel
            function vgui.Create(className, parent) end

            local PANEL = {}

            function PANEL:Init()
                self:SetTitle("Title")
                self.child = vgui.Create("Panel", self)
            end

            local panelType = vgui.RegisterTable(PANEL, "DFrame")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_mismatch = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != param_type_mismatch
                    && diagnostic.code != undefined_field),
            "vgui.RegisterTable should infer PANEL self as a DFrame/Panel-compatible type, got {diagnostics:?}"
        );
    }

    /// Regression test for the **reassigned local** registration form:
    ///
    /// ```text
    /// local PANEL = { Init = function(self) ... end }
    /// PANEL = vgui.RegisterTable(PANEL, "DPanel")
    /// ```
    ///
    /// Before the fix, `find_latest_decl_write_before_position` returned the
    /// reassignment position (the second `PANEL =`), whose RHS is a `CallExpr`
    /// (`vgui.RegisterTable(...)`). `value_expr_as_table` could not unwrap a
    /// `CallExpr`, so the table literal at the original `local PANEL = {...}`
    /// declaration was never bound to the synthesized panel class. `self` then
    /// resolved to `Unknown`, `self.Field` to `FieldNotFound`, and the nil
    /// checker mapped that to `Nil` → false-positive `unchecked-nil-access`.
    ///
    /// This pattern is used by the shipped `cl_scoreboard.lua` and many addons.
    #[gtest]
    fn test_vgui_register_table_reassigned_local_binds_table_literal() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UncheckedNilAccess);
        ws.enable_check(DiagnosticCode::NeedCheckNil);

        let file_id = ws.def_file(
            "lua/vgui/register_table_reassigned.lua",
            r#"
            ---@class Panel
            ---@field Add fun(self: Panel, className: string): Panel
            ---@field Dock fun(self: Panel, dock: integer)
            ---@class DPanel: Panel

            vgui = {}

            ---@generic T : Panel
            ---@[call_arg("gmod.vgui_panel", "register_table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName? string
            ---@return T
            function vgui.RegisterTable(panelTable, baseName) end

            local PANEL = {
                Init = function(self)
                    self.Btn = self:Add("DButton")
                    self.Btn:Dock(1)
                end,
            }

            PANEL = vgui.RegisterTable(PANEL, "DPanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let unchecked_nil_access = Some(NumberOrString::String(
            DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
        ));
        let need_check_nil = Some(NumberOrString::String(
            DiagnosticCode::NeedCheckNil.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != unchecked_nil_access
                    && diagnostic.code != need_check_nil),
            "reassigned-local RegisterTable should bind the table literal so self resolves to the synthesized panel class; got false-positive nil diagnostics: {diagnostics:?}"
        );
    }

    /// The shipped `vgui.Register` signature: the call returns the table it
    /// registers.
    const VGUI_REGISTER_RETURNING_TABLE: (&str, &str) = (
        "lua/aaa_annotations/vgui.lua",
        r#"---@meta
---@class Panel
vgui = {}

---@generic T: Panel
---@[call_arg("gmod.vgui_panel", "define")]
---@param classname string Classname of the panel to register.
---@[call_arg("gmod.vgui_panel", "table")]
---@param panelTable T The table containing the panel information.
---@[call_arg("gmod.vgui_panel", "base")]
---@param baseName? string Classname of a panel to inherit functionality from.
---@return T # The given panel table from second argument.
function vgui.Register(classname, panelTable, baseName) end
"#,
    );

    /// A panel registered from an inline table, its methods defined on the
    /// local the call initialises (dermaflex's `Flex`).
    const INLINE_REGISTERED_PANEL: (&str, &str) = (
        "addons/flex/lua/autorun/client/cl_flex.lua",
        r#"local FLEX = vgui.Register("InlineFlex", { w = 0 }, "Panel")
function FLEX:Init() self.offsetX = 0 end
function FLEX:OnMousePressed() self.clickOffset = 5 end
function FLEX:Paint(w, h)
	local x = self.offsetX + 1
	local y = self.clickOffset + 1
end
"#,
    );

    /// The local an inline `vgui.Register` call initialises is the registered
    /// table, as a `local PANEL = {}` declaration is: a field its `Init`
    /// assigns through `self` is the class's, so another method reads it
    /// without a nil check.
    #[gtest]
    fn test_vgui_register_inline_table_fields_set_in_init_are_class_fields() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::NeedCheckNil);
        ws.def_file(
            VGUI_REGISTER_RETURNING_TABLE.0,
            VGUI_REGISTER_RETURNING_TABLE.1,
        );
        let file_id = ws.def_file(INLINE_REGISTERED_PANEL.0, INLINE_REGISTERED_PANEL.1);

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let need_check_nil = Some(NumberOrString::String(
            DiagnosticCode::NeedCheckNil.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != need_check_nil),
            "fields an inline-registered panel's Init assigns are class fields: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_inline_table_settles_in_any_order() {
        crate::compilation::test::schedule_order_test::test::assert_schedule_independent(&[
            (
                "lua/includes/glua_ls_gmod_call_arg_builtins.lua",
                crate::test_lib::GMOD_CALL_ARG_BUILTINS_FIXTURE,
            ),
            VGUI_REGISTER_RETURNING_TABLE,
            INLINE_REGISTERED_PANEL,
        ]);
    }

    #[gtest]
    fn test_vgui_register_table_unrelated_reassignment_does_not_bind_stale_initializer() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UncheckedNilAccess);
        ws.enable_check(DiagnosticCode::NeedCheckNil);

        let valid_file_id = ws.def_file(
            "lua/vgui/register_table_self_assign.lua",
            r#"
            ---@class Panel
            ---@field Add fun(self: Panel, className: string): Panel
            ---@field Dock fun(self: Panel, dock: integer)
            ---@class DPanel: Panel

            vgui = {}

            ---@generic T : Panel
            ---@[call_arg("gmod.vgui_panel", "register_table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName? string
            ---@return T
            function vgui.RegisterTable(panelTable, baseName) end

            local PANEL = {
                Init = function(self)
                    self.Btn = self:Add("DButton")
                    self.Btn:Dock(1)
                end,
            }

            PANEL = vgui.RegisterTable(PANEL, "DPanel")
            "#,
        );

        let valid_diagnostics = ws
            .analysis
            .diagnose_file(valid_file_id, CancellationToken::new())
            .unwrap_or_default();
        let nil_codes = [
            Some(NumberOrString::String(
                DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
            )),
            Some(NumberOrString::String(
                DiagnosticCode::NeedCheckNil.get_name().to_string(),
            )),
        ];
        assert!(
            valid_diagnostics
                .iter()
                .all(|d| !nil_codes.contains(&d.code)),
            "self-assignment RegisterTable should bind the table literal; got nil diagnostics: {valid_diagnostics:?}"
        );

        assert!(matches!(
            index_expr_prefix_type(&mut ws, valid_file_id, "self:Add"),
            LuaType::Def(_)
        ));
        let unrelated_file_id = ws.def_file(
            "lua/vgui/register_table_unrelated_reassign.lua",
            r#"
            local function MakePanel() return {} end

            local PANEL2 = {
                Init = function(self)
                    self.Btn2 = self:Add("DButton")
                    self.Btn2:Dock(1)
                end,
            }

            PANEL2 = MakePanel()

            vgui.RegisterTable(PANEL2, "DPanel")
            "#,
        );

        assert_eq!(
            index_expr_prefix_type(&mut ws, unrelated_file_id, "self:Add"),
            LuaType::Unknown,
        );
        assert!(matches!(
            local_assignment_value_type(&mut ws, unrelated_file_id, "PANEL2"),
            LuaType::TableConst(_)
        ));
        assert!(
            ws.analysis
                .diagnose_file(unrelated_file_id, CancellationToken::new())
                .unwrap_or_default()
                .iter()
                .all(|diagnostic| !nil_codes.contains(&diagnostic.code)),
            "an unknown receiver does not prove nil"
        );
    }

    /// Regression test for `vgui.CreateFromTable` using the `register_table`
    /// call_arg kind, which caused the analyzer to synthesize a SECOND panel
    /// class at every `CreateFromTable(panelVar, ...)` call site. This second
    /// synthesis overwrote the original `RegisterTable` binding, producing
    /// false-positive `undefined-field` / `unchecked-nil-access` on the original
    /// panel's `self.Field` accesses.
    ///
    /// The pattern that triggered this (from `cl_scoreboard.lua`):
    ///
    /// ```text
    /// local PANEL_A = { Init = function(self) self.Btn = self:Add("DButton") end }
    /// PANEL_A = vgui.RegisterTable(PANEL_A, "DPanel")
    ///
    /// local PANEL_B = {
    ///     Think = function(self)
    ///         vgui.CreateFromTable(PANEL_A, ...)  -- triggered re-registration
    ///     end,
    /// }
    /// ```
    #[gtest]
    fn test_vgui_create_from_table_does_not_re_register_panel_table() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UncheckedNilAccess);
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "lua/vgui/create_from_table_no_reregister.lua",
            r#"
            ---@class Panel
            ---@field Add fun(self: Panel, className: string): Panel
            ---@field Dock fun(self: Panel, dock: integer)
            ---@class DPanel: Panel

            vgui = {}

            ---@generic T : Panel
            ---@[call_arg("gmod.vgui_panel", "register_table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName? string
            ---@return T
            function vgui.RegisterTable(panelTable, baseName) end

            ---@generic T : table
            ---@[call_arg("gmod.vgui_panel", "register_table")]
            ---@param metatable T
            ---@param parent? Panel
            ---@return Panel
            function vgui.CreateFromTable(metatable, parent) end

            local PANEL_A = {
                Init = function(self)
                    self.Btn = self:Add("DButton")
                    self.Btn:Dock(1)
                end,
            }

            PANEL_A = vgui.RegisterTable(PANEL_A, "DPanel")

            local PANEL_B = {
                Think = function(self)
                    local inst = vgui.CreateFromTable(PANEL_A)
                    inst:Dock(1)
                end,
            }

            PANEL_B = vgui.RegisterTable(PANEL_B, "DPanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let unchecked_nil_access = Some(NumberOrString::String(
            DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
        ));
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != unchecked_nil_access
                    && diagnostic.code != undefined_field),
            "vgui.CreateFromTable should not re-register PANEL_A; got false-positive diagnostics: {diagnostics:?}"
        );
    }

    /// Regression for Oracle Blocker 3: `CreateFromTable` appearing BEFORE
    /// `RegisterTable` for the same table must NOT prevent the real
    /// `RegisterTable` from synthesizing the panel class. Only actual
    /// `RegisterTable` calls should populate the dedup set.
    #[gtest]
    fn test_vgui_create_from_table_before_register_table_does_not_block_registration() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UncheckedNilAccess);
        ws.enable_check(DiagnosticCode::NeedCheckNil);
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "lua/vgui/create_before_register.lua",
            r#"
            ---@class Panel
            ---@field Add fun(self: Panel, className: string): Panel
            ---@field Dock fun(self: Panel, dock: integer)
            ---@class DPanel: Panel

            vgui = {}

            ---@generic T : Panel
            ---@[call_arg("gmod.vgui_panel", "register_table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName? string
            ---@return T
            function vgui.RegisterTable(panelTable, baseName) end

            ---@[call_arg("gmod.vgui_panel", "register_table")]
            ---@param panelTable Panel
            ---@param parent? Panel
            ---@return Panel
            function vgui.CreateFromTable(panelTable, parent) end

            local PANEL = {
                Init = function(self)
                    self.Btn = self:Add("DButton")
                    self.Btn:Dock(1)
                end,
            }

            -- CreateFromTable appears BEFORE RegisterTable.
            -- The CreateFromTable call should NOT insert the decl_id into
            -- the dedup set, so the later RegisterTable can still synthesize
            -- the panel class.
            vgui.CreateFromTable(PANEL)
            PANEL = vgui.RegisterTable(PANEL, "DPanel")
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let nil_codes = [
            Some(NumberOrString::String(
                DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
            )),
            Some(NumberOrString::String(
                DiagnosticCode::NeedCheckNil.get_name().to_string(),
            )),
            Some(NumberOrString::String(
                DiagnosticCode::UndefinedField.get_name().to_string(),
            )),
        ];
        let has_nil_diag = diagnostics.iter().any(|d| nil_codes.contains(&d.code));
        assert!(
            !has_nil_diag,
            "CreateFromTable before RegisterTable should NOT block the real registration; got false-positive diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_table_reused_local_panel_registers_later_region() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/register_table_reused_local.lua",
            r#"
            local PANEL = {}
            function PANEL:Alpha() end
            PANEL = vgui.RegisterTable(PANEL, "DFrame")

            PANEL = {}
            function PANEL:Beta() end
            PANEL = vgui.RegisterTable(PANEL, "EditablePanel")
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let mut resolved_classes: Vec<_> = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter_map(|name_expr| {
                let token = name_expr.get_name_token()?;
                if token.get_name_text() != "PANEL" {
                    return None;
                }
                let info = semantic_model.get_semantic_info(token.syntax().clone().into())?;
                match info.display_typ() {
                    LuaType::Def(id) => {
                        Some((name_expr.get_position(), id.get_simple_name().to_string()))
                    }
                    _ => None,
                }
            })
            .collect();
        resolved_classes.sort_by_key(|(position, _)| *position);

        let class_names: std::collections::HashSet<&str> = resolved_classes
            .iter()
            .map(|(_, name)| name.as_str())
            .collect();

        assert!(
            class_names.len() >= 2,
            "expected reused local PANEL regions to resolve to distinct RegisterTable classes, got {resolved_classes:?}"
        );
    }

    #[gtest]
    fn test_vgui_create_from_table_uses_panel_base_field_for_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "lua/menu/create_from_table_panel.lua",
            r#"
            ---@class Panel
            ---@field SetTitle fun(self: Panel, title: string)
            ---@class DFrame: Panel

            vgui = {}

            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@param className string
            ---@param parent Panel?
            ---@return Panel
            function vgui.Create(className, parent) end

            local PANEL = {}
            PANEL.Base = "DFrame"

            function PANEL:Init()
                self:SetTitle("Title")
                self.child = vgui.Create("Panel", self)
            end

            vgui.CreateFromTable(PANEL)
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_mismatch = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != param_type_mismatch
                    && diagnostic.code != undefined_field),
            "vgui.CreateFromTable should infer PANEL self from PANEL.Base, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_create_from_table_resolves_base_field_from_enclosing_scope() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_file(
            "annotations/panel.lua",
            r#"
            ---@meta
            ---@class Panel
            Panel = Panel or {}

            function Panel:Remove() end
        "#,
        );
        ws.def_file(
            "annotations/editablepanel.lua",
            r#"
            ---@meta

            ---@class (partial) EditablePanel: Panel
            local EditablePanel = {}
        "#,
        );
        ws.def_file(
            "annotations/dframe.lua",
            r#"
            ---@meta

            ---@class DFrame: EditablePanel
            local DFrame = {}

            ---@param title string
            function DFrame:SetTitle(title) end
        "#,
        );
        ws.def_file(
            "annotations/html.lua",
            r#"
            ---@meta

            ---@class (partial) HTML: Panel
            HTML = {}
        "#,
        );

        let file_id = ws.def_file(
            "lua/menu/create_from_table_generic_create_parent.lua",
            r#"

            vgui = {}

            ---@generic T: Panel
            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@param classname `T`
            ---@param parent Panel?
            ---@return (instance) T
            function vgui.Create(classname, parent) end

            ---@type DFrame
            local frame
            frame:SetTitle("Title")

            local PANEL_Browser = {}
            PANEL_Browser.Base = "DFrame"

            function PANEL_Browser:Init()
                self.HTML = vgui.Create("HTML", self)
                self:SetTitle("Title")
            end

            function OpenBrowser()
                vgui.CreateFromTable(PANEL_Browser)
            end

            local PANEL = {}
            PANEL.Base = "DFrame"

            function PANEL:Init()
                self.Label = vgui.Create("HTML", self)
                self:Remove()
            end

            function OpenPanel()
                vgui.CreateFromTable(PANEL)
            end
        "#,
        );

        {
            let db = ws.get_db_mut();
            let metadata = db
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .expect("expected gmod metadata for CreateFromTable test file");
            assert_eq!(
                metadata.vgui_register_table_calls.len(),
                2,
                "expected two CreateFromTable calls"
            );
            for call in &metadata.vgui_register_table_calls {
                let base_source = call
                    .vgui_panel_base_arg_source(None)
                    .expect("CreateFromTable metadata should use PANEL.Base as base source");
                assert!(
                    matches!(
                        call.value_for_arg_source(&base_source),
                        Some(GmodClassCallLiteral::String(name)) if name == "DFrame"
                    ),
                    "CreateFromTable should extract DFrame from PANEL.Base, got call metadata {call:?}"
                );
            }
        }

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_mismatch = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != param_type_mismatch
                    && diagnostic.code != undefined_field),
            "vgui.CreateFromTable should infer self as Panel-compatible for vgui.Create parent, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_focus_register_file_defaults_loaded_panel_base_to_panel() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        ws.def_file(
            "annotations/panel.lua",
            r#"
            ---@meta
            ---@class Panel
            local Panel = {}

            function Panel:Remove() end
        "#,
        );
        ws.def_file(
            "annotations/dpanel.lua",
            r#"
            ---@meta
            ---@class DPanel: Panel
            local DPanel = {}

            function DPanel:OnlyDPanelMethod() end
        "#,
        );

        let file_id = ws.def_file(
            "lua/menu/mount/vgui/workshop.lua",
            r#"
            function PANEL:Init()
                self:Remove()
                self:OnlyDPanelMethod()
            end
        "#,
        );
        ws.def_file(
            "lua/menu/mount/mount.lua",
            r#"
            vgui = vgui or {}

            ---@[call_arg("gmod.load", "include")]
            ---@[call_arg("gmod.vgui_panel", "register_file")]
            ---@param file string
            function vgui.RegisterFile(file) end

            vgui.RegisterFile("vgui/workshop.lua")
        "#,
        );

        let self_type = index_expr_prefix_type(&mut ws, file_id, "self:Remove");
        let expected_base = LuaType::Ref(LuaTypeDeclId::global("Panel"));
        assert!(
            ws.check_type(&self_type, &expected_base),
            "vgui.RegisterFile without PANEL.Base should use Panel, got {}",
            ws.humanize_type_detailed(self_type.clone())
        );

        let undefined_methods = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedMethod.get_name().to_string(),
                    ))
            })
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert_eq!(undefined_methods, ["Undefined method `OnlyDPanelMethod`. "]);
    }

    #[gtest]
    fn vgui_register_file_return_preserves_loaded_panel_methods_for_create_from_table() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        ws.def_file(
            "annotations/panel.lua",
            r#"
            ---@meta
            ---@class Panel
            local Panel = {}
        "#,
        );
        ws.def_file(
            "gamemodes/sandbox/gamemode/spawnmenu/creationmenu/content/contentsearch.lua",
            r#"
            PANEL.Base = "Panel"

            function PANEL:SetSearchType(stype, hook_name) end
        "#,
        );
        let file_id = ws.def_file(
            "gamemodes/sandbox/gamemode/spawnmenu/creationmenu/content/contentsidebar.lua",
            r#"
            ---@generic T: table
            ---@[call_arg("gmod.load", "include")]
            ---@[call_arg("gmod.vgui_panel", "register_file")]
            ---@param file string
            ---@return T
            function vgui.RegisterFile(file) end

            local pnlSearch = vgui.RegisterFile("contentsearch.lua")
            local PANEL = {}

            function PANEL:EnableSearch(stype, hook_name)
                self.Search = vgui.CreateFromTable(pnlSearch, self)
                self.Search:SetSearchType(stype, hook_name or "PopulateContent")
            end

            vgui.Register("ContentSidebar", PANEL, "Panel")
        "#,
        );

        let undefined_methods = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedMethod.get_name().to_string(),
                    ))
            })
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert!(
            undefined_methods.is_empty(),
            "RegisterFile panel methods should survive CreateFromTable, got {undefined_methods:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_file_uses_loaded_panel_base_field_for_methods() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_file(
            "annotations/panel.lua",
            r#"
            ---@meta
            ---@class Panel
            local Panel = {}

            function Panel:Remove() end
        "#,
        );
        ws.def_file(
            "annotations/dpanel.lua",
            r#"
            ---@meta

            ---@class DPanel: Panel
            local DPanel = {}

            ---@return Panel
            function DPanel:Add(class_name) end

            ---@param width number
            ---@param height number
            function DPanel:SetSize(width, height) end
        "#,
        );
        ws.def_file(
            "annotations/accessor_func.lua",
            r#"
            ---@meta
            ---@param tab table
            ---@param varName string
            ---@param name string
            ---@accessorfunc 2
            function AccessorFunc(tab, varName, name, force) end
            FORCE_BOOL = 1
        "#,
        );

        let file_id = ws.def_file(
            "lua/menu/mount/vgui/workshop.lua",
            r#"
            PANEL.Base = "DPanel"
            AccessorFunc(PANEL, "m_bDrawProgress", "DrawProgress", FORCE_BOOL)

            function PANEL:Init()
                self:Add("DLabel")
                self:SetDrawProgress(false)
                self:SetSize(500, 80)
            end
        "#,
        );
        let source_id = ws.def_file(
            "lua/menu/mount/mount.lua",
            r#"
            vgui = vgui or {}

            ---@[call_arg("gmod.load", "include")]
            ---@[call_arg("gmod.vgui_panel", "register_file")]
            ---@param file string
            function vgui.RegisterFile(file) end

            vgui.RegisterFile("vgui/workshop.lua")
        "#,
        );

        let db = ws.get_db_mut();
        let metadata = db
            .get_gmod_class_metadata_index()
            .get_file_metadata(&source_id)
            .expect("expected RegisterFile caller metadata");
        assert_eq!(
            metadata.vgui_register_file_calls.len(),
            1,
            "vgui.RegisterFile annotation should be collected as VGUI register-file metadata"
        );

        let self_type = index_expr_prefix_type(&mut ws, file_id, "self:Add");
        let expected_base = LuaType::Ref(LuaTypeDeclId::global("DPanel"));
        assert!(
            ws.check_type(&self_type, &expected_base),
            "vgui.RegisterFile should infer loaded PANEL self as DPanel-compatible from PANEL.Base, got {}",
            ws.humanize_type_detailed(self_type.clone())
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != undefined_field),
            "vgui.RegisterFile should infer loaded PANEL self from PANEL.Base, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_file_annotation_loads_nested_panel_base_for_methods() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_file(
            "annotations/panel.lua",
            r#"
            ---@meta
            ---@class Panel
            Panel = Panel or {}

            ---@generic T : Panel
            ---@param className `T`
            ---@return (instance) T
            function Panel:Add(class_name) end
        "#,
        );
        ws.def_file(
            "annotations/derma.lua",
            r#"
            ---@meta
            derma = {}

            ---@[call_arg("gmod.vgui_panel", "define_control")]
            ---@param name string
            ---@param description string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param tab table
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param base string
            function derma.DefineControl(name, description, tab, base) end
        "#,
        );
        ws.def_file(
            "annotations/vgui.lua",
            r#"
            ---@meta
            vgui = {}

            ---@[call_arg("gmod.load", "include")]
            ---@[call_arg("gmod.vgui_panel", "register_file")]
            ---@param file string
            function vgui.RegisterFile(file) end
        "#,
        );
        ws.def_file(
            "lua/vgui/dpanel.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
            end

            derma.DefineControl("DPanel", "", PANEL, "Panel")
        "#,
        );

        let file_id = ws.def_file(
            "lua/menu/mount/vgui/workshop.lua",
            r#"
            PANEL.Base = "DPanel"

            function PANEL:Init()
                self:Add("DLabel")
            end
        "#,
        );
        ws.def_file(
            "lua/menu/mount/mount.lua",
            r#"
            local pnlWorkshop = vgui.RegisterFile("vgui/workshop.lua")
        "#,
        );

        let self_type = index_expr_prefix_type(&mut ws, file_id, "self:Add");
        let expected_base = LuaType::Ref(LuaTypeDeclId::global("DPanel"));
        assert!(
            ws.check_type(&self_type, &expected_base),
            "vgui.RegisterFile should infer nested loaded PANEL self as DPanel-compatible from PANEL.Base, got {}",
            ws.humanize_type_detailed(self_type.clone())
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != undefined_field),
            "vgui.RegisterFile should infer nested loaded PANEL self from PANEL.Base, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_create_from_table_ignores_stale_base_after_dynamic_table_overwrite() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        let file_id = ws.def_file(
            "lua/menu/create_from_table_dynamic_overwrite.lua",
            r#"
            ---@class Panel
            ---@class DFrame: Panel
            ---@field SetTitle fun(self: DFrame, title: string)

            local function make_panel()
                return {}
            end

            local PANEL = { Base = "DFrame" }
            PANEL = make_panel()

            function PANEL:Init()
                self:SetTitle("Title")
            end

            vgui.CreateFromTable(PANEL)
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == undefined_method),
            "vgui.CreateFromTable must not infer stale Base after dynamic table overwrite, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_create_from_table_ignores_stale_base_after_table_overwrite_without_base() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        let file_id = ws.def_file(
            "lua/menu/create_from_table_table_overwrite.lua",
            r#"
            ---@class Panel
            ---@class DFrame: Panel
            ---@field SetTitle fun(self: DFrame, title: string)

            local PANEL = { Base = "DFrame" }
            PANEL = {}

            function PANEL:Init()
                self:SetTitle("Title")
            end

            vgui.CreateFromTable(PANEL)
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == undefined_method),
            "vgui.CreateFromTable must not infer stale Base after table overwrite without Base, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_create_from_table_ignores_prior_base_assignment_for_shadowed_local() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        let file_id = ws.def_file(
            "lua/menu/create_from_table_shadowed_local.lua",
            r#"
            ---@class Panel
            ---@class DFrame: Panel
            ---@field SetTitle fun(self: DFrame, title: string)

            local PANEL = {}
            PANEL.Base = "DFrame"

            local PANEL = {}
            function PANEL:Init()
                self:SetTitle("Title")
            end

            vgui.CreateFromTable(PANEL)
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == undefined_method),
            "vgui.CreateFromTable must not use Base from a shadowed local PANEL, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_create_from_table_missing_multi_assign_rhs_does_not_reuse_previous_rhs() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        let file_id = ws.def_file(
            "lua/menu/create_from_table_missing_multi_assign_rhs.lua",
            r#"
            ---@class Panel
            ---@class DFrame: Panel
            ---@field SetTitle fun(self: DFrame, title: string)

            local PANEL = {}
            local other
            other, PANEL.Base = "DFrame"

            function PANEL:Init()
                self:SetTitle("Title")
            end

            vgui.CreateFromTable(PANEL)
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == undefined_method),
            "vgui.CreateFromTable must not reuse the previous RHS for a missing multi-assign value, got {diagnostics:?}"
        );
    }

    /// Lua evaluates all right-hand expressions before assigning any left-hand
    /// variable. Registration therefore receives the original table while the
    /// replacement value is assigned to `PANEL`.
    #[gtest]
    fn test_vgui_register_table_multi_assign_registers_original_table() {
        for assignment in [
            "PANEL, OTHER = MakePanel(), vgui.RegisterTable(PANEL, \"DPanel\")",
            "PANEL, OTHER = {}, vgui.RegisterTable(PANEL, \"DPanel\")",
            "OTHER, PANEL = vgui.RegisterTable(PANEL, \"DPanel\"), MakePanel()",
        ] {
            let mut ws = VirtualWorkspace::new();
            let mut emmyrc = Emmyrc::default();
            emmyrc.gmod.enabled = true;
            emmyrc.gmod.infer_dynamic_fields = false;
            ws.update_emmyrc(emmyrc);
            ws.def_gmod_call_arg_builtins();
            ws.enable_check(DiagnosticCode::UncheckedNilAccess);
            ws.enable_check(DiagnosticCode::NeedCheckNil);

            let file_id = ws.def_file(
                "lua/vgui/register_table_multi_assign.lua",
                r#"
            ---@class Panel
            ---@field Add fun(self: Panel, className: string): Panel
            ---@field Dock fun(self: Panel, dock: integer)
            ---@class DPanel: Panel

            vgui = {}

            ---@generic T : Panel
            ---@[call_arg("gmod.vgui_panel", "register_table")]
            ---@param panelTable T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param baseName? string
            ---@return T
            function vgui.RegisterTable(panelTable, baseName) end

            local function MakePanel() return {} end

            local PANEL = {
                Init = function(self)
                    self.Btn = self:Add("DButton")
                    self.Btn:Dock(1)
                end,
            }

            local OTHER
            ASSIGNMENT
            local replacement = PANEL
            local registered = OTHER
            "#
                .replace("ASSIGNMENT", assignment)
                .as_str(),
            );

            let diagnostics = ws
                .analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default();
            let nil_codes = [
                Some(NumberOrString::String(
                    DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
                )),
                Some(NumberOrString::String(
                    DiagnosticCode::NeedCheckNil.get_name().to_string(),
                )),
            ];
            let LuaType::Def(original_class) =
                local_assignment_value_type(&mut ws, file_id, "PANEL")
            else {
                panic!("original table must be registered: {assignment}");
            };
            for typ in [
                index_expr_prefix_type(&mut ws, file_id, "self:Add"),
                local_name_type(&mut ws, file_id, "registered"),
            ] {
                let (LuaType::Def(class) | LuaType::Ref(class)) = typ else {
                    panic!("expected registered panel type, got {typ:?}: {assignment}");
                };
                assert_eq!(class, original_class, "{assignment}");
            }
            let replacement_type = local_name_type(&mut ws, file_id, "replacement");
            assert!(
                matches!(
                    replacement_type,
                    LuaType::TableConst(_) | LuaType::Instance(_)
                ),
                "replacement {replacement_type:?}: {assignment}"
            );
            assert_eq!(
                replacement_type,
                assign_value_type(&mut ws, file_id, "PANEL"),
                "{assignment}"
            );
            assert!(
                diagnostics.iter().all(|d| !nil_codes.contains(&d.code)),
                "registered original table should retain panel methods: {diagnostics:?}"
            );
        }
    }

    /// Regression: PANEL reassignment (`PANEL = {}`) should create distinct classes
    /// per region. Today all PANEL references bind to a single class, so the set of
    /// resolved class names contains only one entry instead of three.
    #[gtest]
    fn test_vgui_reassigned_panel_name_expr_resolves_per_region() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/reassigned_panel_regions.lua",
            r#"
            local PANEL = {}
            function PANEL:Init() end
            vgui.Register("ReFrame", PANEL, "DFrame")

            PANEL = {}
            function PANEL:Paint() end
            vgui.Register("ReButton", PANEL, "DButton")

            PANEL = {}
            function PANEL:Layout() end
            derma.DefineControl("ReTree", "", PANEL, "DTree")
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let mut resolved_classes: Vec<_> = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter_map(|name_expr| {
                let token = name_expr.get_name_token()?;
                if token.get_name_text() != "PANEL" {
                    return None;
                }
                let info = semantic_model.get_semantic_info(token.syntax().clone().into())?;
                match info.display_typ() {
                    LuaType::Def(id) => {
                        Some((name_expr.get_position(), id.get_simple_name().to_string()))
                    }
                    _ => None,
                }
            })
            .collect();
        resolved_classes.sort_by_key(|(pos, _)| *pos);

        let class_names: std::collections::HashSet<&str> =
            resolved_classes.iter().map(|(_, n)| n.as_str()).collect();

        assert!(
            class_names.contains("ReFrame"),
            "expected PANEL references to include ReFrame, got {class_names:?}"
        );
        assert!(
            class_names.contains("ReButton"),
            "expected PANEL references to include ReButton, got {class_names:?}"
        );
        assert!(
            class_names.contains("ReTree"),
            "expected PANEL references to include ReTree, got {class_names:?}"
        );
    }

    /// Regression: the `local PANEL = {}` declaration should resolve to the FIRST
    /// region's class ("ReFrame"), not a later region. Today it resolves to the
    /// wrong (usually last) class.
    #[gtest]
    fn test_vgui_reassigned_panel_decl_token_first_region_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/reassigned_panel_decl_type.lua",
            r#"
            local PANEL = {}
            function PANEL:Init() end
            vgui.Register("ReFrame", PANEL, "DFrame")

            PANEL = {}
            function PANEL:Paint() end
            vgui.Register("ReButton", PANEL, "DButton")

            PANEL = {}
            function PANEL:Layout() end
            derma.DefineControl("ReTree", "", PANEL, "DTree")
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let local_panel = semantic_model
            .get_root()
            .descendants::<LuaLocalName>()
            .find(|local_name| {
                local_name
                    .get_name_token()
                    .is_some_and(|t| t.get_name_text() == "PANEL")
            })
            .expect("expected one local PANEL declaration");

        let token = local_panel.get_name_token().expect("expected PANEL token");
        let semantic_info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info for local PANEL");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("ReFrame")),
            "local PANEL should resolve to first region class ReFrame"
        );
    }

    /// Regression: `self:ReloadTree()` inside the FIRST PANEL region should not
    /// produce a false undefined-field diagnostic. Under the bug, all PANEL
    /// references collapse to the LAST registered class ("BrowserPanel"), so
    /// `self` in the early region resolves to BrowserPanel which lacks
    /// ReloadTree → false positive. After the fix, each region resolves to its
    /// own class: self in TreePanel's region finds ReloadTree → no diagnostic.
    #[gtest]
    fn test_vgui_reassigned_panel_self_method_no_undefined_field() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "lua/vgui/reassigned_panel_self_method.lua",
            r#"
            local PANEL = {}
            function PANEL:ReloadTree() end
            function PANEL:Refresh()
                self:ReloadTree()
            end
            vgui.Register("TreePanel", PANEL, "DTree")

            PANEL = {}
            function PANEL:Paint() end
            vgui.Register("BrowserPanel", PANEL, "DPanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "self:ReloadTree() in TreePanel region should not trigger undefined-field, got {diagnostics:?}"
        );
    }

    /// Negative control: calling a method that exists on NO region should still
    /// produce an undefined-method diagnostic. Guards against an over-broad fix
    /// that suppresses all field checks on reassigned PANEL.
    #[gtest]
    fn test_vgui_reassigned_panel_wrong_method_still_flags_undefined_method() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        let file_id = ws.def_file(
            "lua/vgui/reassigned_panel_wrong_method.lua",
            r#"
            local PANEL = {}
            function PANEL:Init() end
            vgui.Register("AlphaPanel", PANEL, "DFrame")

            PANEL = {}
            function PANEL:Refresh()
                self:DoesNotExistAnywhere()
            end
            vgui.Register("BetaPanel", PANEL, "DPanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .any(|diag| diag.code == undefined_method_code),
            "self:DoesNotExistAnywhere() should produce an undefined-method diagnostic, got {diagnostics:?}"
        );
    }

    #[gtest]
    fn created_panels_keep_fields_on_their_own_instance() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def("---@class Panel\nPanel = {}");
        shared_panel_workspace(&mut ws);
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.def_file(
            "lua/autorun/client/other.lua",
            r#"
            ---@class ui_Row: Panel
            ---@field label string
            local Row = {}
            function MakePanel(name)
                return vgui.Create("ui_" .. name)
            end
            local other = vgui.Create("Panel")
            other.foreign = 1
            "#,
        );
        let file = ws.def_file(
            "lua/autorun/client/panels.lua",
            r#"
            local parent = vgui.Create("Panel")
            local child = parent:Add("Panel")
            local alias = child
            alias.owned = 1
            local ok = child.owned
            local missing = parent.owned
            local alsoMissing = child.foreign
            local first = MakePanel("Row")
            local second = MakePanel("Row")
            first.extra = first.label
            local inherited = second.label
            local separate = second.extra
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file, CancellationToken::new())
            .unwrap();
        let mut lines = diagnostics
            .iter()
            .filter(|d| {
                d.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedField.get_name().into(),
                    ))
            })
            .map(|d| d.range.start.line)
            .collect::<Vec<_>>();
        lines.sort_unstable();
        assert_eq!(lines, [6, 7, 12], "{diagnostics:?}");
    }

    #[gtest]
    fn test_vgui_panel_self_dynamic_field_no_undefined_field_diagnostic() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "lua/vgui/self_field_panel.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
                self.buttons = {}
                local _ = self.buttons
            end

            vgui.Register("SelfFieldPanel", PANEL, "EditablePanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_panel_dynamic_field_method_call_no_undefined_field_diagnostic() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def(
            r#"
            ---@class Panel
            local Panel = {}

            ---@param name string
            ---@return Panel
            function Panel:Add(name)
            end

            ---@param dir number
            function Panel:Dock(dir)
            end

            ---@class EditablePanel : Panel
            "#,
        );

        let file_id = ws.def_file(
            "lua/vgui/test_dynamic_field_panel.lua",
            r#"
            local TOP = 1
            local PANEL = {}

            function PANEL:Init()
                self.buttons = self:Add("Panel")
                self.buttons:Dock(TOP)
            end

            vgui.Register("TestDynamicFieldPanel", PANEL, "EditablePanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_panel_cross_method_dynamic_field_no_undefined_field_diagnostic() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def(
            r#"
            ---@class EditablePanel
            "#,
        );

        let file_id = ws.def_file(
            "lua/vgui/cross_method_panel.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
                self.header = {}
            end

            function PANEL:PerformLayout()
                local _ = self.header
            end

            vgui.Register("CrossMethodPanel", PANEL, "EditablePanel")
        "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_panel_baseclass_calls_no_false_positive_diagnostics() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.enable_check(DiagnosticCode::NeedCheckNil);
        ws.enable_check(DiagnosticCode::MissingParameter);

        ws.def(
            r#"
            ---@class DProgress
            local DProgress = {}

            function DProgress:Init()
            end

            ---@param width number
            ---@param height number
            function DProgress:PerformLayout(width, height)
            end
            "#,
        );

        let file_id = ws.def_file(
            "lua/vgui/baseclass_panel.lua",
            r#"
            local PROGRESS = {}

            function PROGRESS:Init()
                self.BaseClass.Init(self)
            end

            function PROGRESS:PerformLayout(width, height)
                self.BaseClass.PerformLayout(self, width, height)
            end

            vgui.Register("BaseClassProgress", PROGRESS, "DProgress")
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let false_positive_codes = [
            DiagnosticCode::UndefinedField,
            DiagnosticCode::NeedCheckNil,
            DiagnosticCode::MissingParameter,
        ]
        .map(|code| Some(NumberOrString::String(code.get_name().to_string())));

        assert!(
            diagnostics
                .iter()
                .all(|diag| !false_positive_codes.contains(&diag.code)),
            "unexpected BaseClass diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_vgui_register_not_captured_when_gmod_disabled() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = false;
        ws.update_emmyrc(emmyrc);

        ws.def_file(
            "lua/vgui/disabled_panel.lua",
            r#"
            local PANEL = {}
            vgui.Register("DisabledPanel", PANEL, "DPanel")
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("DisabledPanel");
        let decl = db.get_type_index().get_type_decl(&class_id);
        assert!(
            decl.is_none(),
            "Panel class should not be created when gmod disabled"
        );
    }

    #[gtest]
    fn test_network_var_two_arg_form_synthesizes_get_set() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/two_arg_nw/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:NetworkVar("String", "Label")
                self:NetworkVar("Bool", "Active")
            end
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("two_arg_nw");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on two_arg_nw class");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetLabel".to_string()),
            "missing GetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetLabel".to_string()),
            "missing SetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetActive".to_string()),
            "missing GetActive in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetActive".to_string()),
            "missing SetActive in {member_names:?}"
        );
    }

    #[gtest]
    fn test_network_var_element_collected_and_synthesized() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/entities/nve_entity/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:NetworkVarElement("Float", 0, "x", "VehiclePos")
                self:NetworkVarElement("Float", 1, "y", "VehicleAng")
            end
        "#,
        );

        let metadata = ws
            .get_db_mut()
            .get_gmod_class_metadata_index()
            .get_file_metadata(&file_id)
            .cloned()
            .expect("expected scripted class metadata");
        assert_eq!(
            metadata.network_var_element_calls.len(),
            2,
            "expected 2 NetworkVarElement calls, got {}",
            metadata.network_var_element_calls.len()
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("nve_entity");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on nve_entity class");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetVehiclePos".to_string()),
            "missing GetVehiclePos in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetVehiclePos".to_string()),
            "missing SetVehiclePos in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetVehicleAng".to_string()),
            "missing GetVehicleAng in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetVehicleAng".to_string()),
            "missing SetVehicleAng in {member_names:?}"
        );
    }

    #[gtest]
    fn test_network_var_element_three_arg_form() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/nve_short/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:NetworkVarElement("Float", 0, "Offset")
            end
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("nve_short");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on nve_short class");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetOffset".to_string()),
            "missing GetOffset in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetOffset".to_string()),
            "missing SetOffset in {member_names:?}"
        );
    }

    #[gtest]
    fn test_inherited_network_vars_accessible_on_derived_entity() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/entities/base_glide_car/shared.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Vector", 0, "HeadlightColor")
                    self:NetworkVar("Float", 0, "SteerConeChangeRate")
                end
            "#,
            ),
            (
                "lua/entities/fl_dodge_charger/shared.lua",
                r#"
                ENT.Base = "base_glide_car"
            "#,
            ),
        ]);

        {
            let db = ws.get_db_mut();
            let base_class_id = LuaTypeDeclId::global("base_glide_car");
            let base_owner = LuaMemberOwner::Type(base_class_id);
            let base_members = db
                .get_member_index()
                .get_members(&base_owner)
                .expect("expected members on base_glide_car");
            let base_member_names: Vec<_> = base_members
                .iter()
                .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                .collect();
            assert!(
                base_member_names.contains(&"GetHeadlightColor".to_string()),
                "missing GetHeadlightColor on base: {base_member_names:?}"
            );
            assert!(
                base_member_names.contains(&"SetSteerConeChangeRate".to_string()),
                "missing SetSteerConeChangeRate on base: {base_member_names:?}"
            );
        }

        {
            let db = ws.get_db_mut();
            let derived_class_id = LuaTypeDeclId::global("fl_dodge_charger");
            let super_types: Vec<_> = db
                .get_type_index()
                .get_super_types_iter(&derived_class_id)
                .map(|iter| iter.cloned().collect())
                .unwrap_or_default();
            assert!(
                super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("base_glide_car"))),
                "expected base_glide_car super type on derived, \
                 got {super_types:?}"
            );
        }
    }

    #[gtest]
    fn test_network_var_mixed_forms_in_same_entity() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/mixed_nw/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:NetworkVar("Float", 0, "Speed")
                self:NetworkVar("String", "Label")
                self:NetworkVarElement("Float", 0, "x", "Position")
            end
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("mixed_nw");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on mixed_nw class");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetSpeed".to_string()),
            "missing GetSpeed in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetSpeed".to_string()),
            "missing SetSpeed in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetLabel".to_string()),
            "missing GetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetLabel".to_string()),
            "missing SetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetPosition".to_string()),
            "missing GetPosition in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetPosition".to_string()),
            "missing SetPosition in {member_names:?}"
        );
    }

    #[gtest]
    fn test_network_var_element_metadata_collection() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/entities/nve_meta_test.lua",
            r#"
            self:NetworkVarElement("Float", 0, "x", "Position")
        "#,
        );

        let metadata = ws
            .get_db_mut()
            .get_gmod_class_metadata_index()
            .get_file_metadata(&file_id)
            .cloned()
            .expect("expected metadata for NetworkVarElement");

        assert_eq!(metadata.network_var_element_calls.len(), 1);
        assert_eq!(
            metadata.network_var_element_calls[0].literal_args,
            vec![
                Some(GmodClassCallLiteral::String("Float".to_string())),
                Some(GmodClassCallLiteral::Integer(0)),
                Some(GmodClassCallLiteral::String("x".to_string())),
                Some(GmodClassCallLiteral::String("Position".to_string())),
            ]
        );
    }

    #[gtest]
    fn test_network_var_wrapper_function_synthesizes_get_set() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/wrapper_ent/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:RegisterNW("String", "Label")
                self:RegisterNW("Float", "Health")
            end

            function ENT:RegisterNW(type, name)
                self:NetworkVar(type, 0, name)
            end
        "#,
        );

        let class_id = LuaTypeDeclId::global("wrapper_ent");
        let owner = LuaMemberOwner::Type(class_id);
        let member_names: Vec<String> = ws
            .get_db_mut()
            .get_member_index()
            .get_members(&owner)
            .map(|members| {
                members
                    .iter()
                    .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                    .collect()
            })
            .unwrap_or_default();

        assert!(
            member_names.contains(&"GetLabel".to_string()),
            "missing GetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetLabel".to_string()),
            "missing SetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetHealth".to_string()),
            "missing GetHealth in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetHealth".to_string()),
            "missing SetHealth in {member_names:?}"
        );
    }

    #[gtest]
    fn test_network_var_wrapper_with_fixed_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/wrapper_fixed/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:AddBoolNW("Active")
                self:AddBoolNW("Visible")
            end

            function ENT:AddBoolNW(name)
                self:NetworkVar("Bool", 0, name)
            end
        "#,
        );

        let class_id = LuaTypeDeclId::global("wrapper_fixed");
        let owner = LuaMemberOwner::Type(class_id);
        let member_names: Vec<String> = ws
            .get_db_mut()
            .get_member_index()
            .get_members(&owner)
            .map(|members| {
                members
                    .iter()
                    .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                    .collect()
            })
            .unwrap_or_default();

        assert!(
            member_names.contains(&"GetActive".to_string()),
            "missing GetActive in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetActive".to_string()),
            "missing SetActive in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetVisible".to_string()),
            "missing GetVisible in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetVisible".to_string()),
            "missing SetVisible in {member_names:?}"
        );
    }

    #[gtest]
    fn test_network_var_element_wrapper_synthesizes_number_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/elem_wrap/init.lua",
            r#"
            function ENT:SetupDataTables()
                self:AddPosElement("PosX")
            end

            function ENT:AddPosElement(name)
                self:NetworkVarElement("Float", 0, "x", name)
            end
        "#,
        );

        let class_id = LuaTypeDeclId::global("elem_wrap");
        let owner = LuaMemberOwner::Type(class_id);
        let member_names: Vec<String> = ws
            .get_db_mut()
            .get_member_index()
            .get_members(&owner)
            .map(|members| {
                members
                    .iter()
                    .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                    .collect()
            })
            .unwrap_or_default();

        assert!(
            member_names.contains(&"GetPosX".to_string()),
            "missing GetPosX in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetPosX".to_string()),
            "missing SetPosX in {member_names:?}"
        );
    }

    #[gtest]
    fn test_network_var_no_undefined_field_across_entity_files() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_files(vec![
            (
                "lua/entities/base_glide_car/shared.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Bool", "IsRedlining")
                    self:NetworkVar("Float", 0, "Speed")
                end
            "#,
            ),
            (
                "lua/entities/base_glide_car/cl_init.lua",
                r#"
                function ENT:Think()
                    local x = self:GetIsRedlining()
                    local y = self:GetSpeed()
                end
            "#,
            ),
        ]);

        let target_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/base_glide_car/cl_init.lua");
        let target_file_id = ws
            .analysis
            .get_file_id(&target_uri)
            .expect("expected file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(target_file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_self_resolves_to_scoped_class_in_secondary_entity_file() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/entities/multi_file_ent/shared.lua",
                r#"
                ENT.Type = "anim"
            "#,
            ),
            (
                "lua/entities/multi_file_ent/cl_init.lua",
                r#"
                function ENT:Draw()
                    local self_copy = self
                end
            "#,
            ),
        ]);

        let target_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/multi_file_ent/cl_init.lua");
        let file_id = ws
            .analysis
            .get_file_id(&target_uri)
            .expect("expected file id");

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let self_name_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|name_expr| {
                name_expr
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == "self")
            })
            .expect("expected self name expr");
        let self_token = self_name_expr
            .get_name_token()
            .expect("expected self token");
        let semantic_info = semantic_model
            .get_semantic_info(self_token.syntax().clone().into())
            .expect("expected semantic info for self");

        assert_eq!(
            semantic_info.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("multi_file_ent"))
        );
    }

    #[gtest]
    fn test_inherited_network_var_no_undefined_field_diagnostic() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_files(vec![
            (
                "lua/entities/base_vehicle/shared.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Vector", 0, "HeadlightColor")
                    self:NetworkVar("Float", 0, "SteerRate")
                end
            "#,
            ),
            (
                "lua/entities/derived_vehicle/shared.lua",
                r#"
                ENT.Base = "base_vehicle"
            "#,
            ),
            (
                "lua/entities/derived_vehicle/cl_init.lua",
                r#"
                function ENT:Think()
                    self:SetHeadlightColor(Vector(0, 0, 0))
                    local rate = self:GetSteerRate()
                end
            "#,
            ),
        ]);

        let target_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/derived_vehicle/cl_init.lua");
        let target_file_id = ws
            .analysis
            .get_file_id(&target_uri)
            .expect("expected file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(target_file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_local_function_wrapper_inside_setup_data_tables() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/local_wrap_ent/init.lua",
            r#"
            function ENT:SetupDataTables()
                local function AddFloatVar(key, min, max)
                    self:NetworkVar("Float", key)
                end

                AddFloatVar("Speed", 0, 100)
                AddFloatVar("Health", 0, 500)
            end
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("local_wrap_ent");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetSpeed".to_string()),
            "missing GetSpeed in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetSpeed".to_string()),
            "missing SetSpeed in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetHealth".to_string()),
            "missing GetHealth in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetHealth".to_string()),
            "missing SetHealth in {member_names:?}"
        );
    }

    #[gtest]
    fn test_two_arg_network_var_no_undefined_field_diagnostic() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_files(vec![
            (
                "lua/entities/two_arg_diag/shared.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Bool", "IsRedlining")
                    self:NetworkVar("String", "Label")
                end
            "#,
            ),
            (
                "lua/entities/two_arg_diag/cl_init.lua",
                r#"
                function ENT:Think()
                    local x = self:GetIsRedlining()
                    local y = self:GetLabel()
                end
            "#,
            ),
        ]);

        let target_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/two_arg_diag/cl_init.lua");
        let target_file_id = ws
            .analysis
            .get_file_id(&target_uri)
            .expect("expected file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(target_file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_realistic_mixed_networkvar_and_wrapper_calls_in_same_entity() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_files(vec![
            (
                "lua/entities/base_glide_car_realistic/shared.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Bool", "IsRedlining")
                    self:NetworkVar("Int", "Gear")
                    self:NetworkVar("Float", "Steering")

                    self:NetworkVar("Vector", "TireSmokeColor",
                        { KeyName = "TireSmokeColor" })
                    self:NetworkVar("Vector", "HeadlightColor",
                        { KeyName = "HeadlightColor" })

                    local order = 0
                    local function AddFloatVar(key, min, max, category)
                        order = order + 1
                        self:NetworkVar("Float", key)
                    end

                    local function AddIntVar(key, min, max, category)
                        order = order + 1
                        self:NetworkVar("Int", key)
                    end

                    local function AddBoolVar(key, category)
                        order = order + 1
                        self:NetworkVar("Bool", key)
                    end

                    AddFloatVar("MaxSteerAngle", 10, 80, "steering")
                    AddFloatVar("SteerConeChangeRate", 0.1, 10, "steering")
                    AddBoolVar("HasHeadlights", "lights")
                    AddIntVar("MaxHealth", 100, 10000, "health")
                end
            "#,
            ),
            (
                "lua/entities/base_glide_car_realistic/cl_init.lua",
                r#"
                function ENT:OnUpdateSounds()
                    local redlining = self:GetIsRedlining()
                    local gear = self:GetGear()
                    local steer = self:GetSteering()
                end
            "#,
            ),
        ]);

        {
            let db = ws.get_db_mut();
            let class_id = LuaTypeDeclId::global("base_glide_car_realistic");
            let owner = LuaMemberOwner::Type(class_id);
            let members = db
                .get_member_index()
                .get_members(&owner)
                .expect("expected members on base_glide_car_realistic");
            let member_names: Vec<_> = members
                .iter()
                .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                .collect();

            assert!(
                member_names.contains(&"GetIsRedlining".to_string()),
                "missing GetIsRedlining in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetIsRedlining".to_string()),
                "missing SetIsRedlining in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetGear".to_string()),
                "missing GetGear in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetGear".to_string()),
                "missing SetGear in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetSteering".to_string()),
                "missing GetSteering in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetSteering".to_string()),
                "missing SetSteering in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetTireSmokeColor".to_string()),
                "missing GetTireSmokeColor in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetTireSmokeColor".to_string()),
                "missing SetTireSmokeColor in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetHeadlightColor".to_string()),
                "missing GetHeadlightColor in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetHeadlightColor".to_string()),
                "missing SetHeadlightColor in {member_names:?}"
            );
        }

        let cl_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/base_glide_car_realistic/cl_init.lua");
        let cl_file_id = ws
            .analysis
            .get_file_id(&cl_uri)
            .expect("expected cl_init file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(cl_file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics on cl_init.lua accessing direct NetworkVar getters: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_network_var_sequential_file_analysis() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        // First batch: shared.lua analyzed alone
        ws.def_file(
            "lua/entities/seq_entity/shared.lua",
            r#"
        function ENT:SetupDataTables()
            self:NetworkVar("Bool", "IsRedlining")
            self:NetworkVar("Float", 0, "Speed")
        end
    "#,
        );

        // Second batch: cl_init.lua analyzed separately (incremental)
        let cl_file_id = ws.def_file(
            "lua/entities/seq_entity/cl_init.lua",
            r#"
        function ENT:Think()
            local x = self:GetIsRedlining()
            local y = self:GetSpeed()
        end
    "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(cl_file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics when files analyzed sequentially: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_network_var_with_std_lib_initialized() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_files(vec![
            (
                "lua/entities/stdlib_ent/shared.lua",
                r#"
            function ENT:SetupDataTables()
                self:NetworkVar("Bool", "IsRedlining")
                self:NetworkVar("Float", 0, "Speed")
            end
        "#,
            ),
            (
                "lua/entities/stdlib_ent/cl_init.lua",
                r#"
            function ENT:Think()
                local x = self:GetIsRedlining()
                local y = self:GetSpeed()
            end
        "#,
            ),
        ]);

        let cl_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/stdlib_ent/cl_init.lua");
        let cl_file_id = ws
            .analysis
            .get_file_id(&cl_uri)
            .expect("expected cl_init file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(cl_file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics with std lib loaded: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_scripted_ent_register_local_table_synthesizes_class_and_networkvar_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def(
            r#"
            ---@class Entity
            local Entity = {}

            ---@param type string
            ---@param slot number
            ---@param name string
            function Entity:NetworkVar(type, slot, name) end

            ---@return widget_base
            function Entity:GetParent() end

            ---@class widget_arrow : Entity
            local widget_arrow = {}
            function widget_arrow:SetupDataTables() end

            ---@class widget_disc : Entity
            local widget_disc = {}
            function widget_disc:SetupDataTables() end

            ---@class widget_base : Entity
            local widget_base = {}
            function widget_base:OnArrowDragged(axis, dist, pl, mv) end
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/widget_axis/shared.lua",
            r#"
            DEFINE_BASECLASS("widget_arrow")
            local widget_axis_arrow = { Base = "widget_arrow" }

            function widget_axis_arrow:SetupDataTables()
                BaseClass.SetupDataTables(self)
                self:NetworkVar("Int", 0, "AxisIndex")
            end

            function widget_axis_arrow:ArrowDragged(pl, mv, dist)
                self:GetParent():OnArrowDragged(self:GetAxisIndex(), dist, pl, mv)
            end

            scripted_ents.Register(widget_axis_arrow, "widget_axis_arrow")

            DEFINE_BASECLASS("widget_disc")
            local widget_axis_disc = { Base = "widget_disc" }

            function widget_axis_disc:SetupDataTables()
                BaseClass.SetupDataTables(self)
                self:NetworkVar("Int", 0, "AxisIndex")
            end

            function widget_axis_disc:ArrowDragged(pl, mv, dist)
                self:GetParent():OnArrowDragged(self:GetAxisIndex(), dist, pl, mv)
            end

            scripted_ents.Register(widget_axis_disc, "widget_axis_disc")
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();
        assert!(
            undefined_field_diags.is_empty(),
            "unexpected undefined-field diagnostics for local scripted_ents.Register class: {undefined_field_diags:?}"
        );

        for class_name in ["widget_axis_arrow", "widget_axis_disc"] {
            let owner = LuaMemberOwner::Type(LuaTypeDeclId::global(class_name));
            let members = ws
                .get_db_mut()
                .get_member_index()
                .get_members(&owner)
                .unwrap_or_else(|| panic!("expected synthesized members on {class_name}"));
            let member_names: Vec<_> = members
                .iter()
                .filter_map(|member| member.get_key().get_name().map(|name| name.to_string()))
                .collect();

            assert!(
                member_names.contains(&"GetAxisIndex".to_string()),
                "missing GetAxisIndex on {class_name} in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetAxisIndex".to_string()),
                "missing SetAxisIndex on {class_name} in {member_names:?}"
            );
        }
    }

    #[gtest]
    fn test_network_var_same_function_usage_with_real_config() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(legacy_scopes(&[
                "entities/**",
                "weapons/**",
                "effects/**",
                "weapons/gmod_tool/stools/**",
                "plugins/**",
            ]));
        emmyrc.gmod.scripted_class_scopes.set_legacy_exclude(vec![
            "**/tests/**".to_string(),
            "**/test/**".to_string(),
            "**/docs/**".to_string(),
        ]);
        ws.update_emmyrc(emmyrc);
        ws.enable_check(DiagnosticCode::UndefinedField);

        // This exactly mirrors the real base_glide/shared.lua:
        // - ENT.Type and ENT.Base at top level
        // - Many ENT field assignments
        // - SetupDataTables with NetworkVar calls followed by setter usage
        // - CLIENT/SERVER conditional blocks
        // - NetworkVarNotify calls
        let file_id = ws.def_file(
            "addons/cityrp-vehicle-base/lua/entities/base_glide/shared.lua",
            r##"
        ENT.Type = "anim"
        ENT.Base = "base_anim"

        ENT.PrintName = "Glide Base Vehicle"
        ENT.IsGlideVehicle = true
        ENT.MaxChassisHealth = 1000
        ENT.CanSwitchHeadlights = false

        function ENT:SetupDataTables()
            self:NetworkVar("Entity", "Driver")
            self:NetworkVar("Int", "EngineState")
            self:NetworkVar("Bool", "IsEngineOnFire")
            self:NetworkVar("Bool", "IsLocked")
            self:NetworkVar("Int", "LockOnState")
            self:NetworkVar("Entity", "LockOnTarget")
            self:NetworkVar("Float", "ChassisHealth")
            self:NetworkVar("Float", "EngineHealth")
            self:NetworkVar("Float", "BrakeValue")
            self:NetworkVar("Bool", "HandbrakeActive")
            self:NetworkVar("Int", "HeadlightState")
            self:NetworkVar("Int", "TurnSignalState")
            self:NetworkVar("Int", "ConnectedReceptacleCount")
            self:NetworkVar("Bool", "ReducedThrottle")
            self:NetworkVar("Int", "WaterState")

            if CLIENT then
                self:NetworkVarNotify("WaterState", self.OnWaterStateChange)
            end

            local editData = nil
            if self.CanSwitchHeadlights then
                editData = {
                    KeyName = "HeadlightColor",
                    Edit = { type = "VectorColor", order = 0, category = "#glide.settings" },
                }
            end
            self:NetworkVar("Vector", "HeadlightColor", editData)

            self:SetDriver(NULL)
            self:SetEngineState(0)
            self:SetIsEngineOnFire(false)
            self:SetLockOnState(0)
            self:SetLockOnTarget(NULL)
            self:SetBrakeValue(0)
            self:SetHandbrakeActive(false)
            self:SetHeadlightState(0)
            self:SetTurnSignalState(0)

            local maxChassis = self.MaxChassisHealth or 1000
            if maxChassis < 1 then maxChassis = 1 end
            self:SetChassisHealth(maxChassis)
            self:SetEngineHealth(1.0)

            self:NetworkVarNotify("EngineState", self.OnEngineStateChange)

            if SERVER then
                self:NetworkVarNotify("EngineState", self.OnEngineStateChangePhoton)
                self:NetworkVarNotify("HeadlightState", self.OnHeadlightStateChangePhoton)
                self:NetworkVarNotify("TurnSignalState", self.OnTurnSignalStateChangePhoton)
            end
        end

        function ENT:IsEngineOn(selfTbl)
            selfTbl = selfTbl or self:GetTable()
            local cached = selfTbl._cachedEngineState
            if cached ~= nil then
                return cached > 1
            end
            return self:GetEngineState() > 1
        end

        function ENT:IsBraking(selfTbl)
            selfTbl = selfTbl or self:GetTable()
            local cached = selfTbl._cachedBrakeValue
            if cached ~= nil then
                return cached > 0.1
            end
            return self:GetBrakeValue() > 0.1
        end

        function ENT:OnPostInitialize() end
        function ENT:OnTurnOn() end
        function ENT:OnTurnOff() end

        if CLIENT then
            ENT.Spawnable = false
            ENT.CameraOffset = Vector(-200, 0, 50)

            function ENT:OnActivateSounds() end
            function ENT:OnDeactivateSounds() end
            function ENT:OnUpdateSounds() end
        end

        if SERVER then
            ENT.Spawnable = true
            ENT.ChassisMass = 700

            function ENT:CreateFeatures() end
            function ENT:OnDriverEnter() end
            function ENT:OnDriverExit() end
        end
    "##,
        );

        let member_names: Vec<String> = {
            let db = ws.get_db_mut();
            let class_id = LuaTypeDeclId::global("base_glide");
            let owner = LuaMemberOwner::Type(class_id);
            let members = db
                .get_member_index()
                .get_members(&owner)
                .expect("expected members on base_glide class");
            let member_names: Vec<String> = members
                .iter()
                .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                .collect();

            assert!(
                member_names.contains(&"GetDriver".to_string()),
                "missing GetDriver in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetDriver".to_string()),
                "missing SetDriver in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetEngineState".to_string()),
                "missing GetEngineState in {member_names:?}"
            );
            assert!(
                member_names.contains(&"SetEngineState".to_string()),
                "missing SetEngineState in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetIsEngineOnFire".to_string()),
                "missing GetIsEngineOnFire in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetHeadlightColor".to_string()),
                "missing GetHeadlightColor in {member_names:?}"
            );

            member_names
        };

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let param_type_mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let missing_parameter_code = Some(NumberOrString::String(
            DiagnosticCode::MissingParameter.get_name().to_string(),
        ));
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        let param_diagnostics: Vec<_> = diagnostics
            .iter()
            .filter(|diag| {
                diag.code == param_type_mismatch_code || diag.code == missing_parameter_code
            })
            .collect();

        assert!(
            param_diagnostics.is_empty(),
            "unexpected param diagnostics for synthesized NetworkVar accessors: {param_diagnostics:?}"
        );

        let undefined_method_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_method_code)
            .collect();

        let extract_undefined_method_name = |message: &str| {
            let prefix = "Undefined method `";
            message
                .strip_prefix(prefix)
                .and_then(|rest| rest.split_once('`'))
                .map(|(name, _)| name.to_string())
        };

        let mut undefined_method_names: Vec<String> = undefined_method_diags
            .iter()
            .filter_map(|diag| extract_undefined_method_name(&diag.message))
            .collect();
        undefined_method_names.sort();

        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();
        let mut undefined_field_names: Vec<String> = undefined_field_diags
            .iter()
            .filter_map(|diag| {
                diag.message
                    .strip_prefix("Undefined field `")
                    .and_then(|rest| rest.split_once('`'))
                    .map(|(name, _)| name.to_string())
            })
            .collect();
        undefined_field_names.sort();

        let allowed_undefined_method_names = ["NetworkVar", "NetworkVarNotify", "GetTable"];
        let allowed_undefined_field_names = [
            "OnWaterStateChange",
            "OnEngineStateChange",
            "OnEngineStateChangePhoton",
            "OnHeadlightStateChangePhoton",
            "OnTurnSignalStateChangePhoton",
        ];

        assert!(
            undefined_method_names
                .iter()
                .all(|name| allowed_undefined_method_names.contains(&name.as_str())),
            "unexpected undefined-method diagnostics in same file: {undefined_method_diags:?}; undefined_method_names={undefined_method_names:?}; member_names={member_names:?}"
        );
        assert!(
            undefined_field_names
                .iter()
                .all(|name| allowed_undefined_field_names.contains(&name.as_str())),
            "unexpected undefined-field diagnostics in same file: {undefined_field_diags:?}; undefined_field_names={undefined_field_names:?}; member_names={member_names:?}"
        );

        assert_eq!(
            undefined_method_names
                .iter()
                .filter(|name| name.as_str() == "NetworkVar")
                .count(),
            16,
            "expected 16 undefined NetworkVar members"
        );
        assert_eq!(
            undefined_method_names
                .iter()
                .filter(|name| name.as_str() == "NetworkVarNotify")
                .count(),
            5,
            "expected 5 undefined NetworkVarNotify members"
        );
        assert_eq!(
            undefined_method_names
                .iter()
                .filter(|name| name.as_str() == "GetTable")
                .count(),
            2,
            "expected 2 undefined GetTable members"
        );
        assert_eq!(
            undefined_field_names
                .iter()
                .filter(|name| name.as_str() == "OnWaterStateChange")
                .count(),
            1,
            "expected one undefined callback member for OnWaterStateChange"
        );
        assert_eq!(
            undefined_field_names
                .iter()
                .filter(|name| name.as_str() == "OnEngineStateChange")
                .count(),
            1,
            "expected one undefined callback member for OnEngineStateChange"
        );
        assert_eq!(
            undefined_field_names
                .iter()
                .filter(|name| name.as_str() == "OnEngineStateChangePhoton")
                .count(),
            1,
            "expected one undefined callback member for OnEngineStateChangePhoton"
        );
        assert_eq!(
            undefined_field_names
                .iter()
                .filter(|name| name.as_str() == "OnHeadlightStateChangePhoton")
                .count(),
            1,
            "expected one undefined callback member for OnHeadlightStateChangePhoton"
        );
        assert_eq!(
            undefined_field_names
                .iter()
                .filter(|name| name.as_str() == "OnTurnSignalStateChangePhoton")
                .count(),
            1,
            "expected one undefined callback member for OnTurnSignalStateChangePhoton"
        );
    }

    #[gtest]
    fn test_network_var_with_entity_type_definitions() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_files(vec![
            (
                "lua/includes/entity_defs.lua",
                r#"
            ---@class Entity
            ---@field NetworkVar fun(self: Entity, type: string, name: string)
            ---@field NetworkVarNotify fun(self: Entity, name: string, callback: function)
            ---@field GetTable fun(self: Entity): table
            local Entity = {}

            ---@class ENT : Entity
            local ENT = {}
        "#,
            ),
            (
                "lua/entities/base_glide/shared.lua",
                r#"
            ENT.Type = "anim"
            ENT.Base = "base_anim"
            ENT.PrintName = "Glide Base Vehicle"
            ENT.MaxChassisHealth = 1000

            function ENT:SetupDataTables()
                self:NetworkVar("Entity", "Driver")
                self:NetworkVar("Int", "EngineState")
                self:NetworkVar("Bool", "IsEngineOnFire")
                self:NetworkVar("Bool", "IsLocked")
                self:NetworkVar("Float", "ChassisHealth")
                self:NetworkVar("Float", "EngineHealth")
                self:NetworkVar("Float", "BrakeValue")
                self:NetworkVar("Bool", "HandbrakeActive")
                self:NetworkVar("Int", "HeadlightState")

                if CLIENT then
                    self:NetworkVarNotify("HeadlightState", self.OnHeadlightStateChange)
                end

                self:SetDriver(NULL)
                self:SetEngineState(0)
                self:SetIsEngineOnFire(false)
                self:SetBrakeValue(0)
                self:SetHandbrakeActive(false)
                self:SetHeadlightState(0)

                local maxChassis = self.MaxChassisHealth or 1000
                self:SetChassisHealth(maxChassis)
                self:SetEngineHealth(1.0)

                self:NetworkVarNotify("EngineState", self.OnEngineStateChange)
            end

            function ENT:IsEngineOn()
                return self:GetEngineState() > 1
            end

            function ENT:IsBraking()
                return self:GetBrakeValue() > 0.1
            end
        "#,
            ),
        ]);

        let member_names: Vec<String> = {
            let db = ws.get_db_mut();
            let class_id = LuaTypeDeclId::global("base_glide");
            let owner = LuaMemberOwner::Type(class_id);
            let members = db
                .get_member_index()
                .get_members(&owner)
                .expect("expected members on base_glide");
            let member_names: Vec<_> = members
                .iter()
                .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                .collect();

            assert!(
                member_names.contains(&"SetDriver".to_string()),
                "missing SetDriver in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetDriver".to_string()),
                "missing GetDriver in {member_names:?}"
            );
            assert!(
                member_names.contains(&"GetEngineState".to_string()),
                "missing GetEngineState in {member_names:?}"
            );

            member_names
        };

        let shared_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/base_glide/shared.lua");
        let shared_file_id = ws
            .analysis
            .get_file_id(&shared_uri)
            .expect("expected shared file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(shared_file_id, CancellationToken::new())
            .unwrap_or_default();

        let param_type_mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let missing_parameter_code = Some(NumberOrString::String(
            DiagnosticCode::MissingParameter.get_name().to_string(),
        ));
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        let param_diagnostics: Vec<_> = diagnostics
            .iter()
            .filter(|diag| {
                diag.code == param_type_mismatch_code || diag.code == missing_parameter_code
            })
            .collect();

        assert!(
            param_diagnostics.is_empty(),
            "unexpected param diagnostics for synthesized NetworkVar accessors: {param_diagnostics:?}"
        );

        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();

        let extract_undefined_field_name = |message: &str| {
            let prefix = "Undefined field `";
            message
                .strip_prefix(prefix)
                .and_then(|rest| rest.split_once('`'))
                .map(|(name, _)| name.to_string())
        };

        let mut undefined_field_names: Vec<String> = undefined_field_diags
            .iter()
            .filter_map(|diag| extract_undefined_field_name(&diag.message))
            .collect();
        undefined_field_names.sort();

        let mut expected_undefined_field_names = vec![
            "OnEngineStateChange".to_string(),
            "OnHeadlightStateChange".to_string(),
        ];
        expected_undefined_field_names.sort();

        assert!(
            undefined_field_names == expected_undefined_field_names,
            "unexpected undefined-field diagnostics with Entity type defined: {undefined_field_diags:?}; undefined_field_names={undefined_field_names:?}; member_names={member_names:?}"
        );
    }

    #[gtest]
    fn test_stool_methods_resolve_from_tool_super_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_file(
            "lua/includes/custom_classes.lua",
            r#"
                ---@class Tool
                ---@class TOOL : Tool
            "#,
        );

        ws.def_file(
            "lua/includes/tool_meta.lua",
            r#"
                ---@class Player
                ---@param command string
                function Player:ConCommand(command) end

                ---@return Player
                function Tool:GetOwner() end

                ---@param name string
                ---@return number
                function Tool:GetClientNumber(name) end

                ---@return table
                function Tool:BuildConVarList() end

                ---@class DNumSlider
                ---@param value number
                function DNumSlider:SetValue(value) end

                ---@class ControlPanel
                ---@param text string
                function ControlPanel:Help(text) end

                ---@param controlType string
                ---@param info table
                function ControlPanel:AddControl(controlType, info) end

                ---@return DNumSlider
                function ControlPanel:NumSlider(...) end

                ---@param panel ControlPanel
                function TOOL.BuildCPanel(panel) end
            "#,
        );

        let file_id = ws.def_file(
            "lua/weapons/gmod_tool/stools/my_tool.lua",
            r#"
                TOOL.Category = "Test"
                TOOL.Name = "My Tool"

                function TOOL:LeftClick(trace)
                    local owner = self:GetOwner()
                    local speed = self:GetClientNumber("my_speed")
                    local defaults = self:BuildConVarList()
                    owner:ConCommand("say test")
                    return IsValid(owner) and speed >= 0 and defaults ~= nil
                end

                function TOOL.BuildCPanel(panel)
                    panel:Help("help")
                    panel:AddControl("slider", {})
                    local slider = panel:NumSlider("Label", "tool_speed", 0, 10, 0)
                    slider:SetValue(5)
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();

        let extract_name = |message: &str| {
            message
                .strip_prefix("Undefined field `")
                .and_then(|rest| rest.split_once('`'))
                .map(|(name, _)| name.to_string())
        };

        let undefined_field_names: Vec<String> = undefined_field_diags
            .iter()
            .filter_map(|diag| extract_name(&diag.message))
            .collect();

        assert!(
            !undefined_field_names.iter().any(|name| {
                matches!(
                    name.as_str(),
                    "GetOwner"
                        | "GetClientNumber"
                        | "BuildConVarList"
                        | "ConCommand"
                        | "Help"
                        | "AddControl"
                        | "NumSlider"
                        | "SetValue"
                )
            }),
            "unexpected undefined-field diagnostics for TOOL base methods: {undefined_field_diags:?}"
        );
    }

    #[gtest]
    fn test_stool_and_entity_same_name_do_not_share_type_identity() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/includes/custom_classes.lua",
            r#"
                ---@class Entity

                ---@class ENT : Entity
                ENT = {}

                ---@class Tool

                ---@class TOOL : Tool
                TOOL = {}
            "#,
        );
        ws.def_file(
            "lua/entities/shared_name.lua",
            r#"
                ENT.Base = "base_anim"
            "#,
        );
        ws.def_file(
            "lua/weapons/gmod_tool/stools/shared_name.lua",
            r#"
                TOOL.Name = "Shared Name"
            "#,
        );

        let db = ws.get_db_mut();
        let entity_class_id = LuaTypeDeclId::global("shared_name");
        let stool_class_id = LuaTypeDeclId::global("TOOL.shared_name");

        assert!(
            db.get_type_index()
                .get_type_decl(&entity_class_id)
                .is_some(),
            "expected the entity class to keep the runtime class name"
        );
        assert!(
            db.get_type_index().get_type_decl(&stool_class_id).is_some(),
            "expected the STool class to use a scoped type id"
        );

        let entity_supers = db
            .get_type_index()
            .get_super_types(&entity_class_id)
            .unwrap_or_default();
        assert!(
            entity_supers
                .iter()
                .any(|ty| matches!(ty, LuaType::Ref(id) if id == &LuaTypeDeclId::global("Entity"))),
            "entity class should inherit Entity, got {entity_supers:?}"
        );
        assert!(
            !entity_supers.iter().any(|ty| {
                matches!(ty, LuaType::Ref(id) if id == &LuaTypeDeclId::global("TOOL") || id == &LuaTypeDeclId::global("Tool"))
            }),
            "entity class must not inherit TOOL/Tool from the same-named STool, got {entity_supers:?}"
        );

        let stool_supers = db
            .get_type_index()
            .get_super_types(&stool_class_id)
            .unwrap_or_default();
        assert!(
            stool_supers
                .iter()
                .any(|ty| matches!(ty, LuaType::Ref(id) if id == &LuaTypeDeclId::global("TOOL"))),
            "STool class should inherit TOOL, got {stool_supers:?}"
        );
    }

    #[gtest]
    fn test_stool_buildcpanel_from_field_annotation_only() {
        // Reproduces the real scenario with exact annotation structure from glua-api-snippets.
        // @field BuildCPanel fun(panel: ControlPanel) is on Tool class (not TOOL).
        // ControlPanel : DForm, and DForm:Help is inherited.
        // Methods are split across separate files.
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        // class.TOOL.lua - exact real annotation structure
        ws.def_file(
            "lua/annotations/class.TOOL.lua",
            r#"
                ---@class Tool
                ---@field BuildCPanel fun(panel: ControlPanel) Called to populate the tool's control panel.
                Tool = Tool or {}

                ---@class TOOL : Tool
                TOOL = {}
            "#,
        );

        // tool.lua - Tool methods
        ws.def_file(
            "lua/annotations/tool.lua",
            r#"
                ---@return Player
                function Tool:GetOwner() end
            "#,
        );

        // player.lua
        ws.def_file(
            "lua/annotations/player.lua",
            r#"
                ---@class Player
                ---@param command string
                function Player:ConCommand(command) end
            "#,
        );

        // class.ControlPanel.lua (separate from controlpanel.lua methods)
        ws.def_file(
            "lua/annotations/class.ControlPanel.lua",
            r#"
                ---@class ControlPanel : DForm
                local ControlPanel = {}
            "#,
        );

        // controlpanel.lua (methods, separate from class declaration)
        ws.def_file(
            "lua/annotations/controlpanel.lua",
            r#"
                ---@param type string
                ---@param controlinfo table
                ---@return Panel
                function ControlPanel:AddControl(type, controlinfo) end

                ---@return DNumSlider
                function ControlPanel:NumSlider(...) end
            "#,
        );

        // dform.lua (DForm methods, inherited by ControlPanel)
        ws.def_file(
            "lua/annotations/dform.lua",
            r#"
                ---@class DForm : DCollapsibleCategory
                local DForm = {}

                ---@param help string
                ---@return DLabel
                function DForm:Help(help) end

                ---@param label string
                ---@param convar string
                ---@param min number
                ---@param max number
                ---@param decimals? number
                ---@return DNumSlider
                function DForm:NumSlider(label, convar, min, max, decimals) end
            "#,
        );

        // dcollapsiblecategory.lua
        ws.def_file(
            "lua/annotations/dcollapsiblecategory.lua",
            r#"
                ---@class DCollapsibleCategory
                ---@class DNumSlider
                ---@class DLabel
                ---@class Panel
            "#,
        );

        // Stool file: NO @param annotations, types come from @field on Tool
        let file_id = ws.def_file(
            "lua/weapons/gmod_tool/stools/glide_test.lua",
            r#"
                TOOL.Category = "Glide"
                TOOL.Name = "Projectile Launcher"

                function TOOL:RightClick(trace)
                    local ply = self:GetOwner()
                    ply:ConCommand("say test")
                end

                function TOOL.BuildCPanel(panel)
                    panel:Help("help text")
                    panel:AddControl("slider", {})
                    panel:NumSlider("Speed", "tool_speed", 0, 100)
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();

        let extract_name = |message: &str| {
            message
                .strip_prefix("Undefined field `")
                .and_then(|rest| rest.split_once('`'))
                .map(|(name, _)| name.to_string())
        };
        let undefined_field_names: Vec<String> = undefined_field_diags
            .iter()
            .filter_map(|diag| extract_name(&diag.message))
            .collect();

        assert!(
            !undefined_field_names.iter().any(|name| matches!(
                name.as_str(),
                "Help" | "AddControl" | "NumSlider" | "ConCommand" | "GetOwner"
            )),
            "unexpected undefined-field diagnostics for TOOL methods (type from @field): {undefined_field_diags:?}"
        );
    }

    #[gtest]
    fn test_vector_member_access_after_arithmetic_chain() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "lua/glide/server/vector_chain.lua",
            r#"
                local function compute(steerDir, fixedLen)
                    local dirLen = steerDir:Length()
                    local dirNorm = steerDir / dirLen
                    local dirVec = dirNorm * fixedLen
                    dirVec:Normalize()
                    local len = dirVec:Length()
                    local cross = dirVec:Cross(Vector(1, 0, 0))
                    return len + cross.x + dirVec.y
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();

        let extract_name = |message: &str| {
            message
                .strip_prefix("Undefined field `")
                .and_then(|rest| rest.split_once('`'))
                .map(|(name, _)| name.to_string())
        };
        let undefined_field_names: Vec<String> = undefined_field_diags
            .iter()
            .filter_map(|diag| extract_name(&diag.message))
            .collect();

        assert!(
            !undefined_field_names
                .iter()
                .any(|name| matches!(name.as_str(), "Normalize" | "Length" | "Cross" | "x" | "y")),
            "unexpected vector undefined-field diagnostics after arithmetic chain: {undefined_field_diags:?}"
        );
    }

    #[test]
    fn test_dynamic_field_from_typed_variable() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        // Mimics the real pattern: function param with @type re-annotation
        let file_id = ws.def(
            r#"
                ---@class base_glide_car
                local ENT = {}

                ---@return table
                function ENT:GetTable() return {} end

                function ENT:OnPostThink(dt, selfTbl)
                    ---@type base_glide_car
                    selfTbl = selfTbl or self:GetTable()

                    selfTbl.throttleRamp = 0.5
                    local x = selfTbl.throttleRamp * selfTbl.throttleRamp * selfTbl.throttleRamp
                end
            "#,
        );

        let result = ws.analysis.diagnose_file(file_id, CancellationToken::new());
        let diags: Vec<_> = result
            .unwrap_or_default()
            .into_iter()
            .filter(|d| {
                d.code
                    == Some(lsp_types::NumberOrString::String(
                        "undefined-field".to_string(),
                    ))
            })
            .collect();

        let field_names: Vec<String> = diags.iter().map(|d| d.message.clone()).collect();

        assert!(
            !field_names.iter().any(|m| m.contains("throttleRamp")),
            "throttleRamp should not trigger undefined-field after dynamic assignment: {field_names:?}"
        );
    }

    #[test]
    fn test_dynamic_field_multifile() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_file(
            "lua/entities/base_glide_car/shared.lua",
            r#"
                ---@class base_glide_car
                local ENT = {}

                ---@return table
                function ENT:GetTable() return {} end
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/base_glide_car/init.lua",
            r#"
                ---@class base_glide_car
                local ENT = {}

                local getTable = FindMetaTable("Entity").GetTable

                function ENT:OnPostThink(dt, selfTbl)
                    ---@type base_glide_car
                    selfTbl = selfTbl or getTable(self)

                    selfTbl.throttleRamp = 0.5
                    local x = selfTbl.throttleRamp * selfTbl.throttleRamp * selfTbl.throttleRamp
                end
            "#,
        );

        let result = ws.analysis.diagnose_file(file_id, CancellationToken::new());
        let diags: Vec<_> = result
            .unwrap_or_default()
            .into_iter()
            .filter(|d| {
                d.code
                    == Some(lsp_types::NumberOrString::String(
                        "undefined-field".to_string(),
                    ))
            })
            .collect();

        let field_names: Vec<String> = diags.iter().map(|d| d.message.clone()).collect();

        assert!(
            !field_names.iter().any(|m| m.contains("throttleRamp")),
            "throttleRamp should not trigger undefined-field in multi-file setup: {field_names:?}"
        );
    }

    #[gtest]
    fn test_gettable_alias_preserves_typed_nested_state_fields_in_scripted_class() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "cityrp/entities/entities/glide_wheel/init.lua",
            r#"
                ---@class Entity
                local Entity = {}

                ---@return tableof<self>
                function Entity:GetTable() end

                ---@generic T : table
                ---@param metaName `T`
                ---@return T
                function FindMetaTable(metaName) end

                ---@class GlideTraceData
                ---@field start number

                ---@class GlideWheelState
                ---@field traceData GlideTraceData

                local getTable = FindMetaTable("Entity").GetTable

                function ENT:Initialize()
                    ---@type GlideWheelState
                    self.state = {
                        traceData = {
                            start = 1,
                        },
                    }
                end

                function ENT:Think(selfTbl)
                    selfTbl = selfTbl or getTable(self)
                    local traceData = selfTbl.state.traceData
                    return traceData.start
                end
            "#,
        );

        let expected_state = ws.ty("GlideWheelState");
        let expected_trace = ws.ty("GlideTraceData");
        assert_eq!(
            index_expr_type(&mut ws, file_id, "selfTbl.state"),
            expected_state
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "selfTbl.state.traceData"),
            expected_trace
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let messages: Vec<_> = diagnostics
            .iter()
            .filter(|diagnostic| diagnostic.code == undefined_field)
            .map(|diagnostic| diagnostic.message.clone())
            .collect();

        assert!(
            !messages.iter().any(|message| {
                message.contains("state")
                    || message.contains("traceData")
                    || message.contains("start")
            }),
            "unexpected UndefinedField diagnostics for nested typed state access: {messages:?}"
        );
    }

    #[gtest]
    fn test_gettable_alias_dynamic_sound_table_named_field_keeps_value_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UncheckedNilAccess);

        let cl_init_path = "cityrp/entities/entities/base_glide/cl_init.lua";
        let cl_init_code = r#"
                ---@class Entity
                local Entity = {}

                ---@return tableof<self>
                function Entity:GetTable() end

                ---@generic T : table
                ---@param metaName `T`
                ---@return T
                function FindMetaTable(metaName) end

                ---@class CSoundPatch
                ---@field Stop fun(self: CSoundPatch)
                ---@field SetSoundLevel fun(self: CSoundPatch, level: number)

                ---@return CSoundPatch
                function CreateSound() end

                local GetTable = FindMetaTable("Entity").GetTable

                function ENT:Initialize()
                    self.sounds = {}
                end

                function ENT:OnEngineStateChange()
                    local snd = self:CreateLoopingSound("start")
                    snd:Stop()
                end

                function ENT:CreateLoopingSound(id)
                    local snd = self.sounds[id]

                    if not snd then
                        snd = CreateSound()
                        snd:SetSoundLevel(70)
                        self.sounds[id] = snd
                    end

                    return snd
                end

                function ENT:InternalDeactivateSounds()
                    local sounds = self.sounds

                    for k, snd in pairs(sounds) do
                        snd:Stop()
                        sounds[k] = nil
                    end
                end

                function ENT:InternalUpdateFeatures()
                    local selfTbl = GetTable(self)
                    local sounds = selfTbl.sounds
                    local calmWaterPreview = sounds.calmWater

                    if sounds.start then
                        local guardedStart = sounds.start
                        sounds.start:Stop()
                        sounds.start = nil
                    end

                    if sounds.calmWater then
                        local guardedCalmWater = sounds.calmWater
                        sounds.calmWater:Stop()
                    end
                end
            "#;
        let file_id = ws.def_file(cl_init_path, cl_init_code);

        ws.def_file(
            "cityrp/entities/entities/base_glide/cl_water.lua",
            r#"
                function ENT:UpdateWaterSounds()
                    local sounds = self.sounds
                    local snd = self:CreateLoopingSound("calmWater")
                    snd:Stop()

                    if sounds.calmWater then
                        sounds.calmWater:Stop()
                        sounds.calmWater = nil
                    end
                end
            "#,
        );

        let sounds_ty = index_expr_type(&mut ws, file_id, "selfTbl.sounds");
        let sounds_ty_text = ws.humanize_type_detailed(sounds_ty.clone());
        assert!(
            sounds_ty_text.contains("[dynamic]: CSoundPatch"),
            "expected GetTable(self).sounds to preserve dynamic sound table type, got {:?}",
            sounds_ty
        );

        let start_ty = local_name_type(&mut ws, file_id, "guardedStart");
        assert_eq!(
            ws.humanize_type(start_ty.clone()),
            "CSoundPatch",
            "expected sounds.start to use dynamic sound value type, got {:?}",
            start_ty
        );

        let calm_water_preview_ty = local_name_type(&mut ws, file_id, "calmWaterPreview");
        assert_eq!(
            ws.humanize_type(calm_water_preview_ty.clone()),
            "CSoundPatch",
            "expected cross-file sounds.calmWater preview to use dynamic sound value type, got {:?}",
            calm_water_preview_ty
        );

        let guarded_calm_water_ty = local_name_type(&mut ws, file_id, "guardedCalmWater");
        assert_eq!(
            ws.humanize_type(guarded_calm_water_ty.clone()),
            "CSoundPatch",
            "expected cross-file guarded sounds.calmWater to use dynamic sound value type, got {:?}",
            guarded_calm_water_ty
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let unchecked_nil_access = Some(NumberOrString::String(
            DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
        ));
        let messages: Vec<_> = diagnostics
            .iter()
            .filter(|diagnostic| diagnostic.code == unchecked_nil_access)
            .map(|diagnostic| diagnostic.message.clone())
            .collect();

        assert!(
            !messages
                .iter()
                .any(|message| message.contains("sounds.start")),
            "sounds.start should not report unchecked-nil-access when guarded: {messages:?}"
        );
        assert!(
            !messages
                .iter()
                .any(|message| message.contains("sounds.calmWater")),
            "sounds.calmWater should not report unchecked-nil-access when guarded: {messages:?}"
        );
    }

    #[gtest]
    fn test_gettable_alias_uses_shadowed_self_argument_type_instead_of_receiver() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "cityrp/entities/entities/glide_wheel/init.lua",
            r#"
                ---@class Entity
                local Entity = {}

                ---@return tableof<self>
                function Entity:GetTable() end

                ---@generic T : table
                ---@param metaName `T`
                ---@return T
                function FindMetaTable(metaName) end

                ---@class GlideWheelState
                ---@field traceData table

                ---@class ShadowedSelfTable
                ---@field other number

                local getTable = FindMetaTable("Entity").GetTable

                function ENT:Initialize()
                    ---@type GlideWheelState
                    self.state = {
                        traceData = {},
                    }
                end

                function ENT:Think()
                    ---@type ShadowedSelfTable
                    local self = {
                        other = 1,
                    }

                    local shadowTbl = getTable(self)
                    local keep = shadowTbl.other
                    local notReceiverState = shadowTbl.state
                end
            "#,
        );

        assert_eq!(
            index_expr_type(&mut ws, file_id, "shadowTbl.other"),
            ws.ty("number")
        );
        assert_eq!(
            index_expr_type(&mut ws, file_id, "shadowTbl.state"),
            LuaType::Nil
        );
    }

    #[gtest]
    fn test_gettable_alias_or_assignment_preserves_tableof_self_for_nullable_table_param() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UncheckedNilAccess);

        let file_id = ws.def_file(
            "cityrp/entities/entities/base_glide/sv_input.lua",
            r#"
                ---@class Entity
                local Entity = {}

                ---Returns a table containing all key-value pairs stored on this entity's Lua table.
                ---@return tableof<self>
                function Entity:GetTable() end

                ---@generic T : table
                ---@param metaName `T`
                ---@return T
                function FindMetaTable(metaName) end

                ---@class base_glide : Entity
                local ENT = {}

                local getTable = FindMetaTable("Entity").GetTable

                function ENT:Initialize()
                    self.inputFloats = {
                        {
                            1.0,
                        },
                    }
                end

                ---@param seatIndex number
                ---@param action string
                ---@param entTbl table|nil
                function ENT:GetInputFloat(seatIndex, action, entTbl)
                    entTbl = entTbl or getTable(self)

                    local floats = entTbl.inputFloats[seatIndex]
                    return floats[action]
                end
            "#,
        );

        let ent_tbl_assignment_type = assign_value_type(&mut ws, file_id, "entTbl");
        let ent_tbl_type = index_expr_prefix_type(&mut ws, file_id, "entTbl.inputFloats");
        let input_floats_type = index_expr_type(&mut ws, file_id, "entTbl.inputFloats");

        assert_that!(
            ws.humanize_type_detailed(ent_tbl_assignment_type).as_str(),
            eq("(table|tableof<base_glide>)"),
            "the raw `entTbl or getTable(self)` assignment should still include the tableof<self> branch before assignment-flow narrowing"
        );
        assert_that!(
            ws.humanize_type_detailed(ent_tbl_type).as_str(),
            eq("tableof<base_glide>"),
            "the local should keep the GetTable(self) tableof<self> type after `entTbl = entTbl or getTable(self)`"
        );
        // The shaped sequential literal `{ { 1.0 } }` is modeled as a dynamic
        // table (TableConst) with an integer member `[1]` holding the inner row,
        // rather than the old immutable nested-tuple `((1.0))`. The detailed
        // rendering preserves that rich shape instead of degrading to a generic
        // `table`, which is the property this test guards.
        assert_that!(
            ws.humanize_type_detailed(input_floats_type).as_str(),
            eq("{\n    [1]: (1.0),\n}"),
            "entTbl.inputFloats should keep the scripted-class field shape instead of degrading to generic table access"
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let unchecked_nil_access = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code == Some(NumberOrString::String("unchecked-nil-access".to_string()))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();

        assert_that!(
            unchecked_nil_access,
            is_empty(),
            "entTbl.inputFloats[seatIndex] should not report unchecked-nil-access after the GetTable(self) fallback"
        );
    }

    #[gtest]
    fn test_gettable_alias_or_assignment_does_not_collapse_when_using_different_expression() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "cityrp/entities/entities/base_glide/sv_input.lua",
            r#"
                ---@class Entity
                local Entity = {}

                ---Returns a table containing all key-value pairs stored on this entity's Lua table.
                ---@return tableof<self>
                function Entity:GetTable() end

                ---@generic T : table
                ---@param metaName `T`
                ---@return T
                function FindMetaTable(metaName) end

                ---@class base_glide : Entity
                local ENT = {}

                local getTable = FindMetaTable("Entity").GetTable

                function ENT:Initialize()
                    self.inputFloats = {
                        {
                            1.0,
                        },
                    }
                end

                ---@return table|nil
                local function getPlainTable() end

                ---@param seatIndex number
                ---@param action string
                ---@param entTbl table|nil
                function ENT:GetInputFloat(seatIndex, action, entTbl)
                    entTbl = getPlainTable() or getTable(self)

                    local floats = entTbl.inputFloats[seatIndex]
                    return floats[action]
                end
            "#,
        );

        let ent_tbl_type = index_expr_prefix_type(&mut ws, file_id, "entTbl.inputFloats");

        assert_that!(
            ws.humanize_type_detailed(ent_tbl_type).as_str(),
            eq("(table|tableof<base_glide>)"),
            "should NOT collapse table|tableof<base_glide> since getPlainTable() is not the same variable"
        );
    }

    #[test]
    fn test_dynamic_field_table_typed_in_class_file() {
        // When selfTbl is typed as `table` (e.g. from Entity:GetTable()),
        // dynamic field assignments in gmod class files should still be indexed
        // under the class type.
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_file(
            "lua/entities/base_glide_car/shared.lua",
            r#"
                ---@class base_glide_car : Entity
                local ENT = {}
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/base_glide_car/sv_braking.lua",
            r#"
                ---@class base_glide_car
                local ENT = {}

                ---@return tableof<self>
                local function getTable(e) return {} end

                function ENT:BrakeInit()
                    local selfTbl = getTable(self)
                    selfTbl.frontBrake = 0
                    selfTbl.rearBrake = 0
                end

                function ENT:GetBrakes()
                    return self.frontBrake + self.rearBrake
                end
            "#,
        );

        let result = ws.analysis.diagnose_file(file_id, CancellationToken::new());
        let diags: Vec<_> = result
            .unwrap_or_default()
            .into_iter()
            .filter(|d| {
                d.code
                    == Some(lsp_types::NumberOrString::String(
                        "undefined-field".to_string(),
                    ))
            })
            .collect();

        let field_names: Vec<String> = diags.iter().map(|d| d.message.clone()).collect();

        assert!(
            !field_names
                .iter()
                .any(|m| m.contains("frontBrake") || m.contains("rearBrake")),
            "frontBrake/rearBrake should not trigger undefined-field when assigned via table-typed selfTbl in class file: {field_names:?}"
        );
    }

    #[gtest]
    fn test_numeric_for_index_expr_on_inferred_ent_weapons_table() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.enable_check(DiagnosticCode::UncheckedNilAccess);

        ws.def_file(
            "lua/entities/base_glide/shared.lua",
            r#"
                ---@class base_glide : Entity
                local ENT = {}
            "#,
        );

        let file_id = ws.def_file(
            "lua/entities/base_glide/sv_weapons.lua",
            r#"
                ---@class base_glide
                local ENT = {}

                local registry = {
                    base = {
                        Initialize = function(self) end,
                        OnRemove = function(self) end,
                    }
                }

                local function CreateVehicleWeapon(className, data)
                    local class = registry[className]
                    return setmetatable(data or {}, { __index = class })
                end

                function ENT:CreateWeapon(className, data)
                    local weapon = CreateVehicleWeapon(className, data)
                    local index = (self.weaponCount or 0) + 1

                    self.weaponCount = index
                    self.weapons = self.weapons or {}
                    self.weapons[index] = weapon
                    weapon:Initialize()
                end

                function ENT:ClearWeapons()
                    local myWeapons = self.weapons
                    if not myWeapons then return end

                    for i = #myWeapons, 1, -1 do
                        myWeapons[i]:OnRemove()
                        myWeapons[i] = nil
                    end
                end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        let field_names: Vec<String> = diagnostics
            .iter()
            .filter(|d| d.code == Some(NumberOrString::String("undefined-field".to_string())))
            .map(|d| d.message.clone())
            .collect();

        assert!(
            !field_names.iter().any(|m| m.contains("`[i]`")),
            "numeric for index into inferred ENT weapons table should not trigger undefined-field: {field_names:?}"
        );

        let unchecked_nil_accesses: Vec<String> = diagnostics
            .iter()
            .filter(|d| {
                d.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
                    ))
            })
            .map(|d| d.message.clone())
            .collect();

        assert!(
            unchecked_nil_accesses.is_empty(),
            "numeric for index into inferred ENT weapons table should not trigger unchecked-nil-access: {unchecked_nil_accesses:?}"
        );
    }

    #[gtest]
    fn test_gmod_vehicle_seat_table_index_is_deterministic_for_self_and_gettable_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.strict.array_index = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "annotations/vehicle.lua",
            r#"
                ---@class Entity
                local Entity = {}

                ---@return tableof<self>
                function Entity:GetTable() end

                ---@class Vehicle : Entity
                local Vehicle = {}

                ---@return Entity
                function Vehicle:GetDriver() end

                ---@class prop_vehicle_prisoner_pod : Vehicle

                ---@class NotEntity
                local NotEntity = {}

                ---@return table
                function NotEntity:GetTable() end
            "#,
        );

        ws.def_file(
            "lua/entities/base_glide/shared.lua",
            r#"
                ---@class base_glide : Entity
                local ENT = {}
            "#,
        );

        let init_code = r#"
            ---@class base_glide
            local ENT = {}

            ---@type Entity
            local EntityMeta = {}
            local getTable = EntityMeta.GetTable
            ---@type NotEntity
            local NotEntityMeta = {}
            local nonEntityGetTable = NotEntityMeta.GetTable
            ---@return table
            local function makePlainTable() end

            function ENT:Initialize()
                self.seats = {}
            end

            function ENT:Use()
                local earlyDriverSeatSelf = self.seats[1]
            end

            ---@param index integer
            function ENT:CreateSeat(index)
                ---@type prop_vehicle_prisoner_pod
                local seat
                self.seats[index] = seat
            end

            function ENT:Think()
                local selfTbl = getTable(self)
                ---@type table
                local unrelated = {}
                local unrelatedSeats = unrelated.seats
                if #selfTbl.seats > 0 then
                    local driverSeatAlias = selfTbl.seats[1]
                    local driverSeatSelf = self.seats[1]
                    local driver = IsValid(driverSeatAlias) and driverSeatAlias:GetDriver() or NULL
                end
                if #selfTbl.seats > 0 then
                    local driverSeatSelfOnly = self.seats[1]
                    local driver = IsValid(driverSeatSelfOnly) and driverSeatSelfOnly:GetDriver() or NULL
                end
                local nonEntityTbl = nonEntityGetTable(self)
                local nonEntitySeats = nonEntityTbl.seats
                local reassignedTbl = getTable(self)
                reassignedTbl = makePlainTable()
                local reassignedSeats = reassignedTbl.seats
                do
                    ---@type table
                    local selfTbl = {}
                    local namedSelfTblSeats = selfTbl.seats
                end
            end
        "#;

        let file_id = ws.def_file("lua/entities/base_glide/init.lua", init_code);
        let expected = ws.ty("prop_vehicle_prisoner_pod");
        let expected_seats = ws.ty("prop_vehicle_prisoner_pod[]");

        let alias_seats_type = index_expr_type(&mut ws, file_id, "selfTbl.seats");
        let self_seats_type = index_expr_type(&mut ws, file_id, "self.seats");
        let expected_seats_display = "{\n    prop_vehicle_prisoner_pod,\n}";

        assert_that!(
            ws.check_type(&alias_seats_type, &expected_seats),
            eq(true),
            "selfTbl.seats should be a prop_vehicle_prisoner_pod array, got {}",
            ws.humanize_type_detailed(alias_seats_type.clone())
        );
        let alias_seats_display = ws.humanize_type_detailed(alias_seats_type.clone());
        assert_that!(alias_seats_display.as_str(), eq(expected_seats_display));
        assert_that!(
            ws.check_type(&self_seats_type, &expected_seats),
            eq(true),
            "self.seats should be a prop_vehicle_prisoner_pod array, got {}",
            ws.humanize_type_detailed(self_seats_type.clone())
        );
        let self_seats_display = ws.humanize_type_detailed(self_seats_type.clone());
        assert_that!(self_seats_display.as_str(), eq(expected_seats_display));

        let alias_type = local_name_type(&mut ws, file_id, "driverSeatAlias");
        let self_type = local_name_type(&mut ws, file_id, "driverSeatSelf");
        let alias_expr_type = local_assignment_value_type(&mut ws, file_id, "driverSeatAlias");
        let self_expr_type = local_assignment_value_type(&mut ws, file_id, "driverSeatSelf");
        let self_only_type = local_name_type(&mut ws, file_id, "driverSeatSelfOnly");
        let self_only_expr_type =
            local_assignment_value_type(&mut ws, file_id, "driverSeatSelfOnly");
        let early_self_type = local_name_type(&mut ws, file_id, "earlyDriverSeatSelf");
        let unrelated_type = local_name_type(&mut ws, file_id, "unrelatedSeats");
        let named_self_tbl_type = local_name_type(&mut ws, file_id, "namedSelfTblSeats");
        let non_entity_get_table_type = local_name_type(&mut ws, file_id, "nonEntitySeats");
        let reassigned_get_table_type = local_name_type(&mut ws, file_id, "reassignedSeats");
        let expected_driver_seat_display = "prop_vehicle_prisoner_pod";

        assert_that!(
            ws.check_type(&alias_type, &expected),
            eq(true),
            "selfTbl.seats[1] should be prop_vehicle_prisoner_pod after the length guard, got {}",
            ws.humanize_type_detailed(alias_type.clone())
        );
        let alias_display = ws.humanize_type(alias_type.clone());
        assert_that!(alias_display.as_str(), eq(expected_driver_seat_display));
        assert_that!(
            ws.humanize_type(alias_expr_type).as_str(),
            eq(expected_driver_seat_display),
            "selfTbl.seats[1] expression should match hover RHS inference"
        );
        assert_that!(
            ws.check_type(&expected, &alias_type),
            eq(true),
            "selfTbl.seats[1] should not include stale any/table members, got {}",
            ws.humanize_type_detailed(alias_type)
        );
        assert_that!(
            ws.check_type(&self_type, &expected),
            eq(true),
            "self.seats[1] should be prop_vehicle_prisoner_pod after the length guard, got {}",
            ws.humanize_type_detailed(self_type.clone())
        );
        let self_display = ws.humanize_type(self_type.clone());
        assert_that!(self_display.as_str(), eq(expected_driver_seat_display));
        assert_that!(
            ws.humanize_type(self_expr_type).as_str(),
            eq(expected_driver_seat_display),
            "self.seats[1] expression should match hover RHS inference"
        );
        assert_that!(
            ws.check_type(&expected, &self_type),
            eq(true),
            "self.seats[1] should not collapse to nil, got {}",
            ws.humanize_type_detailed(self_type)
        );
        assert_that!(
            ws.humanize_type(self_only_type).as_str(),
            eq(expected_driver_seat_display),
            "self.seats[1] should work when it is the only driverSeat assignment"
        );
        assert_that!(
            ws.humanize_type(self_only_expr_type).as_str(),
            eq(expected_driver_seat_display),
            "self.seats[1] RHS hover type should work without a sibling selfTbl.seats[1] expression"
        );
        assert_that!(
            ws.humanize_type(early_self_type).as_str(),
            eq(expected_driver_seat_display),
            "an early self.seats[1] read must not remain cached as nil before later seat writes are analyzed"
        );
        let unrelated_display = ws.humanize_type(unrelated_type);
        assert_that!(
            unrelated_display.as_str(),
            eq("any?"),
            "plain tables unrelated to Entity:GetTable(self) must not inherit scripted-class fields"
        );
        let named_self_tbl_display = ws.humanize_type(named_self_tbl_type);
        assert_that!(
            named_self_tbl_display.as_str(),
            eq("any?"),
            "a table named selfTbl must not inherit scripted-class fields unless it comes from Entity:GetTable(self)"
        );
        let non_entity_get_table_display = ws.humanize_type(non_entity_get_table_type);
        assert_that!(
            non_entity_get_table_display.as_str(),
            eq("any?"),
            "a non-Entity GetTable(self) alias must not inherit scripted-class fields"
        );
        let reassigned_get_table_display = ws.humanize_type_detailed(reassigned_get_table_type);
        assert_that!(
            reassigned_get_table_display.as_str(),
            eq("any?"),
            "a reassigned GetTable(self) alias must not keep scripted-class field provenance"
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let unchecked_nil_access = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code == Some(NumberOrString::String("unchecked-nil-access".to_string()))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();

        assert_that!(
            unchecked_nil_access,
            is_empty(),
            "IsValid(driverSeatAlias) should narrow the indexed seat receiver"
        );
    }

    #[gtest]
    fn test_gmod_vehicle_seat_table_index_is_same_after_batch_load_and_touch() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.strict.array_index = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let annotations_code = r#"
            ---@class Entity
            local Entity = {}

            ---@return tableof<self>
            function Entity:GetTable() end
            ---@generic T : table
            ---@param metaName `T`
            ---@return (definition) T
            function FindMetaTable(metaName) end

            ---@class Vehicle : Entity
            local Vehicle = {}

            ---@return Entity
            function Vehicle:GetDriver() end

            ---@class prop_vehicle_prisoner_pod : Vehicle

            ---@return table
            function Entity:GetTable() end
        "#;

        let shared_code = r#"
            ---@class base_glide : Entity
            local ENT = {}
        "#;

        let cl_init_code = r#"
            function ENT:RefreshSeats()
                local seats = {}
                self.seats = table.Reverse(seats)
            end

            function ENT:OnRemove()
                self.seats = nil
            end
        "#;

        let init_path = "lua/entities/base_glide/init.lua";
        let init_code = r#"
            ---@class base_glide
            local ENT = {}

            local EntityMeta = FindMetaTable("Entity")
            local getTable = EntityMeta.GetTable

            function ENT:Initialize()
                self.seats = self.seats or {}
            end

            function ENT:Use()
                local earlyDriverSeatSelf = self.seats[1]
            end

            ---@param index integer
            function ENT:CreateSeat(index)
                ---@type prop_vehicle_prisoner_pod
                local seat
                self.seats[index] = seat
            end

            function ENT:Think()
                local selfTbl = getTable(self)
                if #selfTbl.seats > 0 then
                    local driverSeatAlias = selfTbl.seats[1]
                    local driverSeatSelf = self.seats[1]
                    local driver = IsValid(driverSeatAlias) and driverSeatAlias:GetDriver() or NULL
                end
            end
        "#;

        ws.def_files(vec![
            ("annotations/vehicle.lua", annotations_code),
            ("lua/entities/base_glide/cl_init.lua", cl_init_code),
            ("lua/entities/base_glide/shared.lua", shared_code),
            (init_path, init_code),
        ]);
        let init_uri = ws.virtual_url_generator.new_uri(init_path);
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&init_uri)
            .expect("expected init file id");

        let expected = ws.ty("prop_vehicle_prisoner_pod");
        let expected_seats_display = "{\n    prop_vehicle_prisoner_pod,\n}";

        let alias_seats_initial = index_expr_type(&mut ws, file_id, "selfTbl.seats");
        let alias_initial = local_name_type(&mut ws, file_id, "driverSeatAlias");
        let self_initial = local_name_type(&mut ws, file_id, "driverSeatSelf");
        let self_expr_initial = local_assignment_value_type(&mut ws, file_id, "driverSeatSelf");
        let early_self_initial = local_name_type(&mut ws, file_id, "earlyDriverSeatSelf");

        assert_that!(
            ws.humanize_type_detailed(alias_seats_initial).as_str(),
            eq(expected_seats_display),
            "cold batch load should not produce stale table unions for selfTbl.seats"
        );
        assert_that!(
            ws.check_type(&alias_initial, &expected),
            eq(true),
            "cold batch load should type selfTbl.seats[1] as the vehicle seat"
        );
        assert_that!(
            ws.check_type(&self_initial, &expected),
            eq(true),
            "cold batch load should type self.seats[1] as the vehicle seat"
        );
        assert_that!(
            ws.humanize_type(self_expr_initial).as_str(),
            eq("prop_vehicle_prisoner_pod"),
            "cold batch load should type self.seats[1] RHS for hover"
        );
        assert_that!(
            ws.humanize_type(early_self_initial).as_str(),
            eq("prop_vehicle_prisoner_pod"),
            "an early self.seats[1] read must be revisited after later seat writes are analyzed"
        );

        ws.analysis
            .update_file_by_uri(&init_uri, Some(format!("{init_code}\n")))
            .map(|(id, _)| id)
            .expect("expected touched init file id");

        let alias_seats_after_touch = index_expr_type(&mut ws, file_id, "selfTbl.seats");
        let alias_after_touch = local_name_type(&mut ws, file_id, "driverSeatAlias");
        let self_after_touch = local_name_type(&mut ws, file_id, "driverSeatSelf");
        let self_expr_after_touch = local_assignment_value_type(&mut ws, file_id, "driverSeatSelf");
        let early_self_after_touch = local_name_type(&mut ws, file_id, "earlyDriverSeatSelf");

        assert_that!(
            ws.humanize_type_detailed(alias_seats_after_touch).as_str(),
            eq(expected_seats_display),
            "touching the file should not change selfTbl.seats type"
        );
        assert_that!(ws.check_type(&alias_after_touch, &expected), eq(true));
        assert_that!(ws.check_type(&self_after_touch, &expected), eq(true));
        assert_that!(
            ws.humanize_type(self_expr_after_touch).as_str(),
            eq("prop_vehicle_prisoner_pod"),
            "touching the file should not change self.seats[1] RHS hover type"
        );
        assert_that!(
            ws.humanize_type(early_self_after_touch).as_str(),
            eq("prop_vehicle_prisoner_pod")
        );
    }

    #[gtest]
    fn test_gmod_vehicle_sound_alias_guards_are_same_after_batch_load_and_touch() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedField);

        let annotations_code = r#"
            ---@class Entity
            local Entity = {}

            ---@class CSoundPatch
            local CSoundPatch = {}

            function CSoundPatch:Stop() end
            function CSoundPatch:SetSoundLevel(level) end
            function CSoundPatch:PlayEx(volume, pitch) end
            function CSoundPatch:ChangeVolume(volume) end
            ---@return number
            function CSoundPatch:GetVolume() end

            ---@return CSoundPatch
            function CreateSound(parent, path) end
        "#;

        let base_shared_code = r#"
            ENT.Type = "anim"
        "#;

        let base_cl_init_code = r#"
            function ENT:Initialize()
                self.sounds = {}
            end

            function ENT:OnEngineStateChange()
                local snd = self:CreateLoopingSound("start", "start.wav", 70, self)
                snd:PlayEx(1, 100)
            end

            function ENT:CreateLoopingSound(id, path, level, parent)
                local snd = self.sounds[id]

                if not snd then
                    snd = CreateSound(parent or self, path)
                    snd:SetSoundLevel(level)
                    self.sounds[id] = snd
                end

                return snd
            end

            function ENT:InternalDeactivateSounds()
                local sounds = self.sounds

                for k, snd in pairs(sounds) do
                    snd:Stop()
                    sounds[k] = nil
                end
            end
        "#;

        let car_shared_code = r#"
            ENT.Type = "anim"
            ENT.Base = "base_glide"
            ENT.StopStartTailOnInput = false
            ENT.HornSound = "horn.wav"
        "#;

        let car_path = "lua/entities/base_glide_car/cl_init.lua";
        let car_code = r#"
            function ENT:OnUpdateSounds()
                local sounds = self.sounds
                local dt = 0
                local isHonking = false

                if self.StopStartTailOnInput and sounds.startTail then
                    sounds.startTail:Stop()
                    sounds.startTail = nil
                end

                if isHonking and self.HornSound and self.HornSound ~= "" then
                    if sounds.horn then
                        sounds.horn:ChangeVolume(1)
                    else
                        local snd = self:CreateLoopingSound("horn", self.HornSound, 85, self)
                        snd:PlayEx(1, 100)
                    end
                elseif sounds.horn then
                    if sounds.horn:GetVolume() > 0 then
                        sounds.horn:ChangeVolume(sounds.horn:GetVolume() - dt * 8)
                    else
                        sounds.horn:Stop()
                        sounds.horn = nil
                    end
                end
            end
        "#;

        ws.def_files(vec![
            ("annotations/sound.lua", annotations_code),
            ("lua/entities/base_glide/shared.lua", base_shared_code),
            ("lua/entities/base_glide/cl_init.lua", base_cl_init_code),
            ("lua/entities/base_glide_car/shared.lua", car_shared_code),
            (car_path, car_code),
        ]);
        let car_uri = ws.virtual_url_generator.new_uri(car_path);
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&car_uri)
            .expect("expected car cl_init file id");

        let initial_sounds_type = local_name_type(&mut ws, file_id, "sounds");
        let initial_sounds_display = ws.humanize_type_detailed(initial_sounds_type);
        assert_that!(
            initial_sounds_display.as_str(),
            contains_substring("CSoundPatch"),
            "cold batch load should type the sounds alias from dynamic sound assignments"
        );
        assert!(
            !initial_sounds_display.contains("horn")
                && !initial_sounds_display.contains("startTail")
                && !initial_sounds_display.contains(": nil"),
            "cleanup-only sound fields should not pollute the cold sounds alias hover type: {initial_sounds_display}"
        );

        let initial_diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let initial_undefined_fields = initial_diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code == Some(NumberOrString::String("undefined-field".to_string()))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();
        assert_that!(
            initial_undefined_fields,
            is_empty(),
            "guarded sound fields should not produce undefined-field diagnostics on cold batch load"
        );

        ws.analysis
            .update_file_by_uri(&car_uri, Some(format!("{car_code}\n")))
            .map(|(id, _)| id)
            .expect("expected touched car cl_init file id");

        let touched_sounds_type = local_name_type(&mut ws, file_id, "sounds");
        let touched_sounds_display = ws.humanize_type_detailed(touched_sounds_type);
        assert_that!(
            touched_sounds_display.as_str(),
            eq(initial_sounds_display.as_str()),
            "touching the file should not change the sounds alias hover type"
        );

        let touched_diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let touched_undefined_fields = touched_diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code == Some(NumberOrString::String("undefined-field".to_string()))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();
        assert_that!(
            touched_undefined_fields,
            is_empty(),
            "guarded sound fields should not produce undefined-field diagnostics after touching the file"
        );
    }

    #[gtest]
    fn test_gmod_vehicle_sound_guarded_starttail_call_has_no_unchecked_nil_and_non_any_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UncheckedNilAccess);

        let annotations_code = r#"
            ---@class Entity
            local Entity = {}

            ---@class CSoundPatch
            local CSoundPatch = {}

            function CSoundPatch:Stop() end
            function CSoundPatch:SetSoundLevel(level) end
            function CSoundPatch:PlayEx(volume, pitch) end

            ---@return CSoundPatch
            function CreateSound(parent, path) end

            ---@return string
            function GetDynamicSoundId() end
        "#;

        let base_shared_code = r#"
            ENT.Type = "anim"
        "#;

        let base_cl_init_code = r#"
            function ENT:Initialize()
                self.sounds = {}
            end

            function ENT:OnEngineStateChange()
                local snd = self:CreateLoopingSound("start", "start.wav", 70, self)
                snd:PlayEx(1, 100)

                local dynamicId = GetDynamicSoundId()
                local dynamicSound = self:CreateLoopingSound(dynamicId, "dynamic.wav", 70, self)
                dynamicSound:PlayEx(1, 100)
            end

            function ENT:CreateLoopingSound(id, path, level, parent)
                local snd = self.sounds[id]

                if not snd then
                    snd = CreateSound(parent or self, path)
                    snd:SetSoundLevel(level)
                    self.sounds[id] = snd
                end

                return snd
            end

            function ENT:InternalDeactivateSounds()
                local sounds = self.sounds

                for k, snd in pairs(sounds) do
                    snd:Stop()
                    sounds[k] = nil
                end
            end
        "#;

        let car_shared_code = r#"
            ENT.Type = "anim"
            ENT.Base = "base_glide"
            ENT.StopStartTailOnInput = false
            ENT.HornSound = "horn.wav"
        "#;

        let car_path = "lua/entities/base_glide_car/cl_init.lua";
        let car_code = r#"
            function ENT:OnUpdateSounds()
                local sounds = self.sounds
                local dt = 0
                local isHonking = false
                local startTailPreview = sounds.startTail

                if self.StopStartTailOnInput and sounds.startTail then
                    local guardedStartTail = sounds.startTail
                    guardedStartTail:Stop()
                    sounds.startTail:Stop()
                    sounds["startTail"] = nil
                end

                if isHonking and self.HornSound and self.HornSound ~= "" then
                    if sounds.horn then
                        sounds.horn:ChangeVolume(1)
                    else
                        local snd = self:CreateLoopingSound("horn", self.HornSound, 85, self)
                        snd:PlayEx(1, 100)
                    end
                elseif sounds.horn then
                    if sounds.horn:GetVolume() > 0 then
                        sounds.horn:ChangeVolume(sounds.horn:GetVolume() - dt * 8)
                    else
                        sounds.horn:Stop()
                        sounds.horn = nil
                    end
                end
            end
        "#;

        ws.def_files(vec![
            ("annotations/sound.lua", annotations_code),
            ("lua/entities/base_glide/shared.lua", base_shared_code),
            ("lua/entities/base_glide/cl_init.lua", base_cl_init_code),
            ("lua/entities/base_glide_car/shared.lua", car_shared_code),
            (car_path, car_code),
        ]);

        let car_uri = ws.virtual_url_generator.new_uri(car_path);
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&car_uri)
            .expect("expected car cl_init file id");

        let start_tail_type = index_expr_type(&mut ws, file_id, "sounds.startTail");
        let start_tail_display = ws.humanize_type_detailed(start_tail_type);
        assert_that!(
            start_tail_display.as_str(),
            contains_substring("CSoundPatch"),
            "sounds.startTail should keep inferred sound patch type from dynamic map indexing"
        );
        assert_that!(
            start_tail_display.contains("any"),
            eq(false),
            "sounds.startTail should not widen to any"
        );
        let sounds_type = local_name_type(&mut ws, file_id, "sounds");
        let sounds_display = ws.humanize_type_detailed(sounds_type);
        assert_that!(
            sounds_display.as_str(),
            contains_substring("CSoundPatch"),
            "sounds alias should keep inferred CSoundPatch map value type"
        );
        let preview_start_tail_type = local_name_type(&mut ws, file_id, "startTailPreview");
        let preview_start_tail_display = ws.humanize_type_detailed(preview_start_tail_type);
        assert_that!(
            preview_start_tail_display.as_str(),
            contains_substring("CSoundPatch"),
            "unguarded sounds.startTail access should use map value type"
        );
        assert_that!(
            preview_start_tail_display.contains("any"),
            eq(false),
            "unguarded sounds.startTail access should not widen to any"
        );

        let guarded_start_tail_type = local_name_type(&mut ws, file_id, "guardedStartTail");
        let guarded_start_tail_display = ws.humanize_type_detailed(guarded_start_tail_type);
        assert_that!(
            guarded_start_tail_display.as_str(),
            contains_substring("CSoundPatch"),
            "guarded local alias should preserve concrete sound patch type"
        );
        assert_that!(
            guarded_start_tail_display.contains("any"),
            eq(false),
            "guarded local alias should not widen to any"
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let unchecked_nil_diagnostics = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
                    ))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();

        assert_that!(
            unchecked_nil_diagnostics,
            is_empty(),
            "guarded sounds.startTail call should not report unchecked-nil-access"
        );
    }

    #[gtest]
    fn test_gmod_vehicle_sound_guarded_turbo_call_has_no_unchecked_nil_and_non_any_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UncheckedNilAccess);

        let annotations_code = r#"
            ---@class Entity

            ---@class CSoundPatch
            local CSoundPatch = {}

            function CSoundPatch:Stop() end
            function CSoundPatch:ChangeVolume(volume) end

            ---@return CSoundPatch
            function CreateSound(parent, path) end
        "#;

        let base_cl_init_code = r#"
            function ENT:Initialize()
                self.sounds = {}
            end

            function ENT:CreateLoopingSound(id, path, level, parent)
                local snd = self.sounds[id]

                if not snd then
                    snd = CreateSound(parent or self, path)
                    self.sounds[id] = snd
                end

                return snd
            end
        "#;

        let car_path = "lua/entities/base_glide_car/cl_init.lua";
        let car_code = r#"
            function ENT:Initialize()
                self.BaseClass.Initialize(self)
                self:CreateLoopingSound("turbo", "turbo.wav", 70, self)
            end

            function ENT:OnUpdateSounds()
                local sounds = self.sounds

                if sounds.turbo then
                    sounds.turbo:Stop()
                    sounds.turbo:ChangeVolume(0.5)
                end
            end
        "#;

        ws.def_files(vec![
            ("annotations/sound.lua", annotations_code),
            ("lua/entities/base_glide/shared.lua", r#"ENT.Type = "anim""#),
            ("lua/entities/base_glide/cl_init.lua", base_cl_init_code),
            (
                "lua/entities/base_glide_car/shared.lua",
                r#"ENT.Type = "anim"
                ENT.Base = "base_glide""#,
            ),
            (car_path, car_code),
        ]);

        let car_uri = ws.virtual_url_generator.new_uri(car_path);
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&car_uri)
            .expect("expected car cl_init file id");

        let turbo_type = index_expr_type(&mut ws, file_id, "sounds.turbo");
        let turbo_display = ws.humanize_type_detailed(turbo_type);
        assert_that!(
            turbo_display.as_str(),
            contains_substring("CSoundPatch"),
            "guarded sounds.turbo access should use inferred dynamic sound patch type"
        );
        assert_that!(
            turbo_display.contains("any"),
            eq(false),
            "guarded sounds.turbo access should not widen to any"
        );

        let unchecked_nil_diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
                    ))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();

        assert_that!(
            unchecked_nil_diagnostics,
            is_empty(),
            "guarded sounds.turbo calls should not report unchecked-nil-access"
        );
    }

    #[gtest]
    fn test_gmod_vehicle_sound_turbo_parameter_from_self_sounds_has_no_unchecked_nil() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UncheckedNilAccess);

        let annotations_code = r#"
            ---@class Entity
            local Entity = {}

            ---@class CSoundPatch
            local CSoundPatch = {}

            function CSoundPatch:Stop() end
            function CSoundPatch:SetSoundLevel(level) end
            function CSoundPatch:PlayEx(volume, pitch) end
            function CSoundPatch:ChangeVolume(volume) end
            function CSoundPatch:ChangePitch(pitch) end

            ---@return CSoundPatch
            function CreateSound(parent, path) end
        "#;

        let base_cl_init_code = r#"
            function ENT:Initialize()
                self.sounds = {}
            end

            function ENT:CreateLoopingSound(id, path, level, parent)
                local snd = self.sounds[id]

                if not snd then
                    snd = CreateSound(parent or self, path)
                    snd:SetSoundLevel(level)
                    self.sounds[id] = snd
                end

                return snd
            end
        "#;

        let car_path = "lua/entities/base_glide_car/cl_init.lua";
        let car_code = r#"
            function ENT:OnUpdateSounds()
                local dt = 0
                self:UpdateTurboSound(self.sounds, dt)
            end

            function ENT:UpdateTurboSound(sounds, dt)
                local hasBoost = true
                local volume = 0.5
                local pitch = 120

                if sounds.turbo then
                    sounds.turbo:Stop()
                    sounds.turbo = nil
                end

                if hasBoost then
                    if sounds.turbo then
                        local guardedTurbo = sounds.turbo
                        sounds.turbo:ChangeVolume(volume)
                        sounds.turbo:ChangePitch(pitch)
                    elseif self.TurboLoopSound ~= "" then
                        local snd = self:CreateLoopingSound("turbo", "turbo.wav", 80, self)
                        snd:PlayEx(volume, pitch)
                    end
                elseif sounds.turbo then
                    sounds.turbo:Stop()
                    sounds.turbo = nil
                end
            end
        "#;

        ws.def_files(vec![
            ("annotations/sound.lua", annotations_code),
            ("lua/entities/base_glide/shared.lua", r#"ENT.Type = "anim""#),
            ("lua/entities/base_glide/cl_init.lua", base_cl_init_code),
            (
                "lua/entities/base_glide_car/shared.lua",
                r#"ENT.Type = "anim"
                ENT.Base = "base_glide"
                ENT.TurboLoopSound = "turbo.wav""#,
            ),
            (car_path, car_code),
        ]);

        let car_uri = ws.virtual_url_generator.new_uri(car_path);
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&car_uri)
            .expect("expected car cl_init file id");

        let guarded_turbo_type = local_name_type(&mut ws, file_id, "guardedTurbo");
        let guarded_turbo_display = ws.humanize_type_detailed(guarded_turbo_type);
        assert_that!(
            guarded_turbo_display.as_str(),
            not(eq("nil")),
            "guarded sounds.turbo should not narrow to only nil"
        );
        assert_that!(
            guarded_turbo_display.contains("nil"),
            eq(false),
            "guarded sounds.turbo should be non-nullable inside the if body"
        );

        let unchecked_nil_diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
                    ))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();

        assert_that!(
            unchecked_nil_diagnostics,
            is_empty(),
            "guarded sounds.turbo calls in UpdateTurboSound should not report unchecked-nil-access"
        );
    }

    #[gtest]
    fn test_gmod_vehicle_sound_unguarded_turbo_parameter_field_reports_unchecked_nil() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UncheckedNilAccess);

        let annotations_code = r#"
            ---@class Entity
            local Entity = {}

            ---@class CSoundPatch
            local CSoundPatch = {}

            function CSoundPatch:Stop() end

            ---@return CSoundPatch
            function CreateSound(parent, path) end
        "#;

        let base_cl_init_code = r#"
            function ENT:Initialize()
                self.sounds = {}
            end

            function ENT:CreateLoopingSound(id, path, level, parent)
                local snd = self.sounds[id]

                if not snd then
                    snd = CreateSound(parent or self, path)
                    self.sounds[id] = snd
                end

                return snd
            end
        "#;

        let car_path = "lua/entities/base_glide_car/cl_init.lua";
        let car_code = r#"
            function ENT:OnUpdateSounds()
                self:StopTurboSound(self.sounds)
            end

            function ENT:StopTurboSound(sounds)
                sounds.turbo = nil
                sounds.turbo:Stop()
            end
        "#;

        ws.def_files(vec![
            ("annotations/sound.lua", annotations_code),
            ("lua/entities/base_glide/shared.lua", r#"ENT.Type = "anim""#),
            ("lua/entities/base_glide/cl_init.lua", base_cl_init_code),
            (
                "lua/entities/base_glide_car/shared.lua",
                r#"ENT.Type = "anim"
                ENT.Base = "base_glide""#,
            ),
            (car_path, car_code),
        ]);

        let car_uri = ws.virtual_url_generator.new_uri(car_path);
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&car_uri)
            .expect("expected car cl_init file id");

        let unchecked_nil_diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
                    ))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();

        assert_that!(
            unchecked_nil_diagnostics,
            contains_each![contains_substring("sounds.turbo may be nil")],
            "unguarded param-rooted sounds.turbo receiver should still report unchecked-nil-access"
        );
    }

    #[test]
    fn test_guarded_dynamic_field_local_alias_matches_rhs_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let consumer_path = "lua/weapons/glide_refueler_base.lua";
        let consumer_code = r#"
            ---@class Angle
            local Angle = {}

            ---@class Entity
            local Entity = {}

            ---@return Angle
            function Entity:GetAngles() end

            ---@param ang Angle
            ---@return Angle
            function Entity:LocalToWorldAngles(ang) end

            ---@class Angle
            ---@return Vector
            function Angle:Forward() end

            ---@return Vector
            function Angle:Up() end

            ---@return Vector
            function Angle:Right() end

            ---@class FillPort
            ---@field worldPos Vector
            ---@field ang Angle

            ---@return FillPort
            local function getPort()
                ---@type FillPort
                local port = { ang = Angle }
                port.worldAng = Entity:LocalToWorldAngles(port.ang)
                return port
            end

            local function draw()
                local port = getPort()
                local veh = Entity
                if not port or not port.worldPos or not port.worldAng then return end

                local pos = port.worldPos
                local vehAng = veh:GetAngles()
                local portAng = port.worldAng
                local normal = portAng:Forward()
                local upAxis = vehAng:Up()
                local rightAxis = vehAng:Right()
                print(pos, vehAng, portAng, normal, upAxis, rightAxis)
            end
        "#;
        let consumer_file = ws.def_file(consumer_path, consumer_code);

        let rhs_type = local_assignment_value_type(&mut ws, consumer_file, "portAng");
        let alias_type = local_name_type(&mut ws, consumer_file, "portAng");
        let pos_type = local_name_type(&mut ws, consumer_file, "pos");
        let veh_ang_type = local_name_type(&mut ws, consumer_file, "vehAng");
        let normal_type = local_name_type(&mut ws, consumer_file, "normal");
        let up_axis_type = local_name_type(&mut ws, consumer_file, "upAxis");
        let right_axis_type = local_name_type(&mut ws, consumer_file, "rightAxis");

        assert_that!(
            ws.humanize_type(rhs_type).as_str(),
            eq("Angle"),
            "port.worldAng RHS should infer as Angle"
        );
        assert_that!(ws.humanize_type(pos_type).as_str(), eq("Vector"));
        assert_that!(ws.humanize_type(veh_ang_type).as_str(), eq("Angle"));
        assert_that!(
            ws.humanize_type(alias_type).as_str(),
            eq("Angle"),
            "local portAng should keep the same Angle type as its RHS"
        );
        assert_that!(ws.humanize_type(normal_type).as_str(), eq("Vector"));
        assert_that!(ws.humanize_type(up_axis_type).as_str(), eq("Vector"));
        assert_that!(ws.humanize_type(right_axis_type).as_str(), eq("Vector"));

        let consumer_uri = ws.virtual_url_generator.new_uri(consumer_path);
        ws.analysis
            .update_file_by_uri(&consumer_uri, Some(format!("{consumer_code}\n")))
            .map(|(id, _)| id)
            .expect("expected touched consumer file id");

        let touched_pos_type = local_name_type(&mut ws, consumer_file, "pos");
        let touched_veh_ang_type = local_name_type(&mut ws, consumer_file, "vehAng");
        let touched_port_ang_type = local_name_type(&mut ws, consumer_file, "portAng");
        let touched_normal_type = local_name_type(&mut ws, consumer_file, "normal");
        let touched_up_axis_type = local_name_type(&mut ws, consumer_file, "upAxis");
        let touched_right_axis_type = local_name_type(&mut ws, consumer_file, "rightAxis");

        assert_that!(
            ws.humanize_type(touched_pos_type).as_str(),
            eq("Vector"),
            "touching the file should not change pos"
        );
        assert_that!(
            ws.humanize_type(touched_veh_ang_type).as_str(),
            eq("Angle"),
            "touching the file should not change vehAng"
        );
        assert_that!(
            ws.humanize_type(touched_port_ang_type).as_str(),
            eq("Angle"),
            "touching the file should not change portAng"
        );
        assert_that!(
            ws.humanize_type(touched_normal_type).as_str(),
            eq("Vector"),
            "touching the file should not change normal"
        );
        assert_that!(
            ws.humanize_type(touched_up_axis_type).as_str(),
            eq("Vector"),
            "touching the file should not change upAxis"
        );
        assert_that!(
            ws.humanize_type(touched_right_axis_type).as_str(),
            eq("Vector"),
            "touching the file should not change rightAxis"
        );
        assert_that!(
            {
                ws.analysis
                    .diagnostic
                    .enable_only(DiagnosticCode::UncheckedNilAccess);
                ws.analysis
                    .diagnose_file(consumer_file, CancellationToken::new())
                    .unwrap_or_default()
                    .iter()
                    .any(|diagnostic| {
                        diagnostic.code
                            == Some(NumberOrString::String(
                                DiagnosticCode::UncheckedNilAccess.get_name().to_string(),
                            ))
                    })
            },
            eq(false),
            "portAng:Forward() should not report unchecked-nil-access"
        );
    }

    #[gtest]
    fn test_scripted_weapon_field_read_unions_assignment_history_in_same_file() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_ids = ws.def_files(vec![
            (
                "lua/autorun/sh_glide.lua",
                r#"
                ---@class Glide
                Glide = Glide or {}
                "#,
            ),
            (
                "lua/weapons/glide_refueler_base.lua",
                r#"
            ---@class Entity
            ---@return Entity
            function Entity:GetParent() end

            ---@class Player: Entity
            ---@return TraceResult
            function Player:GetEyeTrace() end

            ---@class TraceResult
            ---@field Entity Entity

            ---@class ENT: Entity
            ---@class base_glide: ENT
            ---@field IsGlideVehicle boolean
            ---@class base_glide_car: base_glide
            ---@class fl_bmw_i3: base_glide_car

            ---@return Player?
            function SWEP:GetOwner() end

            function SWEP:Deploy()
                Glide.RefuelerHUDWeapon = self
            end

            function SWEP:StartFueling()
                if CLIENT then return end
                local vehicle = nil
                vehicle = select(1, self:GetTargetVehicle())
                if not IsValid(vehicle) then return end
                self.activeVehicle = vehicle
            end

            local function resolveVehicle(ent)
                if not IsValid(ent) then return nil end
                if ent.IsGlideVehicle then return ent end

                local parent = ent:GetParent()
                if IsValid(parent) and parent.IsGlideVehicle then
                    return parent
                end

                return nil
            end

            function SWEP:GetTargetVehicle()
                local owner = self:GetOwner()
                if not IsValid(owner) then return nil, nil end

                local trace = owner:GetEyeTrace()
                local vehicle = resolveVehicle(trace.Entity)
                return vehicle, trace
            end

            ---@realm server
            function SWEP:CancelFueling()
                self.activeVehicle = nil
                if Glide.RefuelerHUDWeapon == self then
                    Glide.RefuelerHUDWeapon = nil
                end
            end

            ---@realm shared
            function SWEP:Holster()
                self.activeVehicle = nil
                if Glide.RefuelerHUDWeapon == self then
                    Glide.RefuelerHUDWeapon = nil
                end
            end

            ---@realm client
            if CLIENT then
                local function draw()
                    local wep = Glide.RefuelerHUDWeapon
                    if not IsValid(wep) then return end

                    local veh = wep.activeVehicle
                end
            end
            "#,
            ),
        ]);
        let file_id = file_ids[1];

        let assigned_member_id = {
            let semantic_model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("expected semantic model");
            let active_vehicle_assignment = semantic_model
                .get_root()
                .descendants::<glua_parser::LuaAssignStat>()
                .find_map(|assign_stat| {
                    let (vars, exprs) = assign_stat.get_var_and_expr_list();
                    vars.iter()
                        .enumerate()
                        .find(|(_, var)| var.syntax().text() == "self.activeVehicle")
                        .and_then(|(idx, var)| {
                            let expr = exprs.get(idx)?;
                            (expr.syntax().text() == "vehicle").then(|| var.clone())
                        })
                })
                .expect("expected self.activeVehicle = vehicle assignment");

            LuaMemberId::new(active_vehicle_assignment.get_syntax_id(), file_id)
        };
        let assigned_type = ws
            .get_db_mut()
            .get_type_index()
            .get_type_cache(&assigned_member_id.into())
            .expect("expected activeVehicle assignment type")
            .as_type()
            .clone();
        let assigned_desc = ws.humanize_type(assigned_type);
        assert_that!(
            assigned_desc.as_str(),
            contains_substring("base_glide"),
            "self.activeVehicle = vehicle cache should keep the resolved guarded vehicle type, got {}",
            assigned_desc
        );
        assert_that!(
            assigned_desc.as_str(),
            not(any!(eq("nil"), eq("any"), eq("unknown"))),
            "self.activeVehicle = vehicle cache should not fossilize a weak early RHS type"
        );

        let rhs_type = local_assignment_value_type(&mut ws, file_id, "veh");
        let rhs_desc = ws.humanize_type(rhs_type);
        assert_that!(
            rhs_desc.as_str(),
            all!(contains_substring("base_glide"), contains_substring("?")),
            "activeVehicle read should union all visible assignments, got {}",
            rhs_desc
        );

        let semantic_decl = {
            let semantic_model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("expected semantic model");
            let active_vehicle_expr = semantic_model
                .get_root()
                .descendants::<glua_parser::LuaIndexExpr>()
                .find(|index_expr| index_expr.syntax().text() == "wep.activeVehicle")
                .expect("expected activeVehicle index expression");
            semantic_model
                .get_semantic_info(active_vehicle_expr.syntax().clone().into())
                .expect("expected semantic info for activeVehicle")
                .semantic_decl
                .expect("expected activeVehicle semantic declaration")
        };
        let decl_type = match semantic_decl {
            crate::LuaSemanticDeclId::Member(member_id) => ws
                .get_db_mut()
                .get_type_index()
                .get_type_cache(&member_id.into())
                .expect("expected member type")
                .as_type()
                .clone(),
            other => panic!("expected member semantic declaration, got {other:?}"),
        };
        let decl_desc = ws.humanize_type(decl_type);
        assert_that!(
            decl_desc.as_str(),
            not(eq("nil")),
            "activeVehicle semantic declaration should not point at a nil-only assignment"
        );

        let veh_type = local_name_type(&mut ws, file_id, "veh");
        let veh_desc = ws.humanize_type(veh_type);
        assert_that!(
            veh_desc.as_str(),
            all!(contains_substring("base_glide"), contains_substring("?")),
            "local veh should retain the activeVehicle assignment union, got {}",
            veh_desc
        );
    }

    #[gtest]
    fn test_scripted_weapon_same_function_member_read_uses_latest_assignment() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/weapons/glide_refueler_base.lua",
            r#"
            ---@class ENT
            ---@class base_glide: ENT

            function SWEP:Test(vehicle)
                self.activeVehicle = nil
                self.activeVehicle = vehicle
                local veh = self.activeVehicle
            end
            "#,
        );

        let veh_type = local_name_type(&mut ws, file_id, "veh");
        let veh_desc = ws.humanize_type(veh_type);
        assert_that!(
            veh_desc.as_str(),
            not(contains_substring("nil")),
            "same-function field flow should keep the latest assignment precise, got {}",
            veh_desc
        );
    }

    #[gtest]
    fn test_scripted_weapon_field_semantic_decl_prefers_informative_history() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_ids = ws.def_files(vec![
            (
                "lua/autorun/sh_glide.lua",
                r#"
                ---@class Glide
                Glide = Glide or {}
                "#,
            ),
            (
                "lua/weapons/glide_refueler_base.lua",
                r#"
            ---@class ENT
            ---@class base_glide: ENT

            function SWEP:Deploy()
                Glide.RefuelerHUDWeapon = self
            end

            ---@realm shared
            function SWEP:Reset()
                self.activeVehicle = nil
            end

            ---@param vehicle base_glide
            function SWEP:StartFueling(vehicle)
                if CLIENT then return end
                if not IsValid(vehicle) then return end
                self.activeVehicle = vehicle
            end

            ---@realm client
            if CLIENT then
                local function draw()
                    local wep = Glide.RefuelerHUDWeapon
                    if not IsValid(wep) then return end

                    local veh = wep.activeVehicle
                end
            end
            "#,
            ),
        ]);
        let file_id = file_ids[1];

        let semantic_decl = {
            let semantic_model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("expected semantic model");
            let active_vehicle_expr = semantic_model
                .get_root()
                .descendants::<glua_parser::LuaIndexExpr>()
                .find(|index_expr| index_expr.syntax().text() == "wep.activeVehicle")
                .expect("expected activeVehicle index expression");
            semantic_model
                .get_semantic_info(active_vehicle_expr.syntax().clone().into())
                .expect("expected semantic info for activeVehicle")
                .semantic_decl
                .expect("expected activeVehicle semantic declaration")
        };
        let decl_type = match semantic_decl {
            crate::LuaSemanticDeclId::Member(member_id) => ws
                .get_db_mut()
                .get_type_index()
                .get_type_cache(&member_id.into())
                .expect("expected member type")
                .as_type()
                .clone(),
            other => panic!("expected member semantic declaration, got {other:?}"),
        };
        let decl_desc = ws.humanize_type(decl_type);
        assert_that!(
            decl_desc.as_str(),
            contains_substring("base_glide"),
            "semantic declaration should prefer informative assignment history, got {}",
            decl_desc
        );
    }

    #[test]
    fn test_gmod_dynamic_initializer_fallback_respects_explicit_unknown_annotation() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def(
            r#"
            ---@class Angle
            local Angle = {}

            ---@class Entity
            local Entity = {}

            ---@return Angle
            function Entity:GetAngles() end

            local veh = Entity

            ---@type unknown
            local vehAng = veh:GetAngles()
            print(vehAng)
        "#,
        );

        let annotated_type = local_name_type(&mut ws, file_id, "vehAng");
        assert_that!(
            ws.humanize_type_detailed(annotated_type).as_str(),
            eq("unknown"),
            "explicit unknown annotations should not be replaced by dynamic initializer fallback"
        );
    }

    #[test]
    fn test_isvalid_guard_does_not_promote_hard_nil_local_to_any_after_early_return() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def(
            r#"
            ---@class Entity
            ---@class NULL : Entity
            "#,
        );
        ws.def(
            r#"
            ---@param value any
            ---@return TypeGuard<any>
            ---@return_cast value -NULL
            function IsValid(value) end
            "#,
        );

        let file_id = ws.def(
            r#"
            local veh = nil
            if not IsValid(veh) then return end

            local narrowed = veh
            print(narrowed)
            "#,
        );

        let narrowed_type = local_assignment_value_type(&mut ws, file_id, "narrowed");
        assert_eq!(
            narrowed_type,
            LuaType::Unknown,
            "an annotated IsValid guard follows truthy-branch narrowing for a hard-nil local without promoting it to any"
        );
    }

    #[test]
    fn test_isvalid_alias_guard_does_not_promote_hard_nil_local_to_any_after_early_return() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def(
            r#"
            ---@class Entity
            ---@class NULL : Entity
            "#,
        );
        ws.def(
            r#"
            ---@param value any
            ---@return TypeGuard<any>
            ---@return_cast value -NULL
            function IsValid(value) end
            "#,
        );

        let file_id = ws.def(
            r#"
            local iv = IsValid
            local veh = nil
            if not iv(veh) then return end

            local narrowed = veh
            print(narrowed)
            "#,
        );

        let narrowed_type = local_assignment_value_type(&mut ws, file_id, "narrowed");
        assert_eq!(
            narrowed_type,
            LuaType::Unknown,
            "an aliased annotated IsValid guard should also avoid promoting a hard-nil local to any"
        );
    }

    #[gtest]
    fn test_gmod_self_index_local_unknown_reassignment_does_not_fall_back_to_initializer() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("lua/entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let code = r#"
            ---@return unknown
            function MakeUnknown() end

            function ENT:Initialize()
                self.sounds = {}
            end

            function ENT:Test()
                local sounds = self.sounds
                sounds = MakeUnknown()
                local after = sounds
            end
        "#;

        let path = "lua/entities/base_glide/cl_init.lua";
        ws.def_file(path, code);
        let uri = ws.virtual_url_generator.new_uri(path);
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&uri)
            .expect("expected cl_init file id");

        let reassignment_type = assign_value_type(&mut ws, file_id, "sounds");
        assert_that!(
            ws.humanize_type_detailed(reassignment_type).as_str(),
            eq("unknown"),
            "the reassignment itself should be unknown"
        );

        let after_type = local_name_type(&mut ws, file_id, "after");
        assert_that!(
            ws.humanize_type_detailed(after_type).as_str(),
            eq("unknown"),
            "a later unknown assignment should remain the current flow result"
        );
    }

    #[gtest]
    fn test_gmod_self_field_local_alias_preserves_known_optional_panel_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UncheckedNilAccess);

        let engine_code = r#"
            local WebAudio = Glide.WebAudio

            function WebAudio:Enable()
                local panel = self.panel
                if IsValid(panel) then
                    return
                end

                panel = vgui.Create("HTML", GetHUDPanel())
                self.panel = panel
            end

            function WebAudio:Disable()
                self.panel = nil
            end

            function WebAudio:OnHTMLReady()
                local readyPanel = self.panel
                readyPanel:NewObject("webaudio")
            end
            "#;
        ws.def_files(vec![
            ("lua/glide/client/engine_stream_webaudio.lua", engine_code),
            (
                "lua/autorun/sh_glide.lua",
                r#"
                Glide = {}

                if CLIENT then
                    ---@class WebAudio
                    Glide.WebAudio = Glide.WebAudio or {}
                end
                "#,
            ),
            (
                "lua/includes/gmod_vgui.lua",
                r#"
                ---@class Panel
                ---@class HTML : Panel
                local HTML = {}
                function HTML:NewObject(name) end

                vgui = {}
                ---@generic T : Panel
                ---@param className `T`
                ---@return T
                function vgui.Create(className, parent) end

                ---@return Panel
                function GetHUDPanel() end
                "#,
            ),
        ]);
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/glide/client/engine_stream_webaudio.lua");
        let file_id = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&uri)
            .expect("expected WebAudio file id");

        let create_panel_type = assign_value_type(&mut ws, file_id, "panel");
        let create_panel_display = ws.humanize_type(create_panel_type);
        let self_panel_assignment_type = assign_value_type(&mut ws, file_id, "self.panel");
        let self_panel_assignment_display = ws.humanize_type(self_panel_assignment_type);
        let panel_rhs_type = local_assignment_value_type(&mut ws, file_id, "readyPanel");
        let panel_rhs_display = ws.humanize_type(panel_rhs_type);
        let panel_type = local_name_type(&mut ws, file_id, "readyPanel");
        let panel_display = ws.humanize_type(panel_type);
        assert_that!(
            panel_display.as_str(),
            contains_substring("HTML"),
            "local panel should preserve the known HTML half of self.panel, got {panel_display}; RHS was {panel_rhs_display}; create call was {create_panel_display}; self.panel assignment was {self_panel_assignment_display}"
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let unchecked_nil_access = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code == Some(NumberOrString::String("unchecked-nil-access".to_string()))
            })
            .map(|diagnostic| diagnostic.message.clone())
            .collect::<Vec<_>>();

        assert_that!(
            unchecked_nil_access,
            is_empty(),
            "HTML? should not degrade to opaque any? and produce unchecked-nil-access"
        );
    }

    /// Verify that a method defined in two entity files (init.lua + shared.lua CLIENT block)
    /// is stored as Many with both member IDs in the member index.
    #[gtest]
    fn test_dual_realm_ent_method_stores_both_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/dual_realm_ent/init.lua",
            r#"
            function ENT:GetFuelAmountUnits()
                return self.fuelAmount or 0
            end
        "#,
        );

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

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("dual_realm_ent");
        let owner = LuaMemberOwner::Type(class_id.clone());

        let members = db.get_member_index().get_members(&owner);
        let fuel_members: Vec<_> = members
            .unwrap_or_default()
            .into_iter()
            .filter(|m| {
                m.get_key()
                    .get_name()
                    .is_some_and(|n| n == "GetFuelAmountUnits")
            })
            .collect();

        assert!(
            fuel_members.len() >= 2,
            "Expected at least 2 member definitions for GetFuelAmountUnits on dual_realm_ent, got {} from files {:?}",
            fuel_members.len(),
            fuel_members
                .iter()
                .map(|m| m.get_file_id())
                .collect::<Vec<_>>()
        );
    }

    #[gtest]
    fn test_derma_define_control_registers_global() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/test_derma_panel.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
            end

            function PANEL:Paint(w, h)
            end

            derma.DefineControl("TestDermaPanel", "Description", PANEL, "DFrame")

            -- TestPanel should be recognized as a valid global
            local x = TestDermaPanel  -- should not report undefined global
        "#,
        );

        let db = ws.get_db_mut();

        let class_id = LuaTypeDeclId::global("TestDermaPanel");
        let class_decl = db.get_type_index().get_type_decl(&class_id);
        assert!(
            class_decl.is_some(),
            "TestDermaPanel class should be created"
        );

        let global_decl_ids = db.get_global_index().get_global_decl_ids("TestDermaPanel");
        assert!(
            global_decl_ids.is_some(),
            "TestDermaPanel should be registered as a global"
        );
        assert!(
            !global_decl_ids.unwrap().is_empty(),
            "TestDermaPanel global decl should exist"
        );
    }

    /// Regression test: SWEP field assignments in scope files (without an explicit `local SWEP
    /// = {}` declaration) should be owned by the per-entity class type, not by the shared
    /// `GlobalPath("SWEP")` owner. Before the fix, all weapon files that assigned the same field
    /// via `SWEP.Field = …` would accumulate that field on the global SWEP path, causing
    /// cross-contamination between different weapons' member types (e.g. `number|IMaterial`).
    #[gtest]
    fn test_swep_members_scoped_to_weapon_class_not_global_swep() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/weapons/weapon_a/shared.lua",
                r#"
                SWEP.UniqueFieldA = 1
                "#,
            ),
            (
                "lua/weapons/weapon_b/shared.lua",
                r#"
                SWEP.UniqueFieldB = 2
                "#,
            ),
        ]);

        let db = ws.get_db_mut();

        let weapon_a_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("weapon_a")))
            .expect("weapon_a should have members");
        let weapon_a_names: Vec<_> = weapon_a_members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            weapon_a_names.contains(&"UniqueFieldA".to_string()),
            "weapon_a should have UniqueFieldA, got {weapon_a_names:?}"
        );
        assert!(
            !weapon_a_names.contains(&"UniqueFieldB".to_string()),
            "weapon_a should NOT contain UniqueFieldB from weapon_b, got {weapon_a_names:?}"
        );

        let weapon_b_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(LuaTypeDeclId::global("weapon_b")))
            .expect("weapon_b should have members");
        let weapon_b_names: Vec<_> = weapon_b_members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            weapon_b_names.contains(&"UniqueFieldB".to_string()),
            "weapon_b should have UniqueFieldB, got {weapon_b_names:?}"
        );
        assert!(
            !weapon_b_names.contains(&"UniqueFieldA".to_string()),
            "weapon_b should NOT contain UniqueFieldA from weapon_a, got {weapon_b_names:?}"
        );

        let global_swep_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::GlobalPath(GlobalId::new("SWEP")));
        if let Some(global_members) = global_swep_members {
            let global_names: Vec<_> = global_members
                .iter()
                .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
                .collect();
            assert!(
                !global_names.contains(&"UniqueFieldA".to_string()),
                "UniqueFieldA should NOT remain on GlobalPath(SWEP), got {global_names:?}"
            );
            assert!(
                !global_names.contains(&"UniqueFieldB".to_string()),
                "UniqueFieldB should NOT remain on GlobalPath(SWEP), got {global_names:?}"
            );
        }
    }

    #[gtest]
    fn test_swep_wepselecticon_does_not_union_with_global_annotation_on_first_analysis() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);

        let file_id = ws.def_file(
            "lua/weapons/weapon_mad_deagle/shared.lua",
            r#"
            if ( SERVER ) then return end

            SWEP.WepSelectIcon = Material("swepicons/cityrp_deagle.png")

            function SWEP:DrawWeaponSelection( x, y, w, h, a )
                surface.SetMaterial( self.WepSelectIcon )
            end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_mismatch_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let mismatch_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == param_type_mismatch_code)
            .collect();
        assert!(
            mismatch_diags.is_empty(),
            "unexpected param-type-mismatch diagnostics: {mismatch_diags:?}"
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let swep_name_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|name_expr| {
                name_expr
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == "SWEP")
            })
            .expect("expected SWEP name expression");
        let swep_token = swep_name_expr
            .get_name_token()
            .expect("expected SWEP token");
        let swep_semantic = semantic_model
            .get_semantic_info(swep_token.syntax().clone().into())
            .expect("expected semantic info for SWEP");
        assert_eq!(
            swep_semantic.display_typ().clone(),
            LuaType::Def(LuaTypeDeclId::global("weapon_mad_deagle")),
            "expected SWEP to resolve to the scoped weapon class"
        );
    }

    #[gtest]
    fn test_scripted_class_cross_file_assignments_survive_single_file_reindex() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let shared_path = "lua/weapons/weapon_mad_deagle/shared.lua";
        let shared_text = r#"
            SWEP.WepSelectIcon = "material"
        "#;

        ws.def_files(vec![
            (shared_path, shared_text),
            (
                "lua/weapons/weapon_mad_deagle/cl_init.lua",
                r#"
                include("shared.lua")
                SWEP.WepSelectIcon = 1
                "#,
            ),
        ]);

        let shared_uri = ws.virtual_url_generator.new_uri(shared_path);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("weapon_mad_deagle"));
        let key = LuaMemberKey::name("WepSelectIcon");

        let member_item_before = ws
            .analysis
            .compilation
            .get_db()
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("expected WepSelectIcon member item before edit");
        let member_count_before = match member_item_before {
            crate::LuaMemberIndexItem::One(_) => 1,
            crate::LuaMemberIndexItem::Many(ids) => ids.len(),
        };
        assert_eq!(
            member_count_before, 2,
            "every writer of the slot stays visible"
        );

        ws.analysis
            .update_file_by_uri(&shared_uri, Some(format!("\n{shared_text}")))
            .map(|(id, _)| id)
            .expect("shared file should update");

        let member_item_after = ws
            .analysis
            .compilation
            .get_db()
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("expected WepSelectIcon member item after edit");
        let member_count_after = match member_item_after {
            crate::LuaMemberIndexItem::One(_) => 1,
            crate::LuaMemberIndexItem::Many(ids) => ids.len(),
        };
        assert_eq!(
            member_count_after, 2,
            "single-file reindex keeps every writer of the slot"
        );
    }

    // ---- Gamemode scoped-class tests -------------------------------------------------
    //
    // Garry's Mod stores gamemode tables at `_G["gamemode_<folder>"]` at runtime, and
    // `DEFINE_BASECLASS("gamemode_sandbox")` references that runtime name. The built-in
    // `gamemodes` scoped-class scope (with `class_name_prefix = "gamemode_"`) is what
    // gives the `GM` table in a gamemode file a class type.

    #[gtest]
    fn test_gamemode_scope_assigns_prefixed_class_type_to_gm() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "gamemodes/sandbox/gamemode/init.lua",
            r#"
            function GM:SetupMove(ply, mv, cmd) end
        "#,
        );

        // Folder name `sandbox` plus the scope's `gamemode_` prefix, not plain `sandbox`.
        let info = ws
            .get_db_mut()
            .get_gmod_infer_index()
            .get_scoped_class_info(&file_id)
            .cloned()
            .expect("expected scoped-class info for gamemode file");
        assert_eq!(info.class_name, "gamemode_sandbox");
        assert_eq!(info.global_name, "GM");

        let class_id = LuaTypeDeclId::global("gamemode_sandbox");
        assert!(
            ws.get_db_mut()
                .get_type_index()
                .get_type_decl(&class_id)
                .is_some(),
            "expected a class decl for gamemode_sandbox"
        );
    }

    #[gtest]
    fn test_gamemode_scope_nested_entities_resolve_to_entity_scope() {
        // The nested `entities/<ent>` path is the ENT scope (class name = ent folder), not the outer gamemode scope.
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "gamemodes/darkrp/gamemode/entities/entities/my_ent/shared.lua",
            r#"
            ENT.Type = "anim"
        "#,
        );

        let info = ws
            .get_db_mut()
            .get_gmod_infer_index()
            .get_scoped_class_info(&file_id)
            .cloned()
            .expect("expected scoped-class info for nested entity file");
        assert_eq!(info.class_name, "my_ent");
        assert_eq!(info.global_name, "ENT");
    }

    #[gtest]
    fn issue_38_first_token_in_scoped_class_file_keeps_its_own_semantic_decl() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "gamemodes/tunnel_defense/gamemode/init.lua",
            r#"AddCSLuaFile("shared.lua")"#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let add_cs_lua_file_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|name_expr| {
                name_expr
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == "AddCSLuaFile")
            })
            .expect("expected AddCSLuaFile name expression");
        let add_cs_lua_file_token = add_cs_lua_file_expr
            .get_name_token()
            .expect("expected AddCSLuaFile token");
        let semantic_info = semantic_model
            .get_semantic_info(add_cs_lua_file_token.syntax().clone().into())
            .expect("expected AddCSLuaFile semantic info");

        let LuaSemanticDeclId::LuaDecl(decl_id) = semantic_info
            .semantic_decl
            .expect("expected AddCSLuaFile semantic decl")
        else {
            panic!("expected AddCSLuaFile to resolve to a Lua declaration");
        };
        let decl = semantic_model
            .get_db()
            .get_decl_index()
            .get_decl(&decl_id)
            .expect("expected AddCSLuaFile declaration");
        assert_eq!(decl.get_name(), "AddCSLuaFile");

        let local_ref = semantic_model
            .get_db()
            .get_reference_index()
            .get_local_reference(&file_id)
            .expect("expected file references");
        let mapped_decl = local_ref.get_decl_id(&add_cs_lua_file_token.get_range());
        if let Some(mapped_decl) = mapped_decl
            && let Some(mapped_decl) = semantic_model
                .get_db()
                .get_decl_index()
                .get_decl(&mapped_decl)
        {
            assert_ne!(
                mapped_decl.get_name(),
                "GM",
                "AddCSLuaFile token must not be mapped to the scoped GM authoring symbol"
            );
        }
    }

    #[gtest]
    fn test_gamemode_scope_byte_zero_gm_member_binds_to_scoped_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "gamemodes/tunnel_defense/gamemode/init.lua",
            r#"GM.TestValue = 1"#,
        );

        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_tunnel_defense"));
        let key = LuaMemberKey::name("TestValue");
        assert!(
            ws.get_db_mut()
                .get_member_index()
                .get_member_item(&owner, &key)
                .is_some(),
            "GM.TestValue should be owned by the scoped gamemode class"
        );
    }

    #[gtest]
    fn test_gamemode_scope_byte_zero_method_self_uses_scoped_class() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "gamemodes/tunnel_defense/gamemode/init.lua",
            r#"function GM:Initialize()
    self.TestValue = 1
end"#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let self_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|name_expr| {
                name_expr
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == "self")
            })
            .expect("expected self name expression");
        let self_type = semantic_model
            .infer_expr(LuaExpr::NameExpr(self_expr))
            .expect("expected self type");
        assert_eq!(
            self_type,
            LuaType::Def(LuaTypeDeclId::global("gamemode_tunnel_defense")),
            "method self should resolve to the scoped gamemode class"
        );
    }

    #[gtest]
    fn test_gamemode_scope_local_gm_shadow_does_not_bind_scoped_class_member() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "gamemodes/tunnel_defense/gamemode/init.lua",
            r#"local GM = 0
GM.TestValue = 1"#,
        );

        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_tunnel_defense"));
        let key = LuaMemberKey::name("TestValue");
        assert!(
            ws.get_db_mut()
                .get_member_index()
                .get_member_item(&owner, &key)
                .is_none(),
            "a real local GM shadow must not bind members to the scoped gamemode class"
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let shadowed_gm_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter(|name_expr| {
                name_expr
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == "GM")
            })
            .last()
            .expect("expected shadowed GM reference");
        let shadowed_gm_type = semantic_model
            .infer_expr(LuaExpr::NameExpr(shadowed_gm_expr))
            .expect("expected shadowed GM type");
        assert_ne!(
            shadowed_gm_type,
            LuaType::Def(LuaTypeDeclId::global("gamemode_tunnel_defense")),
            "a real local GM shadow must not infer as the scoped gamemode class"
        );
    }

    #[gtest]
    fn test_gamemode_scope_local_gm_alias_preserves_scoped_class_binding() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "gamemodes/tunnel_defense/gamemode/init.lua",
            r#"local GM = GM
GM.TestValue = 1"#,
        );

        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_tunnel_defense"));
        let key = LuaMemberKey::name("TestValue");
        assert!(
            ws.get_db_mut()
                .get_member_index()
                .get_member_item(&owner, &key)
                .is_some(),
            "a local GM alias to the scoped table should still bind scoped gamemode members"
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let aliased_gm_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .filter(|name_expr| {
                name_expr
                    .get_name_token()
                    .is_some_and(|token| token.get_name_text() == "GM")
            })
            .last()
            .expect("expected aliased GM reference");
        let aliased_gm_type = semantic_model
            .infer_expr(LuaExpr::NameExpr(aliased_gm_expr))
            .expect("expected aliased GM type");
        assert_eq!(
            aliased_gm_type,
            LuaType::Def(LuaTypeDeclId::global("gamemode_tunnel_defense")),
            "local GM = GM should preserve the scoped gamemode class type"
        );
    }

    #[gtest]
    fn test_derive_gamemode_self_base_field_resolves_without_undefined_field() {
        // End-to-end repro of the user-reported DarkRP scenario:
        //   DEFINE_BASECLASS("gamemode_sandbox")
        //   function GM:SetupMove(...) return self.Sandbox.SetupMove(...) end
        //
        // Two things must hold:
        //   1. `self.Sandbox` resolves to the `gamemode_sandbox` class type
        //      (so hover / completion / goto all work), not to "unknown".
        //   2. No `UndefinedField` diagnostic fires on `self.Sandbox.SetupMove`.
        //
        // The alias is synthesized by the analyzer from `DEFINE_BASECLASS` +
        // the scope's `classNamePrefix` (`gamemode_` → stripped short name
        // `sandbox` → capitalized `Sandbox`), so the user does NOT need to
        // write `GM.Sandbox = BaseClass` themselves for it to work.
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedField);

        // Base gamemode: defines `SetupMove` on its GM (→ class `gamemode_sandbox`).
        ws.def_file(
            "gamemodes/sandbox/gamemode/player.lua",
            r#"
            function GM:SetupMove(ply, mv, cmd) end
        "#,
        );

        // Deriving gamemode init: just declares the base class. Notably it does
        // NOT contain `GM.Sandbox = BaseClass` — the analyzer must synthesize
        // the alias purely from `DEFINE_BASECLASS` metadata.
        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            DEFINE_BASECLASS("gamemode_sandbox")
        "#,
        );

        // Method on the deriving gamemode's GM that reaches into `self.Sandbox`.
        let call_file = ws.def_file(
            "gamemodes/darkrp/gamemode/modules/base/sh_gamemode_functions.lua",
            r#"
            function GM:SetupMove(ply, mv, cmd)
                return self.Sandbox.SetupMove(self, ply, mv, cmd)
            end
        "#,
        );

        let derived_id = LuaTypeDeclId::global("gamemode_darkrp");
        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(derived_id);
        let key = LuaMemberKey::name("Sandbox");
        let member_item = db
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("expected synthesized `Sandbox` alias member on gamemode_darkrp");
        let member_id = match member_item {
            crate::LuaMemberIndexItem::One(id) => *id,
            crate::LuaMemberIndexItem::Many(ids) => *ids
                .first()
                .expect("expected at least one member id for Sandbox alias"),
        };
        let bound = db
            .get_type_index()
            .get_type_cache(&member_id.into())
            .expect("synthesized alias should have a bound type");
        assert!(
            matches!(bound.as_type(), LuaType::Ref(id) if id == &LuaTypeDeclId::global("gamemode_sandbox")),
            "Sandbox alias should be typed as gamemode_sandbox, got {:?}",
            bound.as_type()
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(call_file, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let offending = diagnostics
            .iter()
            .filter(|d| d.code == undefined_field_code)
            .collect::<Vec<_>>();
        assert!(
            offending.is_empty(),
            "unexpected undefined-field diagnostics on self.Sandbox.SetupMove: {offending:?}"
        );
    }

    #[gtest]
    fn test_define_baseclass_parent_alias_skipped_when_scope_has_no_prefix() {
        // Scopes without `classNamePrefix` (entities, weapons, etc.) should not
        // get a parent-name alias — the short-name convention is gamemode-
        // specific and synthesizing a bogus field for e.g. ENT would be wrong.
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/base_thing/init.lua",
            r#"
            ENT.Type = "anim"
        "#,
        );

        // Derived entity that declares a base class via DEFINE_BASECLASS. The
        // scope's `classNamePrefix` is absent, so we must not synthesize any
        // alias member (in particular no `Base_thing` / `Basething`).
        ws.def_file(
            "lua/entities/derived_thing/init.lua",
            r#"
            DEFINE_BASECLASS("base_thing")
        "#,
        );

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("derived_thing"));
        let members = db
            .get_member_index()
            .get_members(&owner)
            .unwrap_or_default();
        let member_names: Vec<String> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(ToString::to_string))
            .collect();
        assert!(
            !member_names.iter().any(
                |n| n.eq_ignore_ascii_case("base_thing") || n.eq_ignore_ascii_case("basething")
            ),
            "no parent-name alias should be synthesized when scope lacks classNamePrefix, got {member_names:?}"
        );
    }

    #[gtest]
    fn test_define_baseclass_parent_alias_skipped_when_prefix_mismatches() {
        // If the base class name does not start with the scope's prefix, skip
        // synthesis silently — the class belongs to a different family and
        // fabricating an alias would be misleading.
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "gamemodes/weirdgame/gamemode/init.lua",
            r#"
            DEFINE_BASECLASS("not_a_gamemode_class")
        "#,
        );

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_weirdgame"));
        let members = db
            .get_member_index()
            .get_members(&owner)
            .unwrap_or_default();
        let member_names: Vec<String> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(ToString::to_string))
            .collect();
        assert!(
            !member_names.iter().any(|n| n == "Not_a_gamemode_class"),
            "no alias should be synthesized when prefix does not match the base name, got {member_names:?}"
        );
    }

    #[gtest]
    fn test_define_baseclass_parent_alias_does_not_shadow_user_assignment() {
        // If the user explicitly writes `GM.Sandbox = BaseClass` themselves,
        // that real assignment must take precedence. We should not add a
        // duplicate synthesized decl that could cause ambiguous hover/goto.
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "gamemodes/sandbox/gamemode/player.lua",
            r#"
            function GM:SetupMove(ply, mv, cmd) end
        "#,
        );

        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            DEFINE_BASECLASS("gamemode_sandbox")
            GM.Sandbox = BaseClass
        "#,
        );

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_darkrp"));
        let key = LuaMemberKey::name("Sandbox");
        let member_item = db
            .get_member_index()
            .get_member_item(&owner, &key)
            .expect("expected a Sandbox member (user-written) on gamemode_darkrp");
        let count = match member_item {
            crate::LuaMemberIndexItem::One(_) => 1,
            crate::LuaMemberIndexItem::Many(ids) => ids.len(),
        };
        assert_eq!(
            count, 1,
            "explicit user-written `GM.Sandbox = BaseClass` should be the only member decl for `Sandbox`, got {count} entries"
        );
    }

    #[gtest]
    fn test_define_baseclass_phantom_gamemode_base_inherits_gm() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            DEFINE_BASECLASS("gamemode_sandbox")
            GM.Sandbox = BaseClass
        "#,
        );

        let call_file = ws.def_file(
            "gamemodes/darkrp/gamemode/modules/base/sh_gamemode_functions.lua",
            r#"
            function GM:SetupMove(ply, mv, cmd)
                return self.Sandbox.SetupMove(self, ply, mv, cmd)
            end
        "#,
        );

        let db = ws.get_db_mut();
        let base_class_id = LuaTypeDeclId::global("gamemode_sandbox");
        assert!(db.get_type_index().get_type_decl(&base_class_id).is_some());
        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&base_class_id)
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();
        assert!(super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("GM"))));

        assert!(!index_expr_type(&mut ws, call_file, "self.Sandbox.SetupMove").is_unknown());
    }

    #[gtest]
    fn test_derive_gamemode_equiv_to_define_baseclass() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            DeriveGamemode("sandbox")
            DEFINE_BASECLASS("gamemode_sandbox")
            GM.Sandbox = BaseClass
        "#,
        );

        let super_types = super_types_of(&mut ws, "gamemode_darkrp");
        assert!(super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("gamemode_sandbox"))));

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_darkrp"));
        let key = LuaMemberKey::name("Sandbox");
        let member_item = db.get_member_index().get_member_item(&owner, &key).unwrap();
        let count = match member_item {
            crate::LuaMemberIndexItem::One(_) => 1,
            crate::LuaMemberIndexItem::Many(ids) => ids.len(),
        };
        assert_eq!(count, 1);
    }

    #[gtest]
    fn test_annotated_define_baseclass_wrapper_synthesizes_parent_alias() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        ws.def_file(
            "gamemodes/sandbox/gamemode/player.lua",
            r#"function GM:SetupMove(ply, mv, cmd) end"#,
        );

        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)
            ---@[call_arg("gmod.class_base", "reference")]
            ---@param base string
            local function setBaseClass(base) end

            setBaseClass("gamemode_sandbox")
            "#,
        );

        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_darkrp"));
        let member_item = ws
            .get_db_mut()
            .get_member_index()
            .get_member_item(&owner, &LuaMemberKey::name("Sandbox"));

        assert!(
            member_item.is_some(),
            "annotated class_base wrapper should synthesize Sandbox alias"
        );
    }

    #[gtest]
    fn test_annotated_derive_gamemode_wrapper_adds_prefixed_super_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            ---@attribute call_arg(domain: string, role: string, priority: integer?)
            ---@[call_arg("gmod.gamemode", "reference")]
            ---@param base string
            local function derive(base) end

            derive("sandbox")
            "#,
        );

        let super_types = super_types_of(&mut ws, "gamemode_darkrp");
        assert!(
            super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("gamemode_sandbox"))),
            "annotated gamemode wrapper should add gamemode_sandbox super type, got {super_types:?}"
        );
    }

    #[gtest]
    fn test_derive_gamemode_and_define_baseclass_together() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            DeriveGamemode("sandbox")
            DEFINE_BASECLASS("gamemode_sandbox")
            GM.Sandbox = BaseClass
        "#,
        );

        let super_types = super_types_of(&mut ws, "gamemode_darkrp");
        let sandbox_ref = LuaType::Ref(LuaTypeDeclId::global("gamemode_sandbox"));
        assert!(super_types.iter().filter(|ty| *ty == &sandbox_ref).count() == 1);

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_darkrp"));
        let key = LuaMemberKey::name("Sandbox");
        assert!(
            db.get_member_index()
                .get_member_item(&owner, &key)
                .is_some()
        );
    }

    #[gtest]
    fn test_derive_gamemode_ignores_non_literal_arg() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            local x = "sandbox"
            DeriveGamemode(x)
        "#,
        );

        let super_types = super_types_of(&mut ws, "gamemode_darkrp");
        assert!(super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("GM"))));
        assert!(!super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("gamemode_sandbox"))));
        assert!(
            ws.get_db_mut()
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .is_some()
        );
    }

    #[gtest]
    fn test_derive_gamemode_does_not_double_prefix() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            DeriveGamemode("gamemode_sandbox")
        "#,
        );

        let super_types = super_types_of(&mut ws, "gamemode_darkrp");
        assert!(super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("gamemode_sandbox"))));
        assert!(!super_types.contains(&LuaType::Ref(LuaTypeDeclId::global(
            "gamemode_gamemode_sandbox"
        ))));
    }

    #[gtest]
    fn test_derive_gamemode_outside_gamemode_scope_is_ignored() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/autorun/test.lua",
            r#"
            DeriveGamemode("sandbox")
        "#,
        );

        assert!(
            ws.get_db_mut()
                .get_type_index()
                .get_type_decl(&LuaTypeDeclId::global("gamemode_sandbox"))
                .is_none()
        );
        assert!(
            ws.get_db_mut()
                .get_gmod_class_metadata_index()
                .get_file_metadata(&file_id)
                .is_some()
        );
    }

    #[gtest]
    fn test_phantom_gamemode_base_collects_locations_from_multiple_files() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        let file_a = ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"DEFINE_BASECLASS("gamemode_sandbox")"#,
        );
        let file_b = ws.def_file(
            "gamemodes/darkrp/gamemode/cl_init.lua",
            r#"DEFINE_BASECLASS("gamemode_sandbox")"#,
        );

        let db = ws.get_db_mut();
        let decl = db
            .get_type_index()
            .get_type_decl(&LuaTypeDeclId::global("gamemode_sandbox"))
            .expect("expected phantom gamemode_sandbox decl");
        let locations: Vec<_> = decl.get_locations().iter().map(|loc| loc.file_id).collect();

        assert!(locations.contains(&file_a));
        assert!(locations.contains(&file_b));

        let super_types: Vec<_> = db
            .get_type_index()
            .get_super_types_iter(&LuaTypeDeclId::global("gamemode_sandbox"))
            .map(|iter| iter.cloned().collect())
            .unwrap_or_default();
        assert!(super_types.contains(&LuaType::Ref(LuaTypeDeclId::global("GM"))));
    }

    #[gtest]
    fn test_derive_wins_for_inheritance_while_define_wins_for_alias() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        add_gamemode_gm_library(&mut ws);

        let file_id = ws.def_file(
            "gamemodes/darkrp/gamemode/init.lua",
            r#"
            DeriveGamemode("sandbox")
            DEFINE_BASECLASS("gamemode_other")
            GM.Other = BaseClass
        "#,
        );

        let derived_supers = super_types_of(&mut ws, "gamemode_darkrp");
        assert!(derived_supers.contains(&LuaType::Ref(LuaTypeDeclId::global("gamemode_sandbox"))));
        assert!(!derived_supers.contains(&LuaType::Ref(LuaTypeDeclId::global("gamemode_other"))));

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let baseclass_expr = semantic_model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|expr| expr.get_name_text().as_deref() == Some("BaseClass"))
            .expect("expected BaseClass expr");
        let baseclass_token = baseclass_expr
            .get_name_token()
            .expect("expected BaseClass token");
        let baseclass_info = semantic_model
            .get_semantic_info(baseclass_token.syntax().clone().into())
            .expect("expected BaseClass semantic info");
        assert_eq!(
            baseclass_info.display_typ().clone(),
            LuaType::Ref(LuaTypeDeclId::global("gamemode_other"))
        );

        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("gamemode_darkrp"));
        let member_item = ws
            .get_db_mut()
            .get_member_index()
            .get_member_item(&owner, &LuaMemberKey::name("Other"))
            .expect("expected Other alias");
        let count = match member_item {
            crate::LuaMemberIndexItem::One(_) => 1,
            crate::LuaMemberIndexItem::Many(ids) => ids.len(),
        };
        assert_eq!(count, 1);
    }

    // --- scripted_ents.GetMember delegation tests ---

    #[gtest]
    fn test_getmember_delegation_copies_network_vars_to_delegating_entity() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        // Simulate the real edit_sky / env_skypaint pattern
        ws.def_files(vec![
            (
                "lua/entities/env_skypaint/init.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Float", 0, "TopColorR")
                    self:NetworkVar("Float", 0, "TopColorG")
                    self:NetworkVar("Float", 0, "TopColorB")
                end
            "#,
            ),
            (
                "lua/entities/edit_sky/init.lua",
                r#"
                function ENT:SetupDataTables()
                    local SetupDataTables = scripted_ents.GetMember("env_skypaint", "SetupDataTables")
                    SetupDataTables(self)
                end
            "#,
            ),
        ]);

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("edit_sky");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on edit_sky class");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetTopColorR".to_string()),
            "missing GetTopColorR in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetTopColorR".to_string()),
            "missing SetTopColorR in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetTopColorG".to_string()),
            "missing GetTopColorG in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetTopColorG".to_string()),
            "missing SetTopColorG in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetTopColorB".to_string()),
            "missing GetTopColorB in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetTopColorB".to_string()),
            "missing SetTopColorB in {member_names:?}"
        );
    }

    #[gtest]
    fn test_getmember_delegation_no_undefined_field_diagnostics() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedField);

        ws.def_files(vec![
            (
                "lua/entities/env_skypaint/init.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Int", 0, "SkyTopColor")
                end
            "#,
            ),
            (
                "lua/entities/edit_sky/shared.lua",
                r#"
                function ENT:SetupDataTables()
                    local SetupDataTables = scripted_ents.GetMember("env_skypaint", "SetupDataTables")
                    SetupDataTables(self)
                end
            "#,
            ),
            (
                "lua/entities/edit_sky/cl_init.lua",
                r#"
                function ENT:Think()
                    local color = self:GetSkyTopColor()
                    self:SetSkyTopColor(color + 1)
                end
            "#,
            ),
        ]);

        let target_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/edit_sky/cl_init.lua");
        let target_file_id = ws
            .analysis
            .get_file_id(&target_uri)
            .expect("expected file id");
        let diagnostics = ws
            .analysis
            .diagnose_file(target_file_id, CancellationToken::new())
            .unwrap_or_default();

        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_field_code),
            "unexpected undefined-field diagnostics: {diagnostics:?}"
        );
    }

    #[gtest]
    fn test_getmember_delegation_with_direct_call_pattern() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/entities/target_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("String", "Label")
                end
            "#,
            ),
            (
                "lua/entities/delegating_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    scripted_ents.GetMember("target_ent", "SetupDataTables")(self)
                end
            "#,
            ),
        ]);

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("delegating_ent");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetLabel".to_string()),
            "missing GetLabel in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetLabel".to_string()),
            "missing SetLabel in {member_names:?}"
        );
    }

    #[gtest]
    fn test_getmember_delegation_preserves_target_entity_network_vars() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/entities/target_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Float", 0, "Speed")
                end
            "#,
            ),
            (
                "lua/entities/delegating_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    local f = scripted_ents.GetMember("target_ent", "SetupDataTables")
                    f(self)
                end
            "#,
            ),
        ]);

        let db = ws.get_db_mut();

        let target_class_id = LuaTypeDeclId::global("target_ent");
        let target_owner = LuaMemberOwner::Type(target_class_id);
        let target_members = db
            .get_member_index()
            .get_members(&target_owner)
            .expect("expected members on target_ent");
        let target_names: Vec<_> = target_members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();
        assert!(
            target_names.contains(&"GetSpeed".to_string()),
            "target_ent missing GetSpeed in {target_names:?}"
        );

        let deleg_class_id = LuaTypeDeclId::global("delegating_ent");
        let deleg_owner = LuaMemberOwner::Type(deleg_class_id);
        let deleg_members = db
            .get_member_index()
            .get_members(&deleg_owner)
            .expect("expected members on delegating_ent");
        let deleg_names: Vec<_> = deleg_members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();
        assert!(
            deleg_names.contains(&"GetSpeed".to_string()),
            "delegating_ent missing GetSpeed in {deleg_names:?}"
        );
    }

    #[gtest]
    fn test_getmember_delegation_ignores_non_setupdatatables_method() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/entities/target_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Float", 0, "Speed")
                end
            "#,
            ),
            (
                "lua/entities/delegating_ent/init.lua",
                r#"
                function ENT:Think()
                    local Think = scripted_ents.GetMember("target_ent", "Think")
                    Think(self)
                end
            "#,
            ),
        ]);

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("delegating_ent");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on delegating_ent");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            !member_names.contains(&"GetSpeed".to_string()),
            "unexpected copied GetSpeed from non-SetupDataTables delegation in {member_names:?}"
        );
        assert!(
            !member_names.contains(&"SetSpeed".to_string()),
            "unexpected copied SetSpeed from non-SetupDataTables delegation in {member_names:?}"
        );
    }

    #[gtest]
    fn test_getmember_delegation_copies_network_vars_from_all_class_files() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/entities/target_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Float", 0, "ServerSpeed")
                end
            "#,
            ),
            (
                "lua/entities/target_ent/cl_init.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Float", 0, "ClientOnlySpeed")
                end
            "#,
            ),
            (
                "lua/entities/delegating_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    scripted_ents.GetMember("target_ent", "SetupDataTables")(self)
                end
            "#,
            ),
        ]);

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("delegating_ent");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on delegating_ent");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetServerSpeed".to_string()),
            "missing GetServerSpeed from init.lua in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetClientOnlySpeed".to_string()),
            "missing GetClientOnlySpeed from cl_init.lua in {member_names:?}"
        );
    }

    #[gtest]
    fn test_getmember_delegation_copies_network_vars_from_shared_target_file() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_files(vec![
            (
                "lua/entities/target_ent/init.lua",
                r#"
                function ENT:Initialize()
                end
            "#,
            ),
            (
                "lua/entities/target_ent/shared.lua",
                r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("Float", 0, "SharedSpeed")
                    self:NetworkVar("Bool", 0, "SharedActive")
                end
            "#,
            ),
            (
                "lua/entities/delegating_ent/init.lua",
                r#"
                function ENT:SetupDataTables()
                    local SetupDataTables = scripted_ents.GetMember("target_ent", "SetupDataTables")
                    SetupDataTables(self)
                end
            "#,
            ),
        ]);

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("delegating_ent");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members on delegating_ent");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();

        assert!(
            member_names.contains(&"GetSharedSpeed".to_string()),
            "missing GetSharedSpeed from shared.lua in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetSharedSpeed".to_string()),
            "missing SetSharedSpeed from shared.lua in {member_names:?}"
        );
        assert!(
            member_names.contains(&"GetSharedActive".to_string()),
            "missing GetSharedActive from shared.lua in {member_names:?}"
        );
        assert!(
            member_names.contains(&"SetSharedActive".to_string()),
            "missing SetSharedActive from shared.lua in {member_names:?}"
        );
    }

    #[gtest]
    fn test_getmember_delegation_target_not_found_does_not_crash() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/entities/edit_sky/init.lua",
            r#"
            function ENT:SetupDataTables()
                local f = scripted_ents.GetMember("nonexistent_class", "SetupDataTables")
                f(self)
            end
        "#,
        );

        let db = ws.get_db_mut();
        let class_id = LuaTypeDeclId::global("edit_sky");
        let owner = LuaMemberOwner::Type(class_id);
        let members = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members");
        let member_names: Vec<_> = members
            .iter()
            .filter_map(|m| m.get_key().get_name().map(|n| n.to_string()))
            .collect();
        assert!(
            !member_names.contains(&"GetSpeed".to_string()),
            "unexpected GetSpeed from nonexistent target in {member_names:?}"
        );
    }

    /// Oracle audit: `self.field` IndexRef root uses the shared receiver decl,
    /// NOT the method-aware self_decl_id. Two methods of the SAME reused
    /// `local PANEL` (regions A and B) share the same receiver `Decl(panel_decl)`.
    /// If the IndexRef key for `self.value` collapses across regions, then
    /// `self.value` typed as string in region A could poison region B's
    /// `self.value` (which should be number), or vice-versa.
    ///
    /// This test assigns DIFFERENT types to `self.value` in each region and
    /// asserts each resolves independently.
    #[gtest]
    fn test_vgui_reassigned_panel_self_field_type_not_collapsed_across_regions() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def_file(
            "lua/vgui/self_field_collapse.lua",
            r#"
            local PANEL = {}
            function PANEL:Init()
                self.value = "stringval"
            end
            function PANEL:UseValue()
                local x = self.value
            end
            vgui.Register("PanelA", PANEL, "DPanel")

            PANEL = {}
            function PANEL:Init()
                self.value = 123
            end
            function PANEL:UseValue()
                local y = self.value
            end
            vgui.Register("PanelB", PANEL, "DPanel")
            "#,
        );

        let x_type = local_name_type(&mut ws, file_id, "x");
        let y_type = local_name_type(&mut ws, file_id, "y");

        let x_display = ws.humanize_type(x_type.clone());
        let y_display = ws.humanize_type(y_type.clone());

        assert!(
            x_display.contains("string"),
            "PanelA region: self.value should resolve to string, got {x_display:?}"
        );

        assert!(
            y_display.contains("number")
                || y_display.contains("integer")
                || matches!(
                    y_type,
                    LuaType::IntegerConst(_) | LuaType::Number | LuaType::Integer
                ),
            "PanelB region: self.value should resolve to number/integer, got {y_display:?} ({y_type:?})"
        );

        assert_ne!(
            x_type, y_type,
            "self.value types should differ across regions (collapse detected): \
             x={x_display:?}, y={y_display:?}"
        );
    }

    #[gtest]
    fn test_vgui_self_field_assigned_class_return_keeps_methods_for_diagnostics() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/derma/derma_animation.lua",
            r#"
            local DermaAnimation = {}
            DermaAnimation.__index = DermaAnimation

            function DermaAnimation:Run() end

            function Derma_Anim(name, panel, func)
                local anim = {}
                anim.Name = name
                anim.Panel = panel
                anim.Func = func
                setmetatable(anim, DermaAnimation)
                return anim
            end
            "#,
        );

        let file_id = ws.def_file(
            "lua/vgui/anim_panel.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
                self.animSlide = Derma_Anim("Anim", self, self.AnimSlide)
            end

            function PANEL:Think()
                self.animSlide:Run()
            end

            function PANEL:AnimSlide(anim, delta, data)
            end

            derma.DefineControl("AnimPanel", "Description", PANEL, "DPanel")
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_fields: Vec<_> = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code == Some(NumberOrString::String("undefined-field".to_string()))
            })
            .collect();

        assert!(
            undefined_fields.is_empty(),
            "unexpected undefined-field diagnostics for self.animSlide: {undefined_fields:?}"
        );
    }

    /// Regression: when PANEL is aliased (`local OLD = PANEL`), then PANEL is
    /// reassigned (`PANEL = {}`), and a method is added via the OLD alias
    /// (`function OLD:OldOnly() end`), the fallback member transfer must NOT
    /// carry `OldOnly` into the new panel class. The member belongs to the
    /// original initializer table through the OLD alias, not to the reassigned
    /// PANEL table that is being registered.
    ///
    /// The risk: `collect_panel_member_source_ranges` includes the initializer
    /// table range as a fallback source. If `OldOnly`'s position falls within
    /// `[latest_write_position, register_position)` of the PANEL decl, the
    /// position-slicing filter could wrongly transfer it to NewPanel.
    #[gtest]
    fn test_vgui_register_alias_after_reassignment_does_not_transfer_aliased_members() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/alias_after_reassign.lua",
            r#"
            local PANEL = {}
            local OLD = PANEL
            PANEL = {}
            function OLD:OldOnly() end
            vgui.Register("NewPanel", PANEL, "DPanel")
        "#,
        );

        let db = ws.get_db_mut();
        let new_panel_class_id = LuaTypeDeclId::global("NewPanel");

        assert!(
            db.get_type_index()
                .get_type_decl(&new_panel_class_id)
                .is_some(),
            "NewPanel class should be created"
        );

        let new_panel_members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(new_panel_class_id.clone()))
            .map(|members| {
                members
                    .iter()
                    .filter_map(|member| member.get_key().get_name().map(ToString::to_string))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();

        assert!(
            !new_panel_members.contains(&"OldOnly".to_string()),
            "NewPanel should NOT inherit OldOnly from the aliased OLD table, got {new_panel_members:?}"
        );
    }

    #[gtest]
    fn test_vgui_constructor_field_type_visible_to_earlier_method_body() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        ws.def(
            r#"
            ---@class Panel
            ---@class DPanel: Panel
            ---@class DHTML: DPanel
            function DHTML:RunJavascript(code) end

            ---@attribute builtin_alias(name: string)
            ---@[builtin_alias("pairs")]
            function _G.pairs(value) end

            vgui = {}

            ---@generic T: Panel
            ---@overload fun(classname: string, parent?: Panel, name?: string): Panel?
            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@param classname `T`
            ---@[call_arg("gmod.vgui_panel", "parent")]
            ---@param parent Panel?
            ---@param name string?
            ---@return (instance) T?
            function vgui.Create(classname, parent, name) end

            ---@[call_arg("gmod.vgui_panel", "define")]
            ---@param name string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param panel table
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param base string
            function vgui.Register(name, panel, base) end
            "#,
        );

        let path = "lua/vgui/constructor_field_order.lua";
        let finite_source = r#"
            local Handler = {}

            function Handler:Refresh()
                self.html:RunJavascript("refresh()")
            end

            function Handler:Init()
                for method_name in pairs {
                    UpdateSettings = true,
                    AddSession = true,
                } do
                    self[method_name] = function() end
                end
                self.html = vgui.Create("DHTML", self)
            end

            function Handler:Cleanup()
                self.html = nil
            end
            "#;
        let file_id = ws.def_file(path, finite_source);

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();

        assert!(
            diagnostics.iter().all(|diagnostic| diagnostic.code
                != Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "a constructor-assigned field should be available to sibling method bodies regardless of declaration order: {diagnostics:?}"
        );

        let reassigned_before_source = r#"
            local Handler = {}

            ---@return string
            function DynamicMethodName() end

            function Handler:Refresh()
                self.html:RunJavascript("refresh()")
            end

            function Handler:Init()
                self.html = vgui.Create("DHTML", self)
                for method_name in pairs({
                    UpdateSettings = true,
                    AddSession = true,
                }) do
                    method_name = DynamicMethodName()
                    self[method_name] = function() end
                end
            end
            "#;
        let uri = ws.virtual_url_generator.new_uri(path);
        ws.analysis
            .update_file_text_only(&uri, reassigned_before_source.to_string());
        ws.analysis.reindex_files(vec![file_id]);

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diagnostic| diagnostic.code
                != Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "a concrete named field assignment is preferred over a same-function wildcard key write: {diagnostics:?}"
        );

        let reassigned_after_source = r#"
            local Handler = {}

            ---@return string
            function DynamicMethodName() end

            function Handler:Refresh()
                self.html:RunJavascript("refresh()")
            end

            function Handler:Init()
                for method_name in pairs({
                    UpdateSettings = true,
                    AddSession = true,
                }) do
                    self[method_name] = function() end
                    method_name = DynamicMethodName()
                end
                self.html = vgui.Create("DHTML", self)
            end
            "#;
        ws.analysis
            .update_file_text_only(&uri, reassigned_after_source.to_string());
        ws.analysis.reindex_files(vec![file_id]);

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diagnostic| diagnostic.code
                != Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "a reassignment after the indexed write should not make that write a wildcard: {diagnostics:?}"
        );

        ws.analysis
            .update_file_text_only(&uri, finite_source.to_string());
        ws.analysis.reindex_files(vec![file_id]);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diagnostic| diagnostic.code
                != Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "removing the reassignment should remove the wildcard on incremental reindex: {diagnostics:?}"
        );
    }

    fn gm_signature_return_type(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        method: &str,
    ) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let root = semantic_model.get_root();
        let closure = root
            .descendants::<LuaFuncStat>()
            .find(|stat| match stat.get_func_name() {
                Some(LuaVarExpr::IndexExpr(index_expr)) => {
                    matches!(
                        index_expr.get_index_key(),
                        Some(LuaIndexKey::Name(name)) if name.get_name_text() == method
                    )
                }
                _ => false,
            })
            .and_then(|stat| stat.get_closure())
            .expect("expected GM method closure");
        let signature_id = LuaSignatureId::from_closure(file_id, &closure);
        semantic_model
            .get_db()
            .get_signature_index()
            .get(&signature_id)
            .expect("expected signature")
            .get_return_type()
    }

    /// Re-indexing a file whose hook returns `self.BaseClass:Hook()` must not
    /// change the inferred return. Cold analysis settles the call to the
    /// derived gamemode's synthesized `BaseClass` member; a no-op reindex used
    /// to keep a leftover `Unknown` arm instead.
    #[gtest]
    fn test_derived_gamemode_baseclass_return_converges_on_reindex() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_ids = ws.def_files(vec![
            // Stand-in for the shipped annotations library: `GM` carries a
            // generic `BaseClass` table field, and the base hook returns a
            // concrete type. `gamemode_sandbox` itself has no real files — it
            // is materialized empty by `DeriveGamemode` with `GM` as super.
            (
                "annotations/gm.lua",
                r#"
                ---@class GM
                ---@field BaseClass table
                ---@return boolean
                function GM:PhysgunPickup(player, entity) end
                "#,
            ),
            (
                "gamemode/init.lua",
                r#"
                DeriveGamemode("sandbox")
                "#,
            ),
            (
                "gamemode/cl_init.lua",
                r#"
                DeriveGamemode("sandbox")
                "#,
            ),
            (
                "gamemode/sv_hooks.lua",
                r#"
                function GM:PhysgunPickup(player, entity)
                    if entity then
                        return false
                    end
                    return self.BaseClass:PhysgunPickup(player, entity)
                end
                "#,
            ),
        ]);
        let hooks_file = file_ids[3];

        let cold = gm_signature_return_type(&mut ws, hooks_file, "PhysgunPickup");
        ws.analysis.reindex_files(vec![hooks_file]);
        let warm = gm_signature_return_type(&mut ws, hooks_file, "PhysgunPickup");
        assert_eq!(warm, cold, "cold={cold:?} warm={warm:?}");
    }

    #[gtest]
    fn test_vgui_named_field_preferred_over_global_pairs_override_wildcard() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        ws.def(
            r#"
            ---@class Panel
            ---@class DPanel: Panel
            ---@class DHTML: DPanel
            function DHTML:RunJavascript(code) end

            vgui = {}

            ---@generic T: Panel
            ---@overload fun(classname: string, parent?: Panel, name?: string): Panel?
            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@param classname `T`
            ---@[call_arg("gmod.vgui_panel", "parent")]
            ---@param parent Panel?
            ---@param name string?
            ---@return (instance) T?
            function vgui.Create(classname, parent, name) end

            ---@[call_arg("gmod.vgui_panel", "define")]
            ---@param name string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param panel table
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param base string
            function vgui.Register(name, panel, base) end
            "#,
        );

        let file_id = ws.def_file(
            "lua/vgui/constructor_field_pairs_override.lua",
            r#"
            function _G.pairs(value) end

            local Handler = {}

            function Handler:Refresh()
                self.html:RunJavascript("refresh()")
            end

            function Handler:Init()
                self.html = vgui.Create("DHTML", self)
                for method_name in pairs({
                    UpdateSettings = true,
                    AddSession = true,
                }) do
                    self[method_name] = function() end
                end
            end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diagnostic| diagnostic.code
                != Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "a concrete named field assignment is preferred even when pairs is not the builtin: {diagnostics:?}"
        );

        let other_file_id = ws.def_file(
            "lua/vgui/constructor_field_workspace_pairs_override.lua",
            r#"
            local Handler = {}

            function Handler:Refresh()
                self.html:RunJavascript("refresh()")
            end

            function Handler:Init()
                self.html = vgui.Create("DHTML", self)
                for method_name in pairs({
                    UpdateSettings = true,
                    AddSession = true,
                }) do
                    self[method_name] = function() end
                end
            end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(other_file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diagnostic| diagnostic.code
                != Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "a concrete named field assignment is preferred even when pairs is overridden in another file: {diagnostics:?}"
        );
    }

    #[gtest]
    fn vgui_instance_field_guard_keeps_its_own_coordinate_pair() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let project = ws.virtual_url_generator.new_path("coordinate_project");
        let library = ws.virtual_url_generator.new_path("coordinate_annotations");
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.prioritize_gmod_annotations_library(library.to_str().unwrap().to_string());
        ws.update_emmyrc(emmyrc);
        ws.enable_check(DiagnosticCode::UndefinedField);
        ws.analysis.set_workspace_roots([
            &crate::WorkspaceFolder::new(project.clone(), false),
            &crate::WorkspaceFolder::new(library.clone(), true),
        ]);

        let probe = project.join("lua/autorun/client/probe.lua");
        ws.analysis.update_files_by_path(vec![
            (
                library.join("controls.lua"),
                Some(
                    r#"
            ---@class Panel
            ---@field x number
            ---@field y number
            Panel = {}
            ---@param screenX number
            ---@param screenY number
            ---@return number # x
            ---@return number # y
            function Panel:ScreenToLocal(screenX, screenY) end

            ---@class DPanel: Panel
            DPanel = {}
            vgui = {}
            ---@generic T: Panel
            ---@overload fun(classname: string, parent?: Panel, name?: string): Panel?
            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@param classname `T`
            ---@[call_arg("gmod.vgui_panel", "parent")]
            ---@param parent Panel?
            ---@param name string?
            ---@return (instance) T?
            function vgui.Create(classname, parent, name) end

            derma = {}
            ---@generic T: Panel
            ---@[call_arg("gmod.vgui_panel", "define_control")]
            ---@param name string
            ---@param description string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param tab T
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param base string
            ---@return T
            function derma.DefineControl(name, description, tab, base) end

            gui = {}
            ---@return number # x
            ---@return number # y
            function gui.MousePos() end
            ---@return number
            function gui.MouseX() end
            ---@return number
            function gui.MouseY() end
            MOUSE_LEFT = 1
            "#
                    .to_string(),
                ),
            ),
            (
                project.join("lua/vgui/foreign_panel.lua"),
                Some(
                    r#"
            local class = "Photon2HUD"
            local base = "DPanel"
            ---@class Photon2HUD : Panel
            local PANEL = {}
            function PANEL:OnMousePressed()
                self.Dragging = {gui.MouseX() - self.x, gui.MouseY() - self.y}
            end
            function PANEL:OnMouseReleased()
                self.Dragging = nil
            end
            function PANEL:Think()
                if self.Dragging then
                    local x, y = self.Dragging[1], self.Dragging[2]
                end
            end
            derma.DefineControl(class, "", PANEL, base)
            "#
                    .to_string(),
                ),
            ),
            (
                probe.clone(),
                Some(
                    r#"
            function dispatch_CreateMap(width, height)
                local map_Menu = vgui.Create("DPanel")
                map_Menu.Dragging = false
                map_Menu.Paint = function(self, w, h)
                    if map_Menu.Dragging then
                        local mx, my = map_Menu:ScreenToLocal(gui.MousePos())
                        local dmx, dmy = map_Menu.Dragging[1] - mx, map_Menu.Dragging[2] - my
                    end
                end
                function map_Menu:OnMousePressed(mc)
                    if mc == MOUSE_LEFT then
                        map_Menu.Dragging = {map_Menu:ScreenToLocal(gui.MousePos())}
                    end
                end
                function map_Menu:OnMouseReleased(mc)
                    if mc == MOUSE_LEFT and map_Menu.Dragging then
                        map_Menu.Dragging = false
                    end
                end
            end

            ---@class KnownCoordinates
            ---@field x number
            ---@type KnownCoordinates
            local incorrect = { x = 0 }
            local unused = incorrect.absent
            "#
                    .to_string(),
                ),
            ),
        ]);
        let file_id = ws
            .analysis
            .get_file_id(&crate::file_path_to_uri(&probe).unwrap())
            .unwrap();
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap();
        let undefined_fields: Vec<_> = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedField.get_name().to_string(),
                    ))
            })
            .map(|diagnostic| diagnostic.message.trim())
            .collect();
        assert_eq!(undefined_fields, ["Undefined field `absent`."]);
    }

    #[gtest]
    fn test_vgui_registered_panel_field_preserves_constructor_subclass() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.enable_check(DiagnosticCode::UndefinedMethod);

        ws.def(
            r#"
            ---@class Panel
            ---@class DPanel: Panel
            function DPanel:SetPaintBackground(enabled) end
            ---@class DDragBase: DPanel
            ---@class DListLayout: DDragBase
            ---@class DVScrollBar: Panel
            function DVScrollBar:SetUp(bar_size, canvas_size) end
            ---@class EditablePanel: Panel
            ---@class DFrame: EditablePanel
            function DFrame:ShowCloseButton(show) end
            function DFrame:Close() end
            ---@class (partial) DDrawer: Panel
            local DDrawer = {}
            function DDrawer:Close() end

            vgui = {}
            ---@generic T: Panel
            ---@overload fun(classname: string, parent?: Panel, name?: string): Panel?
            ---@[call_arg("gmod.vgui_panel", "reference")]
            ---@param classname `T`
            ---@[call_arg("gmod.vgui_panel", "parent")]
            ---@param parent Panel?
            ---@return (instance) T?
            function vgui.Create(classname, parent) end

            ---@[call_arg("gmod.vgui_panel", "define")]
            ---@param name string
            ---@[call_arg("gmod.vgui_panel", "table")]
            ---@param panel table
            ---@[call_arg("gmod.vgui_panel", "base")]
            ---@param base string
            function vgui.Register(name, panel, base) end
            "#,
        );

        let file_id = ws.def_file(
            "lua/vgui/registered_panel_field.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
                local left_menu = vgui.Create("DListLayout", self)
                self.left_menu = left_menu
                self.scroll_bar = vgui.Create("DVScrollBar", self)
            end

            function PANEL:OnThemeChange()
                self.left_menu:SetPaintBackground(true)
                self.scroll_bar:SetUp(10, 20)
            end

            function PANEL:CreateFindWindow()
                self.find_window = vgui.Create("DFrame", self)
                local pnl = self.find_window
                pnl:ShowCloseButton(true)
                local old = pnl.Close
                function pnl.Close()
                    old(pnl)
                end
            end

            vgui.Register(TabHandler.ControlName, PANEL, "Panel")
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diagnostic| diagnostic.code
                != Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "a registered panel field should retain the vgui.Create subclass: {diagnostics:?}"
        );

        let mutable_file_id = ws.def_file(
            "lua/vgui/mutable_panel_alias.lua",
            r#"
            local panel = vgui.Create("DFrame")
            panel = vgui.Create("DDrawer")
            panel:ShowCloseButton(true)
            "#,
        );
        let mutable_diagnostics = ws
            .analysis
            .diagnose_file(mutable_file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            mutable_diagnostics.iter().any(|diagnostic| diagnostic.code
                == Some(NumberOrString::String(
                    DiagnosticCode::UndefinedMethod.get_name().to_string()
                ))),
            "a later incompatible assignment must not be replaced by the initializer subtype: {mutable_diagnostics:?}"
        );
    }

    #[gtest]
    fn test_scripted_entity_self_semantic_decl_resolves_to_local_self_decl() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def_files(vec![
            (
                "lua/entities/custom_car/shared.lua",
                r#"
                ENT.Type = "anim"
                ENT.Base = "base_anim"
                "#,
            ),
            (
                "lua/entities/custom_car/init.lua",
                r#"
                function ENT:OnSeatInput(seatIndex, action, pressed)
                    local s = self
                end
                "#,
            ),
        ]);

        let car_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/custom_car/init.lua");
        let car_init_id = ws.analysis.get_file_id(&car_uri).unwrap();
        let sm = ws
            .analysis
            .compilation
            .get_semantic_model(car_init_id)
            .unwrap();
        let root = sm.get_root();

        let mut found_self = false;
        for node in root.descendants::<LuaAst>() {
            if let LuaAst::LuaNameExpr(name_expr) = &node {
                if name_expr.get_name_text().as_deref() == Some("self") {
                    found_self = true;
                    let decl_id = sm.find_decl(
                        name_expr.syntax().clone().into(),
                        crate::SemanticDeclLevel::NoTrace,
                    );
                    assert!(
                        matches!(decl_id, Some(LuaSemanticDeclId::LuaDecl(_))),
                        "self should resolve to local self decl, got: {decl_id:?}"
                    );
                    let self_type =
                        sm.infer_expr(glua_parser::LuaExpr::NameExpr(name_expr.clone()));
                    assert_eq!(
                        self_type,
                        Ok(LuaType::Def(LuaTypeDeclId::global("custom_car"))),
                        "self type should be Def(custom_car)"
                    );
                }
            }
        }
        assert!(found_self, "should find self NameExpr");
    }

    #[gtest]
    fn test_scripted_entity_inherited_method_call_inference() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def_files(vec![
            (
                "lua/entities/base_vehicle/shared.lua",
                r#"
                ENT.Type = "anim"
                ENT.Base = "base_anim"

                ---@param seatIndex number
                ---@param action string
                ---@return boolean
                function ENT:GetInputBool(seatIndex, action)
                    return true
                end
                "#,
            ),
            (
                "lua/entities/custom_car/shared.lua",
                r#"
                ENT.Type = "anim"
                ENT.Base = "base_vehicle"
                "#,
            ),
            (
                "lua/entities/custom_car/init.lua",
                r#"
                function ENT:OnSeatInput(seatIndex, action, pressed)
                    local result = self:GetInputBool(seatIndex, action)
                end
                "#,
            ),
        ]);

        let car_uri = ws
            .virtual_url_generator
            .new_uri("lua/entities/custom_car/init.lua");
        let car_init_id = ws.analysis.get_file_id(&car_uri).unwrap();
        let sm = ws
            .analysis
            .compilation
            .get_semantic_model(car_init_id)
            .unwrap();
        let root = sm.get_root();

        let mut found_call = false;
        for node in root.descendants::<LuaAst>() {
            if let LuaAst::LuaCallExpr(call_expr) = &node {
                if call_expr
                    .syntax()
                    .text()
                    .to_string()
                    .contains("GetInputBool")
                {
                    found_call = true;
                    let call_type =
                        sm.infer_expr(glua_parser::LuaExpr::CallExpr(call_expr.clone()));
                    assert_eq!(
                        call_type,
                        Ok(LuaType::Boolean),
                        "self:GetInputBool(...) should infer as Boolean return type"
                    );
                }
            }
        }
        assert!(found_call, "should find GetInputBool CallExpr");
    }

    /// Two addons ship an `init.lua` for one class. Their `NetworkVar` calls are replayed into
    /// a delegating class in the order `build_class_file_map` produced, and `add_call` dedups on
    /// a syntax id that carries no file id, so the same byte offsets in both files collide and
    /// the later file wins. That order has to come from the paths, not from file ids, which
    /// differ between a cold build and an incremental session.
    fn delegating_members_for_class_file_order(reversed: bool) -> Vec<String> {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let first = (
            "lua/entities/target_ent/init.lua",
            r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("String", "Alpha")
                end
            "#,
        );
        let second = (
            "addons/z_other/lua/entities/target_ent/init.lua",
            r#"
                function ENT:SetupDataTables()
                    self:NetworkVar("String", "Bravo")
                end
            "#,
        );

        if reversed {
            ws.def_file(second.0, second.1);
            ws.def_file(first.0, first.1);
        } else {
            ws.def_file(first.0, first.1);
            ws.def_file(second.0, second.1);
        }
        ws.def_file(
            "lua/entities/delegating_ent/init.lua",
            r#"
                function ENT:SetupDataTables()
                    scripted_ents.GetMember("target_ent", "SetupDataTables")(self)
                end
            "#,
        );

        let db = ws.get_db_mut();
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("delegating_ent"));
        let mut member_names = db
            .get_member_index()
            .get_members(&owner)
            .expect("expected members")
            .iter()
            .filter_map(|member| member.get_key().get_name().map(|name| name.to_string()))
            .collect::<Vec<_>>();
        member_names.sort();
        member_names
    }

    #[gtest]
    fn test_class_file_order_does_not_depend_on_definition_order() {
        let forward = delegating_members_for_class_file_order(false);
        let reversed = delegating_members_for_class_file_order(true);

        assert!(
            forward.iter().any(|name| name.starts_with("Get")),
            "fixture produced no synthesized members: {forward:?}"
        );
        assert_eq!(forward, reversed);
    }

    /// A `PANEL` block with no `vgui.Register` before the next `PANEL = {}`
    /// keeps the `PANEL` fallback owner; another file's *global* `PANEL`
    /// registration must not rebind it later.
    ///
    /// CityRP's `cl_categorylist.lua` has four `PANEL` regions and the third
    /// is a bare `PANEL = {}` + `AccessorFunc` block that is never registered.
    /// `cl_credits.lua` binds a *global* `PANEL` to `cityrp_credits`. When the
    /// local file is re-analysed while that global binding exists, the
    /// unregistered region's members must still resolve `PANEL` locally —
    /// they must not move to `Type(cityrp_credits)`.
    #[gtest]
    fn test_unregistered_local_panel_region_is_not_rebound_by_global_panel() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/vgui/0_accessor_builtin.lua",
            r#"
            ---@class PANEL
            PANEL = {}

            ---@accessorfunc 3
            ---@param tbl any
            ---@param varname string
            ---@param name string
            function AccessorFunc(tbl, varname, name) end
        "#,
        );
        // Analysed first (path sorts earlier): a *local* PANEL whose middle
        // region is never registered.
        let local_source = r#"
            local PANEL = {}
            vgui.Register("PanelA", PANEL, "Panel")
            PANEL = {}
            AccessorFunc(PANEL, "text", "Text")
            PANEL = {}
            vgui.Register("PanelB", PANEL, "Panel")
        "#;
        let local_file = ws.def_file("lua/vgui/a_local_panel.lua", local_source);
        // Analysed second: binds the *global* PANEL to its own class. The
        // register call sits past the local file's member offsets so the
        // registration-region position window would admit the foreign
        // members if the gather reached them.
        let global_source = r#"
            PANEL = {}
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            -- filler
            vgui.Register("cityrp_credits", PANEL, "Panel")
            local PANEL = {}
            vgui.Register("OtherGlobalPanelClass", PANEL, "Panel")
        "#;
        let global_file = ws.def_file("lua/vgui/b_global_panel.lua", global_source);

        let owner_of = |db: &crate::DbIndex, key: &str| {
            db.get_member_index()
                .get_file_members(local_file)
                .iter()
                .filter(|m| m.get_key().get_name().is_some_and(|n| n == key))
                .filter_map(|m| db.get_member_index().get_member_owner(&m.get_id()).cloned())
                .collect::<Vec<_>>()
        };
        let assert_local_owner = |db: &crate::DbIndex, when: &str| {
            for key in ["SetText", "GetText"] {
                let owners = owner_of(db, key);
                assert!(
                    !owners.is_empty(),
                    "expected {key} member in local panel file ({when})"
                );
                for owner in owners {
                    assert_ne!(
                        owner,
                        LuaMemberOwner::Type(LuaTypeDeclId::global("cityrp_credits")),
                        "{key} must not be rebound to the other file's global PANEL class ({when})"
                    );
                }
            }
        };
        assert_local_owner(ws.get_db_mut(), "cold");

        // Re-analyse the *registering* file: its synthesis gathers the member
        // history of its global `PANEL = {}` literal, which canonicalizes to
        // `Type(PANEL)` — the shared owner the local file's unregistered
        // AccessorFunc members also sit under. Without a file filter the
        // transfer sweeps the foreign members into `cityrp_credits`.
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/vgui/b_global_panel.lua");
        ws.analysis
            .update_file_text_only(&uri, global_source.to_string())
            .expect("restage global file");
        ws.analysis.reindex_files(vec![global_file]);
        assert_local_owner(ws.get_db_mut(), "warm");
    }

    /// `self.Entity` inside an entity-scope method is the canonical scripted
    /// entity back-reference: every ENT script table carries an `Entity` member
    /// holding the backing engine entity. Declared `self`, the read resolves to
    /// the scoped class through the `ENT` super type.
    #[gtest]
    fn test_entity_scope_self_entity_back_reference() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/autorun/ent_lib.lua",
            r#"
            ---@class Entity
            function Entity:DrawModel() end

            ---@class ENTITY : Entity
            ENTITY = {}

            ---@class ENT : ENTITY
            ---@field Entity self
            ENT = {}
        "#,
        );

        let file_id = ws.def_file(
            "entities/entities/ent_fballoon/cl_init.lua",
            r#"
            function ENT:Draw()
                self.Entity:DrawModel()
            end
        "#,
        );

        let ty = index_expr_type(&mut ws, file_id, "self.Entity");
        assert_eq!(
            ty,
            LuaType::Def(LuaTypeDeclId::global("ent_fballoon")),
            "self.Entity should resolve to the scoped entity class, got {ty:?}"
        );

        let diags = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .expect("diagnostics");
        let field_diags: Vec<_> = diags
            .iter()
            .filter(|d| {
                matches!(
                    d.code,
                    Some(NumberOrString::String(ref c))
                        if c == "undefined-field" || c == "unchecked-nil-access"
                )
            })
            .collect();
        assert!(
            field_diags.is_empty(),
            "self.Entity should not be flagged, got {field_diags:?}"
        );
    }

    /// `ent.Entity` is a self-reference: the field returns the entity itself via
    /// script-table delegation. Declared `self` on both `ENT` and `Entity`, the
    /// member read must resolve to the receiver's type so `GetClass` guards
    /// narrow `ent.Entity` too. `ENT.Entity` is declared `self` because the
    /// scoped class's `ENT` super type shadows `Entity`'s member.
    #[gtest]
    fn test_entity_self_back_reference_resolves_receiver_type() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "lua/autorun/ent_lib.lua",
            r#"
            ---@class Entity
            ---@field Entity self

            ---@class ENTITY : Entity
            ENTITY = {}

            ---@class ENT : ENTITY
            ---@field Entity self
            ENT = {}

            ---@class TraceResult
            ---@field Entity Entity

            ---@param p Entity
            ---@return TraceResult
            function GetEyeTrace(p) end
        "#,
        );

        ws.def_file(
            "entities/entities/cityrp_farmplot/init.lua",
            r#"
            function ENT:GetIsSoiled() end
        "#,
        );

        let file_id = ws.def_file(
            "lua/test/plant.lua",
            r#"
            local function f(player)
                local trace = GetEyeTrace(player).Entity
                if trace:GetClass() == "cityrp_farmplot" then
                    trace.Entity:GetIsSoiled()
                end
            end
        "#,
        );

        let ty = index_expr_type(&mut ws, file_id, "trace.Entity");
        assert_eq!(
            ty,
            LuaType::Ref(LuaTypeDeclId::global("cityrp_farmplot")),
            "trace.Entity should resolve to the narrowed receiver type, got {ty:?}"
        );

        let diags = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .expect("diagnostics");
        let field_diags: Vec<_> = diags
            .iter()
            .filter(|d| {
                matches!(
                    d.code,
                    Some(NumberOrString::String(ref c))
                        if c == "undefined-field"
                            || c == "unchecked-nil-access"
                            || c == "infer-unguarded-child"
                )
            })
            .collect();
        assert!(
            field_diags.is_empty(),
            "guarded trace.Entity access should not be flagged, got {field_diags:?}"
        );
    }

    fn base_test_workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc
            .gmod
            .scripted_class_scopes
            .set_include(vec![legacy_scope("entities/**")]);
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/autorun/ent_lib.lua",
            r#"
            ---@class Entity

            ---@return string
            function Entity:GetOwnerClass() end

            ---@class ENTITY : Entity
            ENTITY = {}

            ---@class ENT : ENTITY
            ENT = {}

            scripted_ents = {}

            ---@[call_arg("gmod.scripted_class", "class_name")]
            ---@param name string
            ---@[call_arg("gmod.scripted_class", "based_on")]
            ---@param base string
            ---@return boolean
            function scripted_ents.IsBasedOn(name, base) end

            ---@param ent Entity
            function Use(ent) end
        "#,
        );
        ws.def_file(
            "entities/entities/mech_base/shared.lua",
            r#"
            function ENT:Disposition() end
        "#,
        );
        ws
    }

    fn file_has_diagnostic(
        ws: &mut VirtualWorkspace,
        file_id: crate::FileId,
        code: DiagnosticCode,
    ) -> bool {
        ws.analysis.diagnostic.enable_only(code);
        let name = Some(NumberOrString::String(code.get_name().to_string()));
        ws.analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .iter()
            .any(|diagnostic| diagnostic.code == name)
    }

    #[gtest]
    fn test_is_based_on_class_name_test_narrows_the_entity_to_the_base() {
        let mut ws = base_test_workspace();
        let file_id = ws.def_file(
            "lua/test/hooks.lua",
            r#"
            ---@param ent Entity
            local function f(ent)
                if scripted_ents.IsBasedOn(ent:GetClass(), "mech_base") then
                    Use(ent.Disposition)
                end
            end
        "#,
        );

        let ty = index_expr_type(&mut ws, file_id, "ent.Disposition");
        assert_that!(ws.humanize_type(ty), contains_substring("fun"));
        assert!(!file_has_diagnostic(
            &mut ws,
            file_id,
            DiagnosticCode::InferUnguardedChild
        ));
    }

    #[gtest]
    fn test_is_based_on_early_return_narrows_the_rest_of_the_block() {
        let mut ws = base_test_workspace();
        let file_id = ws.def_file(
            "lua/test/skins.lua",
            r#"
            ---@param ent Entity
            local function f(ent)
                if not scripted_ents.IsBasedOn(ent:GetClass(), "mech_base") then return false end
                ent:Disposition()
            end
        "#,
        );

        assert!(!file_has_diagnostic(
            &mut ws,
            file_id,
            DiagnosticCode::InferUnguardedChild
        ));
    }

    #[gtest]
    fn test_is_based_on_another_entity_class_leaves_the_entity_alone() {
        let mut ws = base_test_workspace();
        let file_id = ws.def_file(
            "lua/test/other.lua",
            r#"
            ---@param ent Entity
            ---@param other Entity
            local function f(ent, other)
                if scripted_ents.IsBasedOn(other:GetClass(), "mech_base") then
                    ent:Disposition()
                end
            end
        "#,
        );

        assert!(file_has_diagnostic(
            &mut ws,
            file_id,
            DiagnosticCode::InferUnguardedChild
        ));
    }

    #[gtest]
    fn test_is_based_on_an_unmarked_getter_leaves_the_entity_alone() {
        let mut ws = base_test_workspace();
        let file_id = ws.def_file(
            "lua/test/owner.lua",
            r#"
            ---@param ent Entity
            local function f(ent)
                if scripted_ents.IsBasedOn(ent:GetOwnerClass(), "mech_base") then
                    ent:Disposition()
                end
            end
        "#,
        );

        assert!(file_has_diagnostic(
            &mut ws,
            file_id,
            DiagnosticCode::InferUnguardedChild
        ));
    }

    #[gtest]
    fn test_class_name_equality_with_an_unmarked_getter_leaves_the_entity_alone() {
        let mut ws = base_test_workspace();
        let file_id = ws.def_file(
            "lua/test/owner.lua",
            r#"
            ---@param ent Entity
            local function f(ent)
                if ent:GetOwnerClass() == "mech_base" then
                    ent:Disposition()
                end
            end
        "#,
        );

        assert!(file_has_diagnostic(
            &mut ws,
            file_id,
            DiagnosticCode::InferUnguardedChild
        ));
    }

    #[gtest]
    fn test_class_name_equality_narrows_an_untyped_receiver_through_the_marked_getter() {
        let mut ws = base_test_workspace();
        let file_id = ws.def_file(
            "lua/test/untyped.lua",
            r#"
            local function f(ent, other)
                if ent:GetClass() == "mech_base" then
                    Use(ent.Disposition)
                end
                if other:GetOwnerClass() == "mech_base" then
                    Use(other.Disposition)
                end
            end
        "#,
        );

        let narrowed = index_expr_type(&mut ws, file_id, "ent.Disposition");
        assert_that!(ws.humanize_type(narrowed), contains_substring("fun"));
        let untouched = index_expr_type(&mut ws, file_id, "other.Disposition");
        assert_that!(ws.humanize_type(untouched), not(contains_substring("fun")));
    }

    #[gtest]
    fn test_vgui_create_field_keeps_created_class_when_registration_binds_after_statements() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        let file_ids = ws.def_files(vec![
            (
                "annotations/panel.lua",
                r#"
                ---@meta
                ---@class Panel
                Panel = Panel or {}

                ---@class (partial) DPanel : Panel
                local DPanel = {}

                ---@class (partial) DImage : DPanel
                local DImage = {}

                ---@param strImage string
                ---@param strBackup? string
                function DImage:SetImage(strImage, strBackup) end
                "#,
            ),
            (
                "annotations/vgui.lua",
                r#"
                ---@meta
                vgui = {}
                derma = {}

                ---@generic T: Panel
                ---@overload fun(classname: string, parent?: Panel, name?: string): Panel?
                ---@[call_arg("gmod.vgui_panel", "reference")]
                ---@param classname `T`
                ---@[call_arg("gmod.vgui_panel", "parent")]
                ---@param parent Panel?
                ---@param name string?
                ---@return (instance) T?
                function vgui.Create(classname, parent, name) end

                ---@[call_arg("gmod.vgui_panel", "define_control")]
                ---@param name string
                ---@param description string
                ---@[call_arg("gmod.vgui_panel", "table")]
                ---@param tab table
                ---@[call_arg("gmod.vgui_panel", "base")]
                ---@param derive string
                function derma.DefineControl(name, description, tab, derive) end
                "#,
            ),
            (
                "gamemodes/cityrp/gamemode/core/derma/cl_hud_vehicle.lua",
                r#"
                local PANEL = {}

                function PANEL:Init()
                    self.fuelPanel = vgui.Create("DImage", self)
                end

                function PANEL:Think()
                    self.fuelPanel:SetImage("a.png", "b.png")
                end

                derma.DefineControl("HudVehicle", "", PANEL, "DPanel")
                "#,
            ),
        ]);
        let hud_file_id = *file_ids.last().expect("hud file");

        let mut field_type =
            index_expr_prefix_type(&mut ws, hud_file_id, "self.fuelPanel:SetImage");
        while let LuaType::Instance(instance) = field_type {
            field_type = instance.get_base().clone();
        }
        assert_eq!(field_type, LuaType::Ref(LuaTypeDeclId::global("DImage")));
    }

    #[test]
    fn test_derma_define_control_resolves_local_base_variable() {
        assert_derma_define_control_resolves_local_base(r#"local base = "DFrame""#);
    }

    #[test]
    fn test_derma_define_control_resolves_documented_local_base() {
        assert_derma_define_control_resolves_local_base(
            r#"---@type "DFrame"
                local base = "DFrame""#,
        );
    }

    fn assert_derma_define_control_resolves_local_base(base_decl: &str) {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let source = r#"
                local class = "MyLocalBaseFrame"
                BASE_DECL
                local PANEL = {}

                function PANEL:Init()
                    self:SetTitle("Hello")
                    self:SetSize(100, 100)
                end

                derma.DefineControl(class, "", PANEL, base)
                "#
        .replace("BASE_DECL", base_decl);
        let file_ids = ws.def_files(vec![
            (
                "annotations/vgui_stubs.lua",
                r#"
                ---@meta
                ---@class Panel
                local Panel = {}
                function Panel:SetSize(w, h) end

                ---@class DFrame : Panel
                local DFrame = {}
                function DFrame:SetTitle(title) end

                derma = {}
                ---@[call_arg("gmod.vgui_panel", "define_control")]
                ---@param name string
                ---@param description string
                ---@[call_arg("gmod.vgui_panel", "table")]
                ---@param tab table
                ---@[call_arg("gmod.vgui_panel", "base")]
                ---@param derive string
                function derma.DefineControl(name, description, tab, derive) end
                "#,
            ),
            ("addons/test/lua/vgui/cl_my_frame.lua", &source),
        ]);
        let panel_file = *file_ids.last().expect("panel file");
        let db = ws.analysis.compilation.get_db();
        let supers = db
            .get_type_index()
            .get_super_types(&LuaTypeDeclId::global("MyLocalBaseFrame"))
            .expect("MyLocalBaseFrame should have supertype");
        assert!(
            supers
                .iter()
                .any(|sup| *sup == LuaType::Ref(LuaTypeDeclId::global("DFrame"))),
            "expected DFrame supertype, got {supers:?}"
        );
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedMethod);
        let diags = ws
            .analysis
            .diagnose_file(panel_file, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diags.is_empty(),
            "expected no undefined-method, got {diags:#?}"
        );
    }
}
