//! An edit that only moves a file's statements leaves every read of them
//! holding. The workspace folds read other files' statements and survive the
//! edit, so each must come out of it settled and as a cold build has it.
#[cfg(test)]
mod test {
    use std::collections::BTreeSet;

    use crate::db_index::derivation::{DerivationId, DerivationKind, FactKey};
    use crate::{Emmyrc, VirtualWorkspace};

    const FILES: &[(&str, &str)] = &[
        (
            "lua/autorun/sh_net_helper.lua",
            r#"
            function SendThing(name, ply)
                net.Start(name)
                net.Send(ply)
            end
            util.AddNetworkString("thing")
            "#,
        ),
        (
            "lua/autorun/sh_hook_helper.lua",
            r#"
            function AddMyHook(name, fn)
                hook.Add(name, "my_hook", fn)
            end
            "#,
        ),
        (
            "lua/autorun/sh_loader.lua",
            r#"
            AddCSLuaFile("myaddon/cl_panel.lua")
            include("myaddon/sh_shared.lua")
            "#,
        ),
        (
            "lua/myaddon/sh_shared.lua",
            r#"
            MyAddon = MyAddon or {}
            function MyAddon.Ready() return true end
            "#,
        ),
        (
            "lua/myaddon/cl_panel.lua",
            r#"
            local PANEL = {}
            function PANEL:Init() self.ready = true end
            vgui.Register("MyAddonPanel", PANEL, "DPanel")
            "#,
        ),
        (
            "lua/autorun/client/cl_use_panel.lua",
            r#"
            local panel = vgui.Create("MyAddonPanel")
            panel:Init()
            "#,
        ),
        (
            "lua/autorun/sh_valid.lua",
            r#"
            function IsUsable(ent)
                return IsValid(ent) and ent.usable
            end
            "#,
        ),
        (
            "lua/autorun/server/sv_use.lua",
            r#"
            AddMyHook("Think", function() end)
            SendThing("thing", nil)
            local target = Entity(1)
            if IsUsable(target) then print(target.usable) end
            "#,
        ),
    ];

    fn workspace(files: &[(&str, &str)]) -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_gmod_type_predicates();
        ws.enable_full_diagnostic();
        ws.def_files(files.to_vec());
        ws
    }

    /// The workspace folds that read another file's statement.
    fn syntax_readers(ws: &VirtualWorkspace) -> BTreeSet<DerivationKind> {
        let graph = ws.analysis.compilation.get_db().reader_graph();
        graph
            .derivations()
            .filter(|id| id.file_id == crate::FileId::VIRTUAL)
            .filter(|id| {
                graph
                    .reads_of(*id)
                    .any(|key| matches!(key, FactKey::Syntax(_)))
            })
            .map(|id| id.kind)
            .collect()
    }

    fn assert_settled_as_cold(ws: &VirtualWorkspace, texts: &[(&str, String)], step: &str) {
        assert_eq!(ws.stale_derivations(), Vec::new(), "{step}: stale");
        assert_eq!(ws.phantom_derivations(), Vec::new(), "{step}: phantom");
        let texts = texts
            .iter()
            .map(|(path, text)| (*path, text.as_str()))
            .collect::<Vec<_>>();
        let cold = workspace(&texts);
        assert_eq!(ws.settled_digest(), cold.settled_digest(), "{step}");
    }

    #[test]
    fn moved_statements_leave_workspace_folds_settled() {
        let mut ws = workspace(FILES);
        let graph = ws.analysis.compilation.get_db().reader_graph();
        for kind in [
            DerivationKind::NetHelperNames,
            DerivationKind::GmodCallRoles,
            DerivationKind::GmodLoad,
            DerivationKind::VguiChains,
            DerivationKind::ValidGuards,
        ] {
            assert!(graph.contains(DerivationId::workspace(kind)), "{kind:?}");
        }
        assert_eq!(syntax_readers(&ws), BTreeSet::new());

        let mut texts = FILES
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect::<Vec<_>>();
        texts[0].1.insert(0, '\n');
        ws.def_file(texts[0].0, &texts[0].1);
        assert_settled_as_cold(&ws, &texts, "one file moved");

        for (_, text) in &mut texts {
            text.insert(0, '\n');
        }
        ws.def_files(
            texts
                .iter()
                .map(|(path, text)| (*path, text.as_str()))
                .collect(),
        );
        assert_settled_as_cold(&ws, &texts, "every file moved");
    }

    const VGUI_FILES: &[(&str, &str)] = &[
        (
            "lua/vgui/tab_button.lua",
            r#"
            ---@class Panel
            ---@field GetParent fun(self: Panel): Panel
            ---@class DPanel: Panel
            ---@class TabButton: Panel
            local TabButton = {}
            function TabButton:Click() end
            vgui.Register("TabButton", TabButton, "Panel")
            "#,
        ),
        (
            "lua/vgui/tabbed_frame.lua",
            r#"
            ---@class TabbedFrame: Panel
            local TabbedFrame = {}
            function TabbedFrame:Init()
                self.tabList = vgui.Create("DPanel", self)
            end
            function TabbedFrame:AddTab()
                local button = vgui.Create("TabButton", self.tabList)
            end
            vgui.Register("TabbedFrame", TabbedFrame, "Panel")
            "#,
        ),
        ("lua/autorun/sh_other.lua", "local value = 1\n"),
    ];

    fn tab_button_chain(ws: &VirtualWorkspace) -> Option<Vec<String>> {
        ws.analysis
            .compilation
            .get_db()
            .get_gmod_class_metadata_index()
            .get_vgui_panel_parent_chain(&crate::LuaTypeDeclId::global("TabButton"))
            .map(|chain| chain.iter().map(|id| id.get_name().to_string()).collect())
    }

    fn evaluations(ws: &VirtualWorkspace, kind: DerivationKind) -> usize {
        ws.analysis.compilation.last_stats().evaluations(kind)
    }

    #[test]
    fn an_edit_re_resolves_only_its_own_files_vgui_parent_calls() {
        let mut ws = workspace(VGUI_FILES);
        assert_eq!(
            tab_button_chain(&ws),
            Some(vec!["DPanel".to_string(), "TabbedFrame".to_string()])
        );
        let mut texts = VGUI_FILES
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect::<Vec<_>>();

        texts[2].1.insert(0, '\n');
        ws.def_file(texts[2].0, &texts[2].1);
        assert_eq!(evaluations(&ws, DerivationKind::VguiRelations), 1);
        assert_eq!(evaluations(&ws, DerivationKind::VguiChains), 0);
        assert_settled_as_cold(&ws, &texts, "unrelated file moved");

        texts[1].1.insert(0, '\n');
        ws.def_file(texts[1].0, &texts[1].1);
        assert_eq!(evaluations(&ws, DerivationKind::VguiChains), 0);
        assert_settled_as_cold(&ws, &texts, "parent calls moved");

        texts[1].1 = texts[1].1.replace("self.tabList)", "self)");
        ws.def_file(texts[1].0, &texts[1].1);
        assert_eq!(tab_button_chain(&ws), Some(vec!["TabbedFrame".to_string()]));
        assert_settled_as_cold(&ws, &texts, "parent call changed");
    }

    const LOCAL_HELPER: (&str, &str) = (
        "lua/autorun/sh_local_helper.lua",
        r#"
            local function send(name)
                net.Start(name)
                net.Broadcast()
            end
            function Broadcast(name)
                send(name)
            end
            "#,
    );

    fn is_helper_name(ws: &VirtualWorkspace, name: &str) -> bool {
        ws.analysis
            .compilation
            .get_db()
            .get_gmod_network_index()
            .is_helper_name(name)
    }

    #[test]
    fn an_edit_that_leaves_net_helpers_alone_does_not_fold_them_again() {
        let mut files = FILES.to_vec();
        files.push(LOCAL_HELPER);
        let mut ws = workspace(&files);
        assert!(is_helper_name(&ws, "Broadcast"));
        let mut texts = files
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect::<Vec<_>>();
        let helper = texts.len() - 1;

        texts[helper]
            .1
            .insert_str(0, "local unrelated = 1\nprint(unrelated)\n");
        ws.def_file(texts[helper].0, &texts[helper].1);
        assert_eq!(evaluations(&ws, DerivationKind::NetHelperNames), 0);
        assert_settled_as_cold(&ws, &texts, "unrelated local added");

        texts[helper]
            .1
            .push_str("function Relay(name) Broadcast(name) end\n");
        ws.def_file(texts[helper].0, &texts[helper].1);
        assert!(is_helper_name(&ws, "Relay"));
        assert_settled_as_cold(&ws, &texts, "helper added");
    }

    const REALM_BRANCHES: (&str, &str) = (
        "lua/myaddon/sh_branches.lua",
        r#"
            if SERVER then
                ServerOnly = true
            end
            "#,
    );

    #[test]
    fn an_edit_that_only_moves_load_and_realm_facts_does_not_fold_them_again() {
        let mut files = FILES.to_vec();
        files.push(REALM_BRANCHES);
        let mut ws = workspace(&files);
        let mut texts = files
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect::<Vec<_>>();
        let (loader, branches) = (2, texts.len() - 1);

        for file in [loader, branches] {
            texts[file].1.insert_str(0, "local moved = 1\n");
            ws.def_file(texts[file].0, &texts[file].1);
            assert_eq!(evaluations(&ws, DerivationKind::GmodLoad), 0);
            assert_settled_as_cold(&ws, &texts, texts[file].0);
        }

        texts[branches]
            .1
            .push_str("if CLIENT then ClientOnly = true end\n");
        ws.def_file(texts[branches].0, &texts[branches].1);
        assert_settled_as_cold(&ws, &texts, "branch added");
    }

    fn call_role_digest(ws: &VirtualWorkspace) -> Vec<String> {
        ws.analysis.compilation.get_db().call_role_digest()
    }

    #[test]
    fn call_roles_follow_a_helper_added_and_removed_as_a_cold_build_has_them() {
        let mut ws = workspace(FILES);
        let original = FILES
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect::<Vec<_>>();
        let mut texts = original.clone();
        texts[0].1.insert_str(
            0,
            "function SendOther(name, ply) SendThing(name, ply) end\n",
        );

        ws.def_file(texts[0].0, &texts[0].1);
        let digest = call_role_digest(&ws);
        assert!(digest.iter().any(|entry| entry.contains("SendOther")));
        let cold = workspace(
            &texts
                .iter()
                .map(|(path, text)| (*path, text.as_str()))
                .collect::<Vec<_>>(),
        );
        assert_eq!(digest, call_role_digest(&cold));
        assert_settled_as_cold(&ws, &texts, "helper added");

        ws.def_file(original[0].0, &original[0].1);
        assert_eq!(call_role_digest(&ws), call_role_digest(&workspace(FILES)));
        assert_settled_as_cold(&ws, &original, "helper removed");
    }

    #[test]
    fn vgui_forwarding_ignores_dot_access_but_tracks_colon_changes() {
        let base_files: Vec<(&str, &str)> = vec![
            (
                "lua/vgui/container.lua",
                r#"
                ---@class Panel
                ---@class DTileLayout: Panel
                ---@class RelayContainer: Panel
                local PANEL = {}
                function PANEL:Init()
                    self.layout = vgui.Create("DTileLayout")
                end
                function PANEL:Relay(child)
                    self.layout:Add(child)
                end
                vgui.Register("RelayContainer", PANEL, "Panel")
                "#,
            ),
            (
                "lua/vgui/child.lua",
                r#"
                ---@class ForwardChild: Panel
                local CHILD = {}
                vgui.Register("ForwardChild", CHILD, "Panel")
                "#,
            ),
            (
                "lua/autorun/client/cl_dot_user.lua",
                r#"
                local tbl = {}
                function tbl.Relay(x) return x end
                tbl.Relay(1)
                "#,
            ),
            (
                "lua/autorun/client/cl_colon_user.lua",
                r#"
                local function setup()
                    local box = vgui.Create("RelayContainer")
                    local child = vgui.Create("ForwardChild")
                    box:Relay(child)
                end
                local function unrelated()
                    return 1
                end
                "#,
            ),
        ];
        let mut ws = workspace(&base_files);
        let child_chain = |ws: &VirtualWorkspace| {
            ws.analysis
                .compilation
                .get_db()
                .get_gmod_class_metadata_index()
                .get_vgui_panel_parent_chain(&crate::LuaTypeDeclId::global("ForwardChild"))
                .map(|chain| {
                    chain
                        .iter()
                        .map(|id| id.get_name().to_string())
                        .collect::<Vec<_>>()
                })
        };
        assert_eq!(child_chain(&ws), Some(vec!["DTileLayout".to_string()]));

        let mut texts: Vec<(&str, String)> = base_files
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect();

        // Editing a file that only uses dot `.Relay` must not re-run VguiChains.
        texts[2].1.push_str("\n-- trailing comment\n");
        ws.def_file(texts[2].0, &texts[2].1);
        assert_eq!(evaluations(&ws, DerivationKind::VguiChains), 0);
        assert_settled_as_cold(&ws, &texts, "dot-access file no-op");

        texts[3].1 = texts[3].1.replace("return 1", "return 2");
        ws.def_file(texts[3].0, &texts[3].1);
        assert_settled_as_cold(&ws, &texts, "colon-access file unrelated edit");

        // Turning a dot `.Relay` into a colon `:Relay` in another file must re-run VguiChains.
        texts[2].1 = r#"
            local function second()
                local box = vgui.Create("RelayContainer")
                local child = vgui.Create("ForwardChild")
                box:Relay(child)
            end
        "#
        .to_string();
        ws.def_file(texts[2].0, &texts[2].1);
        assert!(evaluations(&ws, DerivationKind::VguiChains) > 0);
        assert_settled_as_cold(&ws, &texts, "dot turned into colon");
    }

    /// An edit that moves the chains but no forwarding method resolves no other
    /// file's calls to one again; an edit that moves a method resolves them.
    #[test]
    fn an_edit_resolves_other_files_forwarding_calls_only_when_a_method_moved() {
        let types = "---@class Panel
---@class DTileLayout: Panel
---@class DIconLayout: Panel
---@class RelayContainer: Panel
---@class ForwardChild: Panel
---@class RelayedChild: Panel
";
        let container = r#"
            local PANEL = {}
            function PANEL:Init()
                self.layout = vgui.Create("DTileLayout")
            end
            function PANEL:Relay(child)
                self.layout:Add(child)
            end
            vgui.Register("RelayContainer", PANEL, "Panel")
        "#;
        let panel = r#"
            local PANEL = {}
            function PANEL:Init()
                local child = vgui.Create("ForwardChild", self)
            end
            vgui.Register("OtherPanel", PANEL, "Panel")
        "#;
        let caller = r#"
            local box = vgui.Create("RelayContainer")
            local child = vgui.Create("RelayedChild")
            box:Relay(child)
        "#;
        let callers = (0..12)
            .map(|idx| format!("lua/autorun/client/cl_caller_{idx}.lua"))
            .collect::<Vec<_>>();
        let mut texts = vec![
            ("lua/vgui/container.lua", container.to_string()),
            ("lua/vgui/types.lua", types.to_string()),
            ("lua/vgui/panel.lua", panel.to_string()),
        ];
        texts.extend(
            callers
                .iter()
                .map(|path| (path.as_str(), caller.to_string())),
        );
        let files = texts
            .iter()
            .map(|(path, text)| (*path, text.as_str()))
            .collect::<Vec<_>>();
        let mut ws = workspace(&files);
        let runs = |ws: &VirtualWorkspace| {
            let stats = ws
                .analysis
                .compilation
                .get_db()
                .queries()
                .vgui_forwarding
                .stats();
            assert_eq!(stats.mismatches, 0);
            stats.computed + stats.recomputed
        };
        let relayed_to = |ws: &VirtualWorkspace| {
            ws.analysis
                .compilation
                .get_db()
                .get_gmod_class_metadata_index()
                .get_vgui_panel_parent_chain(&crate::LuaTypeDeclId::global("RelayedChild"))
                .map(|chain| chain[0].get_name().to_string())
        };
        assert_eq!(relayed_to(&ws), Some("DTileLayout".to_string()));

        let before = runs(&ws);
        texts[2].1 = texts[2]
            .1
            .replace(r#""ForwardChild", self"#, r#""ForwardChild""#);
        ws.def_file(texts[2].0, &texts[2].1);
        assert!(evaluations(&ws, DerivationKind::VguiChains) > 0);
        assert_eq!(runs(&ws), before);
        assert_settled_as_cold(&ws, &texts, "own parent call changed");

        texts[0].1 = texts[0].1.replace(
            r#"vgui.Create("DTileLayout")"#,
            r#"vgui.Create("DIconLayout")"#,
        );
        ws.def_file(texts[0].0, &texts[0].1);
        assert!(runs(&ws) >= before + callers.len());
        assert_eq!(relayed_to(&ws), Some("DIconLayout".to_string()));
        assert_settled_as_cold(&ws, &texts, "forwarding method changed");
    }

    #[test]
    fn prepending_to_module_file_does_not_rerun_cross_file_call_site_params() {
        let base_files: Vec<(&str, &str)> = vec![
            (
                "lua/includes/modules/myhook.lua",
                r#"
                module("myhook", package.seeall)
                local handlers = {}
                function Add(event_name, id, fn)
                    handlers[event_name] = handlers[event_name] or {}
                    handlers[event_name][id] = fn
                end
                "#,
            ),
            (
                "lua/autorun/sh_caller.lua",
                r#"
                myhook.Add("Think", "id1", function(a) return a end)
                "#,
            ),
        ];
        let mut ws = workspace(&base_files);
        let mut texts: Vec<(&str, String)> = base_files
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect();

        texts[0]
            .1
            .insert_str(0, "function PrependedHelper(x) return x end\n");
        ws.def_file(texts[0].0, &texts[0].1);
        assert_eq!(
            evaluations(&ws, DerivationKind::CallSiteParam),
            1,
            "prepending an unrelated function should only evaluate the edited file's own CallSiteParam, not callers in other files"
        );
        assert_settled_as_cold(&ws, &texts, "prepended helper in module file");
    }

    const FORWARDING_FILES: &[(&str, &str)] = &[
        (
            "lua/vgui/container.lua",
            r#"
            ---@class Panel
            ---@class DTileLayout: Panel
            ---@class RelayPanel: Panel
            ---@class OtherPanel: Panel
            local PANEL = {}
            function PANEL:Init()
                self.layout = vgui.Create("DTileLayout")
            end
            function PANEL:Relay(child)
                self.layout:Add(child)
            end
            vgui.Register("RelayPanel", PANEL, "Panel")
            "#,
        ),
        (
            "lua/vgui/child.lua",
            r#"
            ---@class ForwardChild: Panel
            local CHILD = {}
            vgui.Register("ForwardChild", CHILD, "Panel")
            "#,
        ),
    ];

    fn forward_child_chain(ws: &VirtualWorkspace) -> Option<Vec<String>> {
        ws.analysis
            .compilation
            .get_db()
            .get_gmod_class_metadata_index()
            .get_vgui_panel_parent_chain(&crate::LuaTypeDeclId::global("ForwardChild"))
            .map(|chain| chain.iter().map(|id| id.get_name().to_string()).collect())
    }

    /// Writes `before` as a user of the forwarding panel, then the same with a
    /// comment behind it, then `after`, which has to forward the child.
    fn assert_edit_forwards_child(before: &str, after: &str) {
        const USER: &str = "lua/autorun/client/cl_relay_user.lua";
        assert_eq!(before.len(), after.len());
        let mut texts = FORWARDING_FILES
            .iter()
            .map(|(path, text)| (*path, text.to_string()))
            .collect::<Vec<_>>();
        texts.push((USER, before.to_string()));
        let mut ws = workspace(
            &texts
                .iter()
                .map(|(path, text)| (*path, text.as_str()))
                .collect::<Vec<_>>(),
        );
        assert_eq!(forward_child_chain(&ws), None);
        ws.def_file(USER, &format!("{before}-- note\n"));
        assert_eq!(forward_child_chain(&ws), None);

        let after = format!("{after}-- note\n");
        ws.def_file(USER, &after);
        assert_eq!(
            forward_child_chain(&ws),
            Some(vec!["DTileLayout".to_string()])
        );
        texts[FORWARDING_FILES.len()].1 = after;
        assert_settled_as_cold(&ws, &texts, "forwarding call edited in place");
    }

    #[test]
    fn a_dot_turned_into_a_colon_in_place_forwards_the_child() {
        let text = |separator: &str| {
            format!(
                r#"
                local box = vgui.Create("RelayPanel")
                local child = vgui.Create("ForwardChild")
                box{separator}Relay(child)
                "#
            )
        };
        assert_edit_forwards_child(&text("."), &text(":"));
    }

    #[test]
    fn renaming_the_method_owner_around_a_forwarding_call_forwards_the_child() {
        let text = |owner: &str| {
            format!(
                r#"
                function {owner}:Fill()
                    self:Relay(vgui.Create("ForwardChild"))
                end
                "#
            )
        };
        assert_edit_forwards_child(&text("OtherPanel"), &text("RelayPanel"));
    }

    #[test]
    fn a_condition_edited_before_a_forwarding_call_forwards_the_child() {
        let text = |operator: &str| {
            format!(
                r#"
                ---@return RelayPanel|string
                local function find() end
                local box = find()
                local child = vgui.Create("ForwardChild")
                if type(box) {operator} "string" then return end
                box:Relay(child)
                "#
            )
        };
        assert_edit_forwards_child(&text("~="), &text("=="));
    }
}
