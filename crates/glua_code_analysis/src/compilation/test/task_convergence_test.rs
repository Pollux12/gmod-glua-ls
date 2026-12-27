#[cfg(test)]
mod test {
    use crate::{Emmyrc, VirtualWorkspace};

    /// A weapon base that keeps a copy of its fire sound and restores it from
    /// another file, as CityRP's `cw_base` does: each statement's read waits
    /// while the other's write is untyped, so tasks that both run from one
    /// snapshot see each other's last state and swap it every superstep.
    const SHARED: &str = r#"
        function SWEP:Initialize()
            if self.FireSound then
                self.FireSound = Sound(CustomizableWeaponry:findFireSound(self.FireSound))
                self.FireSound_Orig = self.FireSound
            end
        end
    "#;
    const GENERAL: &str = r#"
        function SWEP:restoreSound()
            self.FireSound = self.FireSound_Orig
        end
    "#;

    /// What the copy cycle settles to, how many files and stages fell back
    /// to the serial loop, and how many derivations of a cycle ran on the
    /// index.
    fn settle() -> (Vec<String>, usize, usize) {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_files(vec![
            ("entities/weapons/cw_base/shared.lua", SHARED),
            ("entities/weapons/cw_base/sh_general.lua", GENERAL),
        ]);
        let stats = ws.analysis.compilation.last_stats();
        let (fallbacks, cycle_members) = (stats.serial_fallbacks(), stats.cycle_members());
        (ws.settled_digest(), fallbacks, cycle_members)
    }

    /// Two files whose statements copy a field into each other settle in
    /// worker supersteps as the serial loop settles them: the cycle runs on
    /// the index, and no file falls back to the serial loop.
    #[test]
    fn fields_copied_into_each_other_across_files_settle_as_the_serial_loop_settles_them() {
        let (settled, fallbacks, cycle_members) = settle();
        let serial = {
            let _serial = crate::compilation::analyzer::serial_engine();
            settle().0
        };

        assert_eq!((fallbacks, cycle_members > 0, settled), (0, true, serial));
    }

    /// Two loops store their key on a row panel and one also passes it to
    /// `SetText`. Each key is guessed from what the rows' `id` field holds,
    /// which is what the keys stored: read back, each guess undid the other's
    /// and the file's guesses never settled, nor settled alike in two batches.
    #[test]
    fn locals_stored_in_one_dynamic_field_of_panel_rows_settle() {
        let files = [
            (
                "lua/includes/panel.lua",
                "---@meta
---@attribute call_arg(domain: string, role: string, priority: integer?)
---@class Panel
---@field x number
---@field y number
---@field BaseClass Panel?
Panel = Panel or {}

---@class PANEL : Panel
PANEL = Panel

---@generic T : Panel
---@overload fun(self: Panel, panel: Panel): Panel
---@overload fun(self: Panel, panelTable: table): Panel
---@overload fun(self: Panel, className: `T`, parent: Panel): T
---@[call_arg(\"gmod.vgui_panel\", \"reference\")]
---@[call_arg(\"gmod.vgui_panel\", \"parent_self\")]
---@param className `T`
---@return (instance) T
function Panel:Add(className) end

---@param text string
function Panel:SetText(text) end
",
            ),
            (
                "gamemodes/helix/gamemode/core/derma/cl_settings.lua",
                "function PANEL:Init()
    self.canvas = self:Add(\"DScrollPanel\")
end

function PANEL:AddRow(type, category)
    local panel = (IsValid(category) and category or self.canvas):Add(id)
    return panel
end
",
            ),
            (
                "gamemodes/helix/gamemode/core/derma/cl_config.lua",
                "function PANEL:Populate()
    for k, v in SortedPairsByMemberValue(ix.plugin.list, \"name\") do
        local row = self:AddRow(ix.type.bool, self.loadedCategory)
        row.id = k
    end
end

function PANEL:UpdateUnloaded()
    for k, v in SortedPairs(ix.plugin.unloaded) do
        local row = self:AddRow(ix.type.bool, self.unloadedCategory)
        row.id = k
        row:SetText(k)
    end
end
",
            ),
        ];
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_files(files.to_vec());

        crate::compilation::test::schedule_order_test::test::assert_schedule_independent(&files);
    }

    #[test]
    fn same_file_table_literal_preferred_over_instance_for_member_home() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
---@class Box

---@return (instance) Box?
local function make_instance()
    return nil
end

local function init()
    local target = make_instance() or {}
    target.tag = "ok"
    return target.tag
end
"#,
        );
        let db = ws.analysis.compilation.get_db();
        let source = db.get_vfs().get_file_content(&file_id).unwrap();
        let literal_start = source.rfind("{}").unwrap();
        let literal_range = rowan::TextRange::new(
            rowan::TextSize::from(literal_start as u32),
            rowan::TextSize::from((literal_start + 2) as u32),
        );
        let literal_owner =
            crate::LuaMemberOwner::Element(crate::InFiled::new(file_id, literal_range));
        let has_tag = db
            .get_member_index()
            .get_member_item(
                &literal_owner,
                &crate::LuaMemberKey::Name(smol_str::SmolStr::new_static("tag").into()),
            )
            .is_some();
        assert!(has_tag);
    }
}

#[cfg(test)]
mod repro {
    use crate::{Emmyrc, VirtualWorkspace};

    const TYPES: &str = r#"
        ---@meta
        ---@attribute call_arg(domain: string, role: string, priority: integer?)

        ---@class Panel
        ---@class DPanel : Panel
        ---@class DTree_Node : DPanel
        ---@field group any
        ---@field number number
        ---@field data table
        ---@field GetParentNode fun(self: DTree_Node): DTree_Node
        ---@field ChildNodes { GetChildren: fun(self: any): DTree_Node[] }
        ---@class DTree
        ---@field GetSelectedItem fun(self: DTree): DTree_Node

        vgui = {}
        ---@generic T: Panel
        ---@[call_arg("gmod.vgui_panel", "reference")]
        ---@param classname `T`
        ---@[call_arg("gmod.vgui_panel", "parent")]
        ---@param parent Panel?
        ---@return (instance) T?
        function vgui.Create(classname, parent) end
    "#;
    const XLIB: &str = r#"
        xlib = {}
        function xlib.makepanel( t )
            local pnl = vgui.Create( "DPanel", t.parent )
            pnl:SetPos( t.x, t.y )
            pnl:SetSize( t.w, t.h )
            if t.dock then pnl:Dock( t.dock ) end
            if t.dockmargin then pnl:DockMargin( t.dockmargin[1], t.dockmargin[2], t.dockmargin[3], t.dockmargin[4] ) end
            if t.dockpadding then pnl:DockPadding( t.dockpadding[1], t.dockpadding[2], t.dockpadding[3], t.dockpadding[4] ) end
            pnl:SetZPos( t.zpos or 0 )
            if t.skin then pnl:SetSkin( t.skin ) end
            if t.visible ~= nil then pnl:SetVisible( t.visible ) end
            return pnl
        end
    "#;
    const SERVER: &str = r#"
        xgui.prepareDataType("adverts")
        local adverts = xlib.makepanel{ parent=xgui.null }
        adverts.tree = xlib.maketree{ parent=adverts }
        adverts.nodeup = xlib.makebutton{ parent=adverts }
        adverts.nodeup.DoClick = function()
            local node = adverts.tree:GetSelectedItem()
            local parentnode = node:GetParentNode()
            local parentparentchildren = parentnode:GetParentNode().ChildNodes:GetChildren()
            local newgroup = "<No Group>"
            for i, v in ipairs(parentparentchildren) do
                if v == parentnode then
                    if parentparentchildren[i-1] and type(parentparentchildren[i-1].group) ~= "number" then
                        newgroup = parentparentchildren[i-1].group
                        adverts.selnewgroup = newgroup
                        adverts.seloffset = #xgui.data.adverts[newgroup]+1
                    end
                    break
                end
            end
            if newgroup == "<No Group>" then
                adverts.selnewgroup = #xgui.data.adverts+1
                adverts.seloffset = 1
            end
        end
        adverts.nodedown = xlib.makebutton{ parent=adverts }
        adverts.nodedown.DoClick = function()
            local node = adverts.tree:GetSelectedItem()
            local parentnode = type(node.group) == "string" and node:GetParentNode() or node
            local parentchildren = parentnode:GetParentNode().ChildNodes:GetChildren()
            local newgroup = "<No Group>"
            for index, v in ipairs(parentchildren) do
                if v == parentnode then
                    local temp = 1
                    while type(parentchildren[index+temp].group) == "number" do
                        temp = temp + 1
                    end
                    if type(parentchildren[index+temp].group) ~= "number" then
                        newgroup = parentchildren[index+temp].group
                        adverts.selnewgroup = newgroup
                        adverts.seloffset = 1
                    end
                    break
                end
            end
        end
        function adverts.updateAdverts()
            local lastNode = adverts.tree:GetSelectedItem()
            if adverts.selnewgroup then
                lastNode.group = adverts.selnewgroup
                lastNode.number = adverts.seloffset
                adverts.selnewgroup = nil
                adverts.seloffset = 0
            end
        end
    "#;

    #[test]
    fn local_fallbacks_statements_settle_without_oscillation() {
        let files = [
            ("lua/includes/types.lua", TYPES),
            ("lua/ulx/modules/cl/xlib.lua", XLIB),
            ("lua/ulx/xgui/settings/server.lua", SERVER),
        ];
        crate::compilation::test::schedule_order_test::test::assert_schedule_independent(&files);

        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_files(files.to_vec());
        let edited = SERVER.replacen("adverts.seloffset = 1", "adverts.seloffset = newgroup", 1);
        ws.def_file(files[2].0, &edited);
        ws.def_file(files[2].0, SERVER);

        let mut cold = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        cold.update_emmyrc(emmyrc);
        cold.def_files(files.to_vec());
        assert_eq!(ws.settled_digest(), cold.settled_digest());
        let stale = ws.stale_derivations();
        assert!(stale.is_empty(), "{stale:?}");
    }
}
