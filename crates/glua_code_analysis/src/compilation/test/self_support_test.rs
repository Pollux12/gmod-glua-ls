//! A value derivations on a cycle hold only for each other goes when the
//! support that brought it in goes: after every update, the index is what a
//! cold build of the same texts leaves.
#[cfg(test)]
mod test {
    use crate::{Emmyrc, Slice, UpdateProgress, VirtualWorkspace};

    #[derive(Clone, Copy)]
    enum Step<'a> {
        Write(&'a str, &'a str),
        /// A write settled one evaluation at a time, a different file put
        /// ahead after each, as diagnostics pulls do while the server types.
        WriteInSlices(&'a str, &'a str),
        Delete(&'a str),
    }

    fn workspace() -> VirtualWorkspace {
        for_gmod(VirtualWorkspace::new_with_init_std_lib())
    }

    /// A workspace that knows no function but those of [`BARE_GLOBALS`].
    fn bare_workspace() -> VirtualWorkspace {
        for_gmod(VirtualWorkspace::new())
    }

    fn for_gmod(mut ws: VirtualWorkspace) -> VirtualWorkspace {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws
    }

    const BARE_GLOBALS: (&str, &str) = (
        "lua/autorun/a_globals.lua",
        "---@generic K, V, I
---@param t table<K, V> | V[] | {[K]: V}
---@return (fun(tbl: table<I, V>, index: I?):K, V), table<I, V>, I?
function pairs(t) end
---@generic V
---@param t V[] | table<int, V> | {[int]: V}
---@return fun(tbl: any):int, V
function ipairs(t) end
---@generic T: table
---@param table T
---@param metatable table|nil
---@return T
function setmetatable(table, metatable) end
---@return string?
function Word() end
Store = Store or {}
",
    );

    /// The settled index and semantic digest, every file id spelled as its
    /// path so workspaces holding different files compare.
    fn digest(ws: &VirtualWorkspace) -> Vec<String> {
        let db = ws.analysis.compilation.get_db();
        let vfs = db.get_vfs();
        let mut paths = vfs
            .get_all_file_ids()
            .into_iter()
            .filter_map(|file_id| {
                let path = vfs.get_file_path(&file_id)?;
                Some((
                    format!("FileId {{ id: {} }}", file_id.id),
                    path.to_string_lossy().replace('\\', "/"),
                ))
            })
            .collect::<Vec<_>>();
        // Longer ids first, so `id: 1 }` never rewrites inside `id: 12 }`.
        paths.sort_by_key(|(id, _)| std::cmp::Reverse(id.len()));
        let mut digest = ws
            .settled_digest()
            .into_iter()
            .filter(|line| !line.starts_with("LuaTypeDeclId"))
            .collect::<Vec<_>>();
        digest.extend(db.get_type_index().iter_type_decls().map(|decl| {
            let mut locations = decl
                .get_locations()
                .iter()
                .map(|location| {
                    let path = vfs
                        .get_file_path(&location.file_id)
                        .map(|path| path.to_string_lossy().replace('\\', "/"))
                        .unwrap_or_default();
                    format!("{path}@{:?}", location.range)
                })
                .collect::<Vec<_>>();
            locations.sort();
            format!("{:?} at {locations:?}", decl.get_id())
        }));
        digest.extend(
            db.get_member_index()
                .iter_current_owner_keys()
                .map(|(owner, key)| format!("{owner:?} owns {key:?}")),
        );
        let mut digest = digest
            .into_iter()
            .map(|line| {
                paths
                    .iter()
                    .fold(line, |line, (id, path)| line.replace(id.as_str(), path))
            })
            .collect::<Vec<_>>();
        digest.sort();
        digest
    }

    /// Applies `steps` to a workspace holding `files` and, after each, asserts
    /// it matches a cold build of the texts as they stand.
    fn settles_as_cold(files: &[(&str, &str)], steps: &[Step]) {
        settles_as_cold_in(workspace, files, steps);
    }

    fn settles_as_cold_in(
        workspace: impl Fn() -> VirtualWorkspace,
        files: &[(&str, &str)],
        steps: &[Step],
    ) {
        let mut warm = workspace();
        warm.def_files(files.to_vec());
        let mut texts = files.to_vec();
        for (number, step) in steps.iter().enumerate() {
            match *step {
                Step::Write(path, text) => {
                    warm.def_file(path, text);
                    match texts.iter_mut().find(|(existing, _)| *existing == path) {
                        Some(entry) => entry.1 = text,
                        None => texts.push((path, text)),
                    }
                }
                Step::WriteInSlices(path, text) => {
                    let uri = warm.virtual_url_generator.new_uri(path);
                    let file_id = warm
                        .analysis
                        .update_file_text_only(&uri, text.to_string())
                        .expect("a workspace file");
                    let ahead = texts
                        .iter()
                        .filter_map(|(path, _)| {
                            let uri = warm.virtual_url_generator.new_uri(path);
                            warm.analysis.get_file_id(&uri)
                        })
                        .collect::<Vec<_>>();
                    warm.analysis.begin_reindex(vec![file_id]);
                    for next in ahead.iter().cycle() {
                        match warm.analysis.advance_reindex(Slice::Evaluations(1)) {
                            UpdateProgress::Settled(_) => break,
                            UpdateProgress::Settling => {
                                warm.analysis.compilation.prioritise_update(&[*next]);
                            }
                            UpdateProgress::TextChanged => panic!("no text changed"),
                        }
                    }
                    match texts.iter_mut().find(|(existing, _)| *existing == path) {
                        Some(entry) => entry.1 = text,
                        None => texts.push((path, text)),
                    }
                }
                Step::Delete(path) => {
                    let uri = warm.virtual_url_generator.new_uri(path);
                    warm.analysis.remove_file_by_uri(&uri);
                    texts.retain(|(existing, _)| *existing != path);
                }
            }
            let mut cold = workspace();
            cold.def_files(texts.clone());
            let (warm, cold) = (digest(&warm), digest(&cold));
            let only_warm = warm
                .iter()
                .filter(|line| !cold.contains(line))
                .collect::<Vec<_>>();
            let only_cold = cold
                .iter()
                .filter(|line| !warm.contains(line))
                .collect::<Vec<_>>();
            assert!(
                only_warm.is_empty() && only_cold.is_empty(),
                "step {number}: only warm {only_warm:#?}\nonly cold {only_cold:#?}"
            );
        }
    }

    #[test]
    fn installed_callback_receivers_follow_constructor_types_in_slices() {
        let api = (
            "annotations/installed_receiver.lua",
            r#"
            ---@class Panel
            Panel = {}
            ---@param width number
            ---@param height number
            function Panel:Paint(width, height) end
            ---@class DPanel: Panel
            DPanel = {}
            ---@class DLabel: Panel
            DLabel = {}
        "#,
        );
        let builtins = (
            "annotations/gmod_call_args.lua",
            crate::test_lib::GMOD_CALL_ARG_BUILTINS_FIXTURE,
        );
        let factory = (
            "lua/glide/client/vgui/resize_handle.lua",
            r#"
            function MakeResizeHandle()
                return vgui.Create("DPanel")
            end
        "#,
        );
        let changed_factory = factory.1.replace("DPanel", "DLabel");
        let consumer = (
            "lua/glide/client/vgui/vehicle_layout_editor_compact.lua",
            r#"
            local PANEL = {}
            function PANEL:Init()
                self.resizeHandle = MakeResizeHandle()
                self.resizeHandle.animHover = 0
                self.resizeHandle.Paint = function(s, w, h)
                    s.animHover = s.animHover + w + h
                end
            end
            vgui.Register("InstalledReceiverEditor", PANEL, "Panel")
        "#,
        );
        let mut reference = workspace();
        reference.def_files(vec![builtins, api, factory, consumer]);
        let expected = digest(&reference);
        for files in [
            [builtins, api, factory, consumer],
            [consumer, factory, api, builtins],
        ] {
            let mut reordered = workspace();
            reordered.def_files(files.to_vec());
            assert_eq!(digest(&reordered), expected);
            settles_as_cold(
                &files,
                &[
                    Step::WriteInSlices(factory.0, &changed_factory),
                    Step::WriteInSlices(factory.0, factory.1),
                    Step::Delete(consumer.0),
                    Step::WriteInSlices(consumer.0, consumer.1),
                ],
            );
        }
    }

    const ANNOTATIONS: (&str, &str) = (
        "lua/aaa_annotations/player.lua",
        "---@class Entity
---@class Weapon : Entity
---@class Player : Entity
---@return Weapon[]
function Player:GetWeapons() end
---@param class string
---@return Weapon
function Player:Give(class) end
",
    );

    const SHARED: (&str, &str) = (
        "gamemodes/helix/gamemode/shared.lua",
        "ix = ix or {meta = {}}
ix.item = ix.item or {}
",
    );

    const ITEM_META: (&str, &str) = (
        "gamemodes/helix/gamemode/core/meta/sh_item.lua",
        "local ITEM = ix.meta.item or {}
ITEM.__index = ITEM
ITEM.name = \"Undefined\"

function ITEM:GetName()
    return self.name
end

ix.meta.item = ITEM
",
    );

    const ITEM_LIB: &str = "gamemodes/helix/gamemode/core/libs/sh_item.lua";

    const ITEM_REGISTER: &str = "function ix.item.Register(uniqueID)
    local meta = ix.meta.item
    ITEM = setmetatable({}, meta)
    ITEM.uniqueID = uniqueID
end
";

    const WEAPON_BASE: (&str, &str) = (
        "gamemodes/helix/gamemode/items/base/sh_weapons.lua",
        "---@param weapon Weapon
function ITEM:Equip(weapon)
    weapon.ixItem = self
end

---@param weapon Weapon
function ITEM:Unequip(weapon)
    weapon.ixItem = nil
end
",
    );

    const RESTRICT: (&str, &str) = (
        "gamemodes/helix/gamemode/core/meta/sh_player.lua",
        "---@param client Player
function ix_Restrict(client)
    client.ixRestrictWeps = client.ixRestrictWeps or {}

    for _, v in ipairs(client:GetWeapons()) do
        client.ixRestrictWeps[#client.ixRestrictWeps + 1] = {
            class = \"weapon\",
            item = v.ixItem,
        }
    end
end

---@param client Player
function ix_Unrestrict(client)
    if (client.ixRestrictWeps) then
        for _, v in ipairs(client.ixRestrictWeps) do
            local weapon = client:Give(v.class)

            if (v.item) then
                weapon.ixItem = v.item
            end
        end

        client.ixRestrictWeps = nil
    end
end
",
    );

    #[test]
    fn a_saved_and_restored_field_loses_a_type_whose_only_supplier_is_deleted() {
        settles_as_cold(
            &[
                ANNOTATIONS,
                SHARED,
                ITEM_META,
                (ITEM_LIB, ITEM_REGISTER),
                WEAPON_BASE,
                RESTRICT,
            ],
            &[Step::Delete(ITEM_LIB), Step::Write(ITEM_LIB, ITEM_REGISTER)],
        );
    }

    const NET: (&str, &str) = (
        "lua/aaa_annotations/net.lua",
        "---@meta
net = {}

---@param name string
---@param callback fun(len: integer)
function net.Receive(name, callback) end

---@return table<any, any>
function net.ReadTable() end

---@return string
function net.ReadString() end

---@return boolean
function net.ReadBool() end
",
    );

    const PLUGIN_LIB: (&str, &str) = (
        "gamemodes/helix/gamemode/core/libs/sh_plugin.lua",
        "ix.plugin = ix.plugin or {}
ix.plugin.unloaded = ix.plugin.unloaded or {}

---@return string|any
function ix_LoadUnloaded() end

function ix.plugin.Initialize()
    if SERVER then
        ix.plugin.unloaded = ix_LoadUnloaded()
    end
end

function ix.plugin.SetUnloaded(uniqueID, state)
    if (state) then
        ix.plugin.unloaded[uniqueID] = true
    elseif (ix.plugin.unloaded[uniqueID]) then
        ix.plugin.unloaded[uniqueID] = false
    end
end
",
    );

    const PLUGIN_CONFIG: (&str, &str) = (
        "gamemodes/helix/gamemode/core/sh_config.lua",
        "if CLIENT then
    net.Receive(\"ixConfigUnloadedList\", function()
        ix.plugin.unloaded = net.ReadTable()
    end)

    net.Receive(\"ixConfigPluginToggle\", function()
        local uniqueID = net.ReadString()

        if (net.ReadBool()) then
            ix.plugin.unloaded[uniqueID] = false
        else
            ix.plugin.unloaded[uniqueID] = true
        end
    end)
end
",
    );

    #[test]
    fn writes_through_a_guarded_bootstrap_stop_homing_on_it_when_its_other_writer_is_deleted() {
        settles_as_cold(
            &[NET, SHARED, PLUGIN_LIB, PLUGIN_CONFIG],
            &[
                Step::Delete(PLUGIN_CONFIG.0),
                Step::Write(PLUGIN_CONFIG.0, PLUGIN_CONFIG.1),
            ],
        );
    }

    const CONFIG_PANEL: (&str, &str) = (
        "gamemodes/helix/gamemode/core/derma/cl_config.lua",
        "function PANEL:Populate()
	for k, v in SortedPairsByMemberValue(ix.plugin.list, \"name\") do
		local row = self:AddRow(ix.type.bool, self.loadedCategory)
		row.id = k
	end
end

function PANEL:UpdateUnloaded(bNoSizeToContents)
	for k, v in SortedPairs(ix.plugin.unloaded) do
		local row = self:AddRow(ix.type.bool, self.unloadedCategory)
		row.id = k
		row:SetText(k)
	end
end
",
    );

    const PLUGIN_LIST: (&str, &str) = (
        "gamemodes/helix/gamemode/core/libs/sh_plugin.lua",
        "ix.plugin = ix.plugin or {}
ix.plugin.unloaded = ix.plugin.unloaded or {}",
    );

    const UNLOADED_LIST: (&str, &str) = (
        "gamemodes/helix/gamemode/core/sh_config.lua",
        "if (value) then
	ix.plugin.unloaded = net.ReadTable()
end
",
    );

    const SETTINGS_PANEL: (&str, &str) = (
        "gamemodes/helix/gamemode/core/derma/cl_settings.lua",
        "PANEL = {}

function PANEL:Init()
	self.canvas = self:Add(\"DScrollPanel\")
end

function PANEL:AddRow(type, category)
	local panel = (IsValid(category) and category or self.canvas):Add(id)
	return panel
end

vgui.Register(\"ixSettings\", PANEL, \"Panel\")
",
    );

    const GAMEMODE_INIT: (&str, &str) = (
        "gamemodes/helix/gamemode/init.lua",
        "ix = ix or {util = {}, meta = {}}",
    );

    const GLOBAL_ANNOTATIONS: (&str, &str) = (
        "lua/aaa_annotations/global.lua",
        "---@generic K, V
---@param table table<K, V> | V[] | {[K]: V} # The table to sort
---@return fun(tbl: any, key: K?): K, V # Iterator function
function _G.SortedPairs(table, desc) end",
    );

    const PANEL_ANNOTATIONS: (&str, &str) = (
        "lua/aaa_annotations/panel.lua",
        "---@class Panel
Panel = Panel or {}
---@generic T : Panel
---@param className `T` The panel class name to create and add.
---@return (instance) T # The created panel.
function Panel:Add(className) end
---@param text string The text value to set.
function Panel:SetText(text) end",
    );

    const VGUI_ANNOTATIONS: (&str, &str) = (
        "lua/aaa_annotations/vgui.lua",
        "---@[call_arg(\"gmod.vgui_panel\", \"define\")]
---@param classname string Classname of the panel to register.
function vgui.Register(classname, panelTable, baseName) end",
    );

    /// Both loops store their key into `row.id`, the field's only writers, and
    /// each key is guessed from its uses: the one read back from `row.id` is
    /// the other key's guess, so the guesses supported each other after the
    /// unknown keys that started them were deleted.
    #[test]
    fn locals_stored_into_one_field_keep_no_guess_they_gave_each_other_once_their_keys_go() {
        settles_as_cold(
            &[
                CONFIG_PANEL,
                PLUGIN_LIST,
                UNLOADED_LIST,
                SETTINGS_PANEL,
                GAMEMODE_INIT,
                GLOBAL_ANNOTATIONS,
                PANEL_ANNOTATIONS,
                VGUI_ANNOTATIONS,
            ],
            &[
                Step::Delete(UNLOADED_LIST.0),
                Step::Write(UNLOADED_LIST.0, UNLOADED_LIST.1),
            ],
        );
    }

    /// The three fields hold only each other's value once the number is gone.
    #[test]
    fn fields_two_files_copy_in_a_ring_keep_no_value_a_file_stopped_writing() {
        const FIELDS: (&str, &str) = ("lua/autorun/a_fields.lua", "Limits = Limits or {}");
        const COPIES: (&str, &str) = (
            "lua/autorun/b_copies.lua",
            "Limits.soft = Limits.hard\nLimits.shown = Limits.soft",
        );
        const HARD: (&str, &str) = ("lua/autorun/c_hard.lua", "Limits.hard = Limits.shown");
        settles_as_cold(
            &[FIELDS, COPIES, HARD],
            &[
                Step::Write(HARD.0, "Limits.hard = 5"),
                Step::Write(HARD.0, HARD.1),
            ],
        );
    }

    /// The other file's field still holds the deleted table while the edit
    /// settles, and the file ends above where that table stood.
    #[test]
    fn a_table_deleted_at_the_end_of_its_file_settles_while_another_file_holds_it() {
        const FIELDS: (&str, &str) = ("lua/autorun/a_fields.lua", "Config = Config or {}");
        const TABLES: (&str, &str) = (
            "lua/autorun/b_tables.lua",
            "Config.copy = Config.current\nConfig.current = { hud = {} }\n",
        );
        const HOLDER: (&str, &str) = (
            "lua/autorun/c_holder.lua",
            "Config.current = Config.current\nConfig.copy.hud.scale = 1\n",
        );
        settles_as_cold(
            &[FIELDS, TABLES, HOLDER],
            &[
                Step::Write(TABLES.0, "Config.copy = Config.current\n"),
                Step::Write(TABLES.0, TABLES.1),
            ],
        );
    }

    /// The copying loop's `value` is guessed to hold the table another file
    /// writes, which a line inserted above it moves.
    #[test]
    fn a_type_guessed_from_another_files_table_follows_the_table_down() {
        const ITEMS: (&str, &str) = (
            "lua/autorun/b_items.lua",
            "Shop.items = {}\nShop.sold = Shop.items\n",
        );
        let moved = format!("\n{}", ITEMS.1);
        settles_as_cold(
            &[
                ("lua/autorun/a_shop.lua", "Shop = Shop or {}\n"),
                ITEMS,
                ("lua/autorun/c_sold.lua", "Shop.sold = Shop\n"),
                (
                    "lua/autorun/d_copy.lua",
                    "for key, value in pairs(Shop) do Shop.sold[key] = value end\n",
                ),
            ],
            &[Step::Write(ITEMS.0, &moved), Step::Write(ITEMS.0, ITEMS.1)],
        );
    }

    /// `copy` stores what it reads under each key back under any key, so what
    /// `Panel[key]` holds before `restore`'s own write under one is typed
    /// would hold itself for good.
    #[test]
    fn a_read_by_a_computed_key_waits_for_the_writer_under_one() {
        const PORTS: &str = "local name = string.match(line, \"x\")
port = name
function Ports.adjust(panel)
 local ports = {}
 panel.Outputs = ports
 ports[port] = 1
 return ports
end
";
        settles_as_cold(
            &[
                ("lua/autorun/a_ports.lua", "Ports = Ports or {}\n"),
                (
                    "lua/autorun/b_panel.lua",
                    "local Panel = {}
function Panel:restore()
 for key, value in pairs(self.data.saved) do self[key] = value end
end
function Panel:copy()
 local data = self.data or {}
 self.data = data
 Panel.restored(self)
 local saved = data.saved or {}
 data.saved = saved
 for key, value in pairs(self) do saved[key] = Panel[key] end
end
function Panel:open() self.Outputs = Ports.adjust(self) end
",
                ),
            ],
            &[
                Step::Write("lua/autorun/c_adjust.lua", PORTS),
                Step::Delete("lua/autorun/c_adjust.lua"),
                Step::Write("lua/autorun/c_adjust.lua", PORTS),
            ],
        );
    }

    /// Its record holds itself, which following it into the tables would nest
    /// deeper on every look.
    #[test]
    fn a_table_of_tables_copied_into_one_of_them_settles() {
        const PATH: &str = "lua/autorun/b_kinds.lua";
        const SLOW: &str = "Kinds.base = { speed = 1 }\nKinds.fast = { speed = 5 }\n";
        const FAST: &str = "Kinds.base = { speed = 2 }\nKinds.fast = { speed = 5 }\n";
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Kinds = Kinds or {}\n"),
                (PATH, SLOW),
                (
                    "lua/autorun/c_copy.lua",
                    "for name, kind in pairs(Kinds) do Kinds.base[name] = kind end\n",
                ),
            ],
            &[Step::Write(PATH, FAST), Step::Delete(PATH)],
        );
    }

    #[test]
    fn a_table_of_tables_listed_in_one_of_them_settles() {
        const PATH: &str = "lua/autorun/b_kinds.lua";
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Kinds = Kinds or {}\n"),
                (
                    PATH,
                    "Kinds.base = { speed = 1 }\nKinds.fast = { speed = 5 }\n",
                ),
                (
                    "lua/autorun/c_copy.lua",
                    "for _, kind in pairs(Kinds) do Kinds.base.list = { kind } end\n",
                ),
            ],
            &[Step::Delete(PATH)],
        );
    }

    /// What the table holds of itself is in a record that is no table, made for
    /// each loop anew.
    #[test]
    fn a_table_its_loops_store_in_itself_by_way_of_a_record_settles() {
        const PATH: &str = "lua/autorun/b_kinds.lua";
        const WRAP: &str = "---@generic T
---@param value T
---@return { inner: T, made: fun(): { inner: T } }
function Wrap(value) end
";
        let loops = |table: &str| {
            format!(
                "for _, kind in pairs({table}) do Kinds.slow = Wrap(kind) end
for _, kind in pairs({table}) do Kinds.quick = Wrap(kind) end
"
            )
        };
        for (globals, looped) in [
            ("Kinds = Kinds or {}\n", loops("Kinds")),
            (
                "---@class Kinds\nKinds = {}\n",
                format!("function Kinds:Go() {} end\n", loops("self")),
            ),
        ] {
            settles_as_cold(
                &[
                    ("lua/autorun/a_globals.lua", &format!("{WRAP}{globals}")),
                    (
                        PATH,
                        "Kinds.base = { speed = 1 }\nKinds.fast = { speed = 5 }\n",
                    ),
                    ("lua/autorun/c_copy.lua", &looped),
                ],
                &[Step::Delete(PATH)],
            );
        }
    }

    #[test]
    fn a_table_its_callback_stores_in_itself_settles() {
        const PATH: &str = "lua/autorun/b_kinds.lua";
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Kinds = Kinds or {}\n"),
                (PATH, "Kinds.base = { speed = 1 }\n"),
                (
                    "lua/autorun/c_copy.lua",
                    "function Each(fn) fn(Kinds.base) end
Each(function(kind) Kinds.base.held = kind end)
",
                ),
            ],
            &[Step::Delete(PATH)],
        );
    }

    /// Each round would double what the tables hold of each other.
    #[test]
    fn tables_stored_in_each_other_by_a_loop_and_a_callback_settle() {
        const PATH: &str = "lua/autorun/b_kinds.lua";
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Kinds = Kinds or {}\n"),
                (
                    PATH,
                    "Kinds.base = { speed = 1 }\nKinds.fast = { speed = 5 }\n",
                ),
                (
                    "lua/autorun/c_copy.lua",
                    "function Each(fn) fn(Kinds.base) end
for _, kind in pairs(Kinds) do Kinds.fast.up = kind end
Each(function(kind)
 for _, each in pairs({ kind, Kinds.fast }) do Kinds.base.held = each end
end)
",
                ),
            ],
            &[Step::Delete(PATH)],
        );
    }

    /// What the table holds under computed keys is no value of a named slot
    /// whose writers are still to be typed: taken for one, it would hold itself
    /// between the two methods for good.
    #[test]
    fn a_named_field_keeps_nothing_of_a_deleted_write_under_a_computed_key() {
        const RESTORE: (&str, &str) = (
            "lua/autorun/b_restore.lua",
            "do local saved saved = Store.cache Store.saved = saved end
for key, value in pairs(Store.saved) do Store[key] = value end
",
        );
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Store = Store or {}\n"),
                RESTORE,
                (
                    "lua/autorun/c_cache.lua",
                    "function Store:fill()
 local cache = self.cache or {}
 self.cache = cache
 for key in pairs(self) do cache[key] = Store[key] end
end
function Store:refill()
 local cache = self.cache or {}
 self.cache = cache
 for key in pairs(self) do cache[key] = Store[key] end
end
",
                ),
            ],
            &[Step::Delete(RESTORE.0), Step::Write(RESTORE.0, RESTORE.1)],
        );
    }

    /// What a table indexes that leads back to itself is what it would have
    /// indexed otherwise, whether it is built in place or by a call.
    #[test]
    fn a_table_that_indexes_itself_settles() {
        const GLOBALS: (&str, &str) = ("lua/autorun/a_globals.lua", "Store = Store or {}\n");
        const METHODS: &str = "lua/autorun/b_methods.lua";
        const OTHER: &str = "lua/autorun/c_other.lua";
        const REMEMBER: &str = "function Store:remember()
 local seen = self.base or {}
 self.base = seen
 for key, value in pairs(self) do seen[key] = Store[key] end
end
";
        const IN_PLACE: &str =
            "Store.base = setmetatable({ limit = 1 }, { __index = Store.base })\n";
        const BY_CALL: &str =
            "function Store.wrap(value) return setmetatable({ inner = value }, { __index = Store.base }) end
Store.base = Store.wrap(Store.limit)
";
        const RESET: &str = "function Store:reset() self.base = Store.make(self) end\n";
        settles_as_cold(
            &[
                GLOBALS,
                (METHODS, REMEMBER),
                (OTHER, "Store.last = Store.other.limit\n"),
            ],
            &[Step::Write(METHODS, &format!("{IN_PLACE}{REMEMBER}"))],
        );
        settles_as_cold(
            &[
                GLOBALS,
                (METHODS, REMEMBER),
                (OTHER, &format!("{BY_CALL}{RESET}")),
            ],
            &[Step::Write(OTHER, BY_CALL)],
        );
    }

    /// A write under a condition leaves the field absent wherever its file
    /// holds it: the reader's offset says nothing of a block in another file.
    #[test]
    fn a_conditional_write_in_another_file_never_encloses_the_read() {
        const WRITER: &str = "lua/autorun/b_writer.lua";
        const READ: &str = "function Store.read() return { limit = Store.limit } end
function Store.set(value) Store.limit = value end
Store.set(\"all\")
";
        let write = format!(
            "if Store.enabled then Store.limit = \"{}\" end\n",
            "none".repeat(30)
        );
        let read = format!("{:200}{READ}", "");
        let write_around_the_read = format!("{:170}{write}", "");
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Store = Store or {}\n"),
                (WRITER, &write),
                ("lua/autorun/c_reader.lua", &read),
            ],
            &[Step::Write(WRITER, &write_around_the_read)],
        );
    }

    /// A call of a function that hands out a field returns while the field has
    /// no type yet, so the code past it, which holds the field's only writer,
    /// is reached.
    #[test]
    fn a_getter_of_a_field_written_past_its_call_settles() {
        const STORE: &str = "lua/autorun/b_store.lua";
        const GETTER: &str = "function Store.current() return Store.active end
Store.first = Store.current()
";
        const WRITER: &str = "function Store:choose() self.active = Store.pick(self) end\n";
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Store = Store or {}\n"),
                (STORE, WRITER),
            ],
            &[Step::Write(STORE, &format!("{GETTER}{WRITER}"))],
        );
    }

    /// What is left of a loop once deleting a statement takes it apart keeps
    /// nothing it held with that statement.
    #[test]
    fn a_loop_taken_apart_by_a_deleted_statement_settles_again() {
        const PLUGIN: &str = "lua/autorun/d_plugin.lua";
        const KEPT: &str = "Store.active = { inner = { value = Store.active } }
function Store.get() return Store.active end
Store.last = Store.get()
Store.last = { kept = Store.last }
Store.cache = Store.last.kept
";
        let remember = |name: &str| {
            format!(
                "function Store:{name}()
 local seen = self.cache or {{}}
 self.cache = seen
 for key, value in pairs(self) do seen[key] = Store[key] end
end
"
            )
        };
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Store = Store or {}\n"),
                ("lua/autorun/b_cached.lua", &remember("cached")),
                ("lua/autorun/c_remember.lua", &remember("remember")),
                (PLUGIN, &format!("{KEPT}Store.active = Store.cache.first\n")),
            ],
            &[Step::Write(PLUGIN, KEPT)],
        );
    }

    /// The same for a loop that code in the other files alone still forms.
    #[test]
    fn a_loop_that_outlives_a_deleted_file_text_settles_again() {
        const EDITED: &str = "lua/autorun/d_edited.lua";
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Store = Store or {}\n"),
                (
                    "lua/autorun/b_wraps.lua",
                    "function Store.first() return Store.shared end
Store.shared = Store.first()
Store.shared = { inner = Store.kept }
Store.last = Store.shared.inner
",
                ),
                (
                    "lua/autorun/c_keeps.lua",
                    "function Store.second() return Store.last end
Store.kept = Store.second()
",
                ),
                (
                    EDITED,
                    "Store.shared = { inner = Store.shared }
Store.other = Store.shared.inner
",
                ),
            ],
            &[Step::Write(EDITED, "\n")],
        );
    }

    /// What a loop settles on can rest on code outside it: an edit that changes
    /// such code settles it again, though its members read what they read.
    #[test]
    fn a_loop_beside_a_deleted_call_settles_again() {
        const EDITED: &str = "lua/autorun/c_edited.lua";
        const KEPT: &str = "function Store.get() return Store.first end
Store.first = Store.get()
";
        settles_as_cold(
            &[
                ("lua/autorun/a_globals.lua", "Store = Store or {}\n"),
                (
                    "lua/autorun/b_unwraps.lua",
                    "Store.first = { inner = Store.missing }
Store.first = Store.first.inner
",
                ),
                (
                    EDITED,
                    &format!(
                        "{KEPT}function Store.keep(value) Store.last = value end
Store.keep(Store.first)
"
                    ),
                ),
            ],
            &[Step::Write(EDITED, KEPT)],
        );
    }

    /// Which statements that copy a table's fields into the table make one loop
    /// with what else writes it does not rest on what was there before the edit.
    #[test]
    fn fields_copied_back_into_their_table_settle_as_cold() {
        const EDITED: &str = "lua/autorun/d_edited.lua";
        const REMEMBER: &str = "function Store:remember()
 local seen = self.cache or {}
 self.cache = seen
 for key, value in pairs(self) do seen[key] = Store[key] end
end
Store.cache = Store.cache.last or {}
";
        const GLOBALS: (&str, &str) = ("lua/autorun/a_globals.lua", "Store = Store or {}\n");
        settles_as_cold(
            &[
                GLOBALS,
                ("lua/autorun/b_remember.lua", REMEMBER),
                (
                    "lua/autorun/c_load.lua",
                    "function Store:load() self.last = Store.read(self) end\n",
                ),
                (EDITED, ""),
            ],
            &[Step::Write(EDITED, REMEMBER)],
        );
        settles_as_cold(
            &[
                GLOBALS,
                (
                    "lua/autorun/b_active.lua",
                    "Store.active = Store.last.active or {}
Store.last = Store.last
",
                ),
                (
                    "lua/autorun/c_last.lua",
                    "Store.last = Store.last.last or {}
for key, value in pairs(Store) do Store.last[key] = value end
Store.active = load and load(Store.last)
",
                ),
                (
                    EDITED,
                    "function Store.adopt(list)
 for _, item in pairs(list) do Store.active = item end
 Store.last = list
end
Store.adopt(Store.active)
",
                ),
            ],
            &[Step::Delete(EDITED)],
        );
    }

    /// A statement that settled with a loop only an edit took apart settles
    /// with what is left of it.
    #[test]
    fn a_statement_whose_loop_an_edit_parts_settles_as_cold() {
        const RESTORE: &str = "lua/autorun/d_restore.lua";
        const RESTORED: &str = "function Store:restore()
 for key, value in pairs(self.active) do self[key] = value end
end
Store.base = setmetatable({ limit = 1 }, { __index = Store.base })
Store.active = { inner = Store.base }
Store.base = Store.active.inner
Store.restored(Store)
Store.base[Word()] = Store.base
";
        const HELD: &str =
            "local held = setmetatable({ inner = Store.active }, { __index = Store.active })\n";
        settles_as_cold(
            &[
                (
                    "lua/autorun/a_globals.lua",
                    "---@return string?
function Word() end
Store = Store or {}
",
                ),
                (
                    "lua/autorun/b_base.lua",
                    "Store.base = { inner = Store.base }
Store.active = Store.base.inner
",
                ),
                (
                    "lua/autorun/c_remember.lua",
                    "function Store:remember()
 local seen = self.active or {}
 self.active = seen
 for key, value in pairs(self) do seen[key] = Store[key] end
end
Store.base = Store.find(Store.base)
",
                ),
                (RESTORE, &format!("{HELD}{RESTORED}")),
            ],
            &[Step::Write(RESTORE, RESTORED)],
        );
    }

    /// A statement that reads what a loop holds, which an edit makes a member
    /// of it and a fresh load does not, runs as its members do.
    #[test]
    fn a_statement_beside_a_loop_settles_as_one_of_its_members() {
        const EDITED: &str = "lua/autorun/d_largest.lua";
        let largest = |of: &str| {
            format!(
                "function Store.largest(a, b) if a > b then return a end Store.count = b return b end
Store.count = Store.largest(Store.count, {of})
"
            )
        };
        settles_as_cold_in(
            bare_workspace,
            &[
                BARE_GLOBALS,
                (
                    "lua/autorun/b_count.lua",
                    "Store.count = Store.count + 1
Store.list = Store.count or {}
for _, item in ipairs(Store.list) do
 Store.count = item
 Store.list[#Store.list + 1] = item
end
",
                ),
                (
                    "lua/autorun/c_copy.lua",
                    "for key, item in pairs(Store.list) do Store.list[key] = item end
Store.count = Store.count
",
                ),
                (EDITED, &largest("Store.list")),
            ],
            &[Step::Write(
                EDITED,
                &format!(
                    "Store.count = Store.count + 1
Store.list = Store.count or {{}}
function Store.adopt(list)
 for _, item in pairs(list) do Store.count = item end
 Store.list = list
end
Store.adopt(Store.list)
{}",
                    largest("Store.count")
                ),
            )],
        );
    }

    /// A loop cleared whole settles into smaller ones, which statements beside
    /// it belong to, and they into it again.
    #[test]
    fn a_loop_that_parts_and_forms_again_settles() {
        const EDITED: &str = "lua/autorun/c_wrap.lua";
        settles_as_cold(
            &[
                (
                    "lua/autorun/a_globals.lua",
                    "---@return string?
function Word() end
Store = Store or {}
",
                ),
                (
                    "lua/autorun/b_base.lua",
                    "Store.base = { inner = Store.base }
Store.active = Store.base.inner
setmetatable(Store.active, { __index = Store.base })
",
                ),
                (EDITED, ""),
                (
                    "lua/autorun/d_restore.lua",
                    "function Store:restore()
 for key, value in pairs(self.base) do self[key] = value end
end
",
                ),
            ],
            &[Step::Write(
                EDITED,
                "Store.restored(Store)
Store.base[Word()] = Store.base
if not Store.base then Store.base = limit end
function Store.wrap(value)
 return setmetatable({ inner = value }, { __index = Store.active })
end
Store.active = Store.wrap(Store.base)
",
            )],
        );
    }

    /// The keys a table is written under are unknown until what they are copied
    /// from is known, and are then not read back as unknown keys of their own.
    #[test]
    fn keys_copied_back_into_the_table_they_came_from_settle_as_cold() {
        const RESTORE: &str = "function Store:restore() for key, value in pairs(self.active) do self[key] = value end end\n";
        const ADOPT: &str = "lua/autorun/b_adopt.lua";
        const ADOPTED: &str = "Store.hold = function(at) at.last = Held return at end
Store.active = Store.hold(Store)
function Store.adopt(list)
 for _, item in pairs(list) do Store.last = item end
 Store.active = list
end
Store.adopt(Store.active)
";
        settles_as_cold_in(
            bare_workspace,
            &[
                BARE_GLOBALS,
                (ADOPT, &format!("{RESTORE}{ADOPTED}")),
                (
                    "lua/autorun/c_flush.lua",
                    &format!(
                        "{RESTORE}if Held then Store.active = Held else Held = Store.active end
Store.flush(Store) Store.queue[Word()] = Store.queue
"
                    ),
                ),
            ],
            &[Step::Write(ADOPT, ADOPTED)],
        );
    }

    /// A table that reads what it lacks from what it is stored in place of
    /// settles whatever is copied into that.
    #[test]
    fn tables_stored_over_what_they_index_settle_as_cold() {
        const EDITED: &str = "lua/autorun/b_wrap.lua";
        const WRAPPED: &str =
            "Store.last = setmetatable({ inner = Store.last }, { __index = Store.active })
for key, value in pairs(Store) do Store.active[key] = value end
";
        settles_as_cold_in(
            bare_workspace,
            &[
                BARE_GLOBALS,
                (
                    EDITED,
                    &format!("{WRAPPED}Store.active = Store.last or {{}}\n"),
                ),
                (
                    "lua/autorun/c_adopt.lua",
                    "Store.flush(Store) Store.last[Word()] = Store.last
function Store.adopt(list)
 for _, item in pairs(list) do Store.active = item end
 Store.active = list
end
Store.adopt(Store.active)
function Store:restore() for key, value in pairs(self.active) do self[key] = value end end
Store.active = setmetatable({ inner = Store.active }, { __index = Store.active })
",
                ),
            ],
            &[Step::Write(EDITED, WRAPPED)],
        );
    }

    /// Two fields each file hands on to the other: what one holds is worked out
    /// by way of the other, from whichever a statement reads first.
    #[test]
    fn a_statement_that_reads_two_fields_set_from_each_other_settles_as_cold() {
        const EDITED: &str = "lua/autorun/b_read.lua";
        const READ: &str = "Store.active = Store.queue or Store.last
function Store.adopt(list) local item = list.last Store.last = item list.active = Store.last end
";
        settles_as_cold_in(
            bare_workspace,
            &[
                BARE_GLOBALS,
                (EDITED, &format!("{READ}for _, item in ipairs(Store.active) do Store.last = item end\n")),
                (
                    "lua/autorun/c_last.lua",
                    "function Store.larger(a, b) if a > b then return a end Store.last = b return b end
Store.active = Store.larger(Store.last, Store.queue)
",
                ),
                (
                    "lua/autorun/d_queue.lua",
                    "function Store.smaller(a, b) if a < b then return a end Store.queue = b return b end
Store.last = Store.smaller(Store.queue, Store.last)
Store.last = true
",
                ),
            ],
            &[Step::Write(EDITED, READ)],
        );
    }

    /// The edit moves the first function's line down and puts another like it
    /// where it stood, table and all.
    #[test]
    fn a_table_where_another_stood_is_read_again() {
        const EDITED: &str = "lua/autorun/c_loader.lua";
        let open = |size| {
            format!(
                "function Loader.open(owner) local entry = {{}} owner.last = entry \
                 entry[Word()] = {size} return entry end\n"
            )
        };
        let loader = |first, second| {
            let (first, second) = (open(first), open(second));
            format!("{first}{second}function Loader:reset() self.current = Loader.open(self) end\n")
        };
        settles_as_cold(
            &[
                (
                    "lua/autorun/a_globals.lua",
                    "---@return string?
function Word() end
Loader = Loader or {}
",
                ),
                ("lua/autorun/b_shown.lua", "Shown = Loader.current\n"),
                (EDITED, &loader(11, 13)),
            ],
            &[Step::Write(EDITED, &loader(10, 11))],
        );
    }

    /// What is inserted stands where one of the same shape stood, which moves
    /// down.
    #[test]
    fn a_table_inserted_above_one_like_it_keeps_its_own_fields() {
        const GLOBALS: (&str, &str) = ("lua/autorun/a_globals.lua", "Weapons = Weapons or {}");
        const PATH: &str = "lua/autorun/b_tables.lua";
        for (before, inserted) in [
            (
                "local shotgun = { ammo = 8 }\nWeapons.shotgun = shotgun.ammo\n",
                "local crowbar = { ammo = 0 }\nWeapons.crowbar = crowbar.ammo\n",
            ),
            (
                "Weapons.shotgun = {}\nfunction Weapons.shotgun.Reload() end\n",
                "Weapons.crowbar = {}\nfunction Weapons.crowbar.Swing() end\n",
            ),
            (
                "Weapons.shotgun = { ammo = 8 }\nWeapons.left = Weapons.shotgun.ammo\n",
                "Weapons.crowbar = { ammo = 0 }\nWeapons.used = Weapons.crowbar.ammo\n",
            ),
        ] {
            let after = format!("{inserted}{before}");
            settles_as_cold(
                &[GLOBALS, (PATH, before)],
                &[Step::Write(PATH, &after), Step::Write(PATH, before)],
            );
        }
    }

    const ITEM_REGISTRY: &str = "ix.item.list = ix.item.list or {}
ix.item.base = ix.item.base or {}

function ix.item.Register(uniqueID, baseID, isBaseItem)
    local meta = ix.meta.item

    ITEM = (isBaseItem and ix.item.base or ix.item.list)[uniqueID] or setmetatable({}, meta)
    ITEM.uniqueID = uniqueID;

    (isBaseItem and ix.item.base or ix.item.list)[ITEM.uniqueID] = ITEM
end
";

    #[test]
    fn a_registered_item_keeps_no_fallback_table_once_its_metatable_returns() {
        settles_as_cold(
            &[SHARED, ITEM_META, (ITEM_LIB, ITEM_REGISTRY)],
            &[
                Step::Delete(ITEM_META.0),
                Step::Write(ITEM_META.0, ITEM_META.1),
            ],
        );
    }

    #[test]
    fn a_cyclic_registry_value_loses_its_deleted_table_source() {
        let support = (
            "lua/autorun/sh_registry_prototype.lua",
            "RegistryPrototype = {}",
        );
        settles_as_cold(
            &[
                ("lua/autorun/sh_registry.lua", "Registry = {}"),
                support,
                (
                    "lua/autorun/sh_registry_writer.lua",
                    "function Register(key)
    Entry = Registry[key] or RegistryPrototype or {}
    Entry.uniqueID = key
    Registry[Entry.uniqueID] = Entry
end",
                ),
            ],
            &[
                Step::Delete(support.0),
                Step::Write(support.0, support.1),
                Step::Delete(support.0),
                Step::WriteInSlices(support.0, support.1),
            ],
        );
    }

    const EQUIP_AND_SAVE: (&str, &str) = (
        "gamemodes/helix/gamemode/items/base/sh_weapons.lua",
        "---@param weapon Weapon
function ITEM:Equip(weapon)
    weapon.ixItem = self
end

---@param client Player
function ix_Restrict(client)
    client.ixRestrictWeps = client.ixRestrictWeps or {}

    for _, v in ipairs(client:GetWeapons()) do
        client.ixRestrictWeps[#client.ixRestrictWeps + 1] = {
            class = \"weapon\",
            item = v.ixItem,
        }
    end
end
",
    );

    const UNRESTRICT: (&str, &str) = (
        "gamemodes/helix/gamemode/core/meta/sh_player.lua",
        "---@param client Player
function ix_Unrestrict(client)
    if (client.ixRestrictWeps) then
        for _, v in ipairs(client.ixRestrictWeps) do
            local weapon = client:Give(v.class)

            if (v.item) then
                weapon.ixItem = v.item
            end
        end

        client.ixRestrictWeps = nil
    end
end
",
    );

    #[test]
    fn a_saved_field_loses_a_type_when_the_file_that_saves_it_stops_supplying_it() {
        let without_supplier = EQUIP_AND_SAVE.1.replace(
            "    weapon.ixItem = self
",
            "",
        );
        settles_as_cold(
            &[
                ANNOTATIONS,
                SHARED,
                ITEM_META,
                (ITEM_LIB, ITEM_REGISTER),
                EQUIP_AND_SAVE,
                UNRESTRICT,
            ],
            &[
                Step::Write(EQUIP_AND_SAVE.0, &without_supplier),
                Step::Write(EQUIP_AND_SAVE.0, EQUIP_AND_SAVE.1),
            ],
        );
    }

    /// The saved field's loop spans the item library, the item and the player
    /// metatable; what its members read while one file is rebuilt is back to
    /// what it was once that file settles.
    #[test]
    fn a_loop_whose_code_only_moves_is_not_settled_again() {
        let files = [
            ANNOTATIONS,
            SHARED,
            ITEM_META,
            (ITEM_LIB, ITEM_REGISTER),
            EQUIP_AND_SAVE,
            UNRESTRICT,
        ];
        let mut ws = workspace();
        ws.def_files(files.to_vec());
        for (path, text) in files {
            for moved in [
                format!("\n{text}"),
                format!("{text}\n-- plain\n"),
                text.to_string(),
            ] {
                let file_id = ws.def_file(path, &moved);
                assert_eq!(
                    ws.analysis.compilation.last_evaluated_files(),
                    [file_id],
                    "{path}: {moved}"
                );
            }
            let file_id = ws.def_file(path, text);
            ws.analysis.reindex_files(vec![file_id]);
            assert_eq!(
                ws.analysis.compilation.last_evaluated_files(),
                [file_id],
                "{path} re-indexed"
            );
        }
        let mut cold = workspace();
        cold.def_files(files.to_vec());
        assert_eq!(digest(&ws), digest(&cold));
    }

    /// Nor is it when another loop, whose code moved in the same edit, settles
    /// on the way through values it did not hold.
    #[test]
    fn a_moved_loop_is_not_settled_again_for_another_that_is() {
        const OTHER: (&str, &str) = (
            "lua/autorun/y_other.lua",
            "Other = Other or {}
do
    local seen = Other.limit
    if seen then Other.limit = seen end
end
function Other.larger(a, b)
    if a > b then return a end
    Other.best = b
    return b
end
Other.best = Other.larger(Other.best, Other.limit)
",
        );
        let files = [
            ANNOTATIONS,
            SHARED,
            ITEM_META,
            (ITEM_LIB, ITEM_REGISTER),
            EQUIP_AND_SAVE,
            UNRESTRICT,
            OTHER,
            ("lua/autorun/z_reads.lua", "Other.best = Other.best\n"),
        ];
        let mut ws = workspace();
        let reads = ws.def_files(files.to_vec())[7];
        let other = format!("\n{}", OTHER.1);
        let mut other_ran = false;
        for (path, text) in &files[..6] {
            let moved = format!("\n{text}");
            for texts in [(moved.as_str(), other.as_str()), (*text, OTHER.1)] {
                let mut edited = ws.def_files(vec![(*path, texts.0), (OTHER.0, texts.1)]);
                edited.sort_unstable();
                let mut evaluated = ws.analysis.compilation.last_evaluated_files().to_vec();
                other_ran |= evaluated.contains(&reads);
                evaluated.retain(|file_id| *file_id != reads);
                assert_eq!(evaluated, edited, "{path}");
            }
        }
        assert!(other_ran);
    }

    /// Settling a changed loop takes the run back to its first stage. Code that
    /// only names what moved down in the edited file does not run again for it.
    #[test]
    fn a_changed_loop_runs_no_code_that_only_names_what_moved() {
        const EDITED: &str = "lua/autorun/a_state.lua";
        let state = |first: &str, count: &str| {
            format!(
                "{first}function Ready(target) return target ~= nil end
Count = {count}
function Bump() Count = Count or Last end
function Keep() Last = Count end
"
            )
        };
        let mut ws = workspace();
        ws.def_files(vec![
            (EDITED, &state("", "0")),
            (
                "lua/autorun/b_shown.lua",
                "local missing = Undeclared
if Ready(missing) then Shown = missing end
",
            ),
        ]);
        let edited = ws.def_file(EDITED, &state("local added = 1\n", "\"none\""));
        let compilation = &ws.analysis.compilation;
        assert!(compilation.last_stats().loops_cleared > 0);
        assert_eq!(compilation.last_evaluated_files(), [edited]);
    }

    #[test]
    fn a_saved_and_restored_field_settles_as_cold_while_files_are_put_ahead_mid_reanalysis() {
        settles_as_cold(
            &[
                ANNOTATIONS,
                SHARED,
                ITEM_META,
                (ITEM_LIB, ITEM_REGISTER),
                WEAPON_BASE,
                RESTRICT,
            ],
            &[
                Step::WriteInSlices(ITEM_LIB, ""),
                Step::WriteInSlices(ITEM_LIB, ITEM_REGISTER),
            ],
        );
    }

    #[test]
    fn a_saved_field_settles_as_cold_while_files_are_put_ahead_mid_reanalysis() {
        let without_supplier = EQUIP_AND_SAVE.1.replace(
            "    weapon.ixItem = self
",
            "",
        );
        settles_as_cold(
            &[
                ANNOTATIONS,
                SHARED,
                ITEM_META,
                (ITEM_LIB, ITEM_REGISTER),
                EQUIP_AND_SAVE,
                UNRESTRICT,
            ],
            &[
                Step::WriteInSlices(EQUIP_AND_SAVE.0, &without_supplier),
                Step::WriteInSlices(EQUIP_AND_SAVE.0, EQUIP_AND_SAVE.1),
            ],
        );
    }

    const GLIDE_ANNOTATIONS: (&str, &str) = (
        "lua/aaa_annotations/glide.lua",
        "---@meta
---@param value number
---@param min number
---@param max number
---@return number
function math.Clamp(value, min, max) end

---@[call_arg(\"gmod.class_base\", \"reference\")]
---@param value string
function _G.DEFINE_BASECLASS(value) end

---@class Angle
---@field [integer] number
Angle = {}

---@return Angle
function _G.Angle() end
",
    );

    const GLIDE_INPUT: (&str, &str) = (
        "lua/entities/base_glide/sv_input.lua",
        "local math_Clamp = math.Clamp
function ENT:GetInputFloat(seatIndex, action, entTbl)
    return math_Clamp(value, -1, 1)
end
",
    );

    const GLIDE_CAR_STEERING: (&str, &str) = (
        "lua/entities/base_glide_car/init.lua",
        "function ENT:UpdateSteering(dt, selfTbl)
    selfTbl = selfTbl or {}
    local inputSteer = self:GetInputFloat(1, \"steer\")
    local absInputSteer = inputSteer < 0 and -inputSteer or inputSteer
    if avgSideSlip < -1 then sideSlip = -1 elseif avgSideSlip > 1 then sideSlip = 1 else sideSlip = avgSideSlip end
    local totalSpeed = selfTbl.totalSpeed or 0
    local steerConeFactor = totalSpeed / 1000
    local counterSteer = sideSlip * steerConeFactor * (1 - absInputSteer)
    inputSteer = inputSteer + counterSteer
end
",
    );

    const GLIDE_CAR_SHARED: (&str, &str) = (
        "lua/entities/base_glide_car/shared.lua",
        "DEFINE_BASECLASS(\"base_glide\")
local boneAng = Angle()
function ENT:UpdateWheelBones()
    local spin = self:GetWheelSpin()
    if self.spinInvert then spin = -spin end
    boneAng[3] = spin
end
",
    );

    #[test]
    fn a_field_entities_copy_from_each_other_settles_as_cold_once_one_is_deleted() {
        const SOUNDS_COPIED: &str = r#"
            function ENT:SetupDataTables() self:NetworkVar("Entity", 0, "Base") end
            function ENT:Think()
                local vehicle = self:GetBase()
                self.EngineSounds = vehicle.EngineSounds
            end
            function ENT:Tune(id) self.EngineSounds[id].SoundLevel = 85 end
        "#;
        const BOAT: (&str, &str) = ("lua/entities/engine_boat.lua", SOUNDS_COPIED);
        const CAR: (&str, &str) = ("lua/entities/engine_car.lua", SOUNDS_COPIED);
        const SWAPPED: (&str, &str) = (
            "lua/entities/engine_swapped.lua",
            r#"
            if SERVER then
                net.Receive("engine_swap", function(_, ply)
                    local ent = net.ReadEntity()
                    net.Start("engine_swap")
                    net.WriteTable(ent.EngineSounds)
                    net.Send(ply)
                end)
            else
                net.Receive("engine_swap", function()
                    local ent = net.ReadEntity()
                    ent.EngineSounds = net.ReadTable()
                end)
            end
            "#,
        );
        const DYNAMIC_SENDER: (&str, &str) = (
            "lua/autorun/server/sv_relay.lua",
            r#"
            function Relay(name, ply)
                net.Start(name)
                net.Send(ply)
            end
            "#,
        );
        settles_as_cold(
            &[BOAT, CAR, SWAPPED, DYNAMIC_SENDER],
            &[
                Step::Delete(BOAT.0),
                Step::Write(BOAT.0, BOAT.1),
                Step::Delete(CAR.0),
                Step::Write(CAR.0, CAR.1),
            ],
        );
    }

    /// `inputSteer`, `absInputSteer` and `counterSteer` hold one another's
    /// type through `inputSteer = inputSteer + counterSteer`; only the local's
    /// declaration, outside that loop, reads the deleted base method.
    #[test]
    fn a_loop_held_up_by_a_deleted_base_method_settles_as_cold() {
        settles_as_cold(
            &[
                GLIDE_ANNOTATIONS,
                GLIDE_INPUT,
                GLIDE_CAR_STEERING,
                GLIDE_CAR_SHARED,
            ],
            &[
                Step::Delete(GLIDE_INPUT.0),
                Step::Write(GLIDE_INPUT.0, GLIDE_INPUT.1),
            ],
        );
    }
}
