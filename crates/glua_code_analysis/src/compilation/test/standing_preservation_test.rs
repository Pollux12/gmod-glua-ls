//! An edit leaves the derivations of the statements it does not reach with what
//! they stored: they are not evaluated again, and the index comes out as a cold
//! build has it.
#[cfg(test)]
mod test {
    use crate::db_index::derivation::{DerivationKind, FactKey};
    use crate::{Emmyrc, LuaDeclId, Slice, UpdateProgress, VirtualWorkspace};

    const KINDS: [DerivationKind; 5] = [
        DerivationKind::CallTarget,
        DerivationKind::NetCall,
        DerivationKind::NetHelper,
        DerivationKind::CallSiteParam,
        DerivationKind::DynamicFieldWrite,
    ];

    const EDITED: &str = "lua/autorun/sh_edited.lua";
    const HEAD: &str = r#"Registry = Registry or {}
local handlers = {}
local function install(target, key, fn)
    target[key] = fn
end
function SendScore(score, ply)
    net.Start("score")
    if score > 0 then
        net.WriteUInt(score, 8)
    end
    net.Send(ply)
end
"#;
    const TAIL: &str = r#"function Registry.Reset(name)
    Registry[name] = {}
    handlers[name] = nil
end
install(Registry, "Announce", function(text) print(text) end)
function AnnounceAll(ply)
    SendScore(3, ply)
    Registry.Reset("round")
end
function ReceiveScore()
    net.Receive("score", function()
        local score = net.ReadUInt(8)
        Registry.last = score
    end)
end
"#;
    const USER: (&str, &str) = (
        "lua/autorun/sh_user.lua",
        "Registry.Reset(\"boot\")\nSendScore(1, nil)\nprint(Registry.last)\nutil.AddNetworkString(\"score\")\n",
    );

    const PETS: (&str, &str) = (
        "lua/autorun/sh_pets.lua",
        r#"---@class Cat
---@class Dog
---@type Cat|Dog
Pet = nil
---@param pet any
---@return TypeGuard<Cat>
function IsCat(pet) end
"#,
    );

    fn workspace(files: &[(&str, &str)]) -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_full_diagnostic();
        ws.def_files(files.to_vec());
        ws
    }

    fn edited(middle: &str) -> String {
        format!("{HEAD}{middle}{TAIL}")
    }

    /// Every derivation of `KINDS` or of a statement with what each fact it wrote holds.
    fn stored(ws: &VirtualWorkspace) -> Vec<String> {
        let db = ws.analysis.compilation.get_db();
        let graph = db.reader_graph();
        let mut stored = graph
            .derivations()
            .filter(|id| KINDS.contains(&id.kind) || id.kind.is_statement())
            .flat_map(|id| {
                graph
                    .outputs_of(id)
                    .map(move |key| format!("{id:?}: {key:?} = {:x}", db.fact_fingerprint(key)))
            })
            .collect::<Vec<_>>();
        stored.sort();
        stored
    }

    fn evaluations(ws: &VirtualWorkspace) -> [usize; 5] {
        KINDS.map(|kind| ws.analysis.compilation.last_stats().evaluations(kind))
    }

    /// Edits the file from `old` to `new` and back, asserting that each leaves
    /// the index as a cold build has it. Returns how often `new` evaluated each
    /// of `KINDS`.
    fn edit(old: &str, new: &str) -> [usize; 5] {
        let mut ws = workspace(&[(EDITED, old), USER]);
        ws.def_file(EDITED, new);
        let ran = evaluations(&ws);
        assert_as_cold(&ws, new);
        ws.def_file(EDITED, old);
        assert_as_cold(&ws, old);
        ran
    }

    fn assert_as_cold(ws: &VirtualWorkspace, text: &str) {
        let cold = workspace(&[(EDITED, text), USER]);
        assert_eq!(ws.stale_derivations(), Vec::new(), "stale");
        assert_eq!(ws.phantom_derivations(), Vec::new(), "phantom");
        let (warm_facts, cold_facts) = (stored(ws), stored(&cold));
        let missing = |from: &[String], of: &[String]| {
            let apart = from.iter().filter(|fact| !of.contains(fact));
            apart.cloned().collect::<Vec<_>>()
        };
        assert_eq!(
            missing(&warm_facts, &cold_facts),
            missing(&cold_facts, &warm_facts),
            "{text}"
        );
        assert_eq!(ws.settled_digest(), cold.settled_digest());
    }

    #[test]
    fn a_comment_leaves_every_kind_standing() {
        let ran = edit(&edited(""), &edited("-- scores\n"));

        // The calls outside every function are one derivation of the chunk.
        assert_eq!(ran, [0, 1, 0, 0, 0]);
    }

    /// Each statement moves by less than it is long, so its new place overlaps
    /// its old one and others' too.
    #[test]
    fn positions_that_shift_into_each_other_keep_their_derivations_apart() {
        let repeated = (0..12)
            .map(|at| format!("function F{at:02}(p) print(p) end\n"))
            .collect::<String>();
        let old = edited(&repeated);

        for prefix in ["\n", "-- a comment as long as one line \n\n\n"] {
            assert_eq!(edit(&old, &format!("{prefix}{old}")), [0, 1, 0, 0, 0]);
        }
    }

    #[test]
    fn an_added_function_runs_alone() {
        let ran = edit(&edited(""), &edited("function Added(p) print(p) end\n"));

        assert_eq!(ran, [1, 2, 1, 1, 0]);
    }

    #[test]
    fn a_changed_body_runs_its_own_derivations_alone() {
        let body = |value: &str| edited(&format!("function Own(p) print({value}) print(p) end\n"));

        let ran = edit(&body("1"), &body("\"one\""));

        assert_eq!(ran, [2, 2, 1, 2, 0]);
    }

    /// A nested function takes a name an untouched statement calls by, which
    /// the net passes resolve across the whole file.
    #[test]
    fn a_name_bound_in_a_changed_body_reaches_the_net_calls_that_use_it() {
        let text = |body: &str| {
            edited(&format!(
                "function Binds(ply)\n    {body}\nend\nfunction Uses(ply)\n    relay(ply)\nend\n"
            ))
        };

        edit(
            &text("print(ply)"),
            &text("local function relay(to) net.Start(\"score\") net.Send(to) end"),
        );
        edit(
            &text("local sender = SendScore"),
            &text("local relay = SendScore"),
        );
    }

    /// The first write of a global's field in the file decides what later ones
    /// take its type to be.
    #[test]
    fn a_field_write_in_a_changed_body_reaches_the_later_writes() {
        let text = |body: &str| {
            format!("function First()\n    {body}\nend\nfunction Later()\n    Pet.named = 1\nend\n")
        };
        let plain = text("print(1)");
        let narrowed = text("if IsCat(Pet) then Pet.first = 1 end");

        for (from, to) in [(&plain, &narrowed), (&narrowed, &plain)] {
            let mut ws = workspace(&[(EDITED, from), PETS]);
            ws.def_file(EDITED, to);

            assert_eq!(ws.stale_derivations(), Vec::new());
            assert_eq!(stored(&ws), stored(&workspace(&[(EDITED, to), PETS])));
        }
    }

    /// A summary quotes the source of the values it sends, spaces and all.
    #[test]
    fn spaces_added_inside_a_payload_value_change_its_summary() {
        let text = |value: &str| {
            edited("").replace(
                "net.WriteUInt(score, 8)",
                &format!("net.WriteUInt({value}, 8)"),
            )
        };

        let ran = edit(&text("score + 0"), &text("score  +  0"));

        assert_eq!(ran, [0, 1, 1, 0, 0]);
    }

    /// The untouched call names the function whose place the edit takes.
    #[test]
    fn a_target_the_edit_destroys_is_resolved_again() {
        let text = |callee: &str| {
            edited(&format!(
                "{callee}\nfunction CallsReplaced() Replaced(1) end\n"
            ))
        };

        edit(
            &text("function Replaced(p) print(p) end"),
            &text("function Replaced2(p) print(p) end"),
        );
        edit(
            &text("Replaced = function(p) print(p) end"),
            &text("Replaced = nil"),
        );
    }

    /// A kept fact names a function of another file the same change moves.
    #[test]
    fn files_edited_together_follow_each_other() {
        let mut ws = workspace(&[(EDITED, &edited("")), USER]);
        let text = format!("\n{}", edited(""));
        let user = format!("\n\n{}", USER.1);

        ws.def_files(vec![(EDITED, &text), (USER.0, &user)]);

        let cold = workspace(&[(EDITED, &text), (USER.0, &user)]);
        assert_eq!(ws.stale_derivations(), Vec::new());
        assert_eq!(stored(&ws), stored(&cold));
        assert_eq!(ws.settled_digest(), cold.settled_digest());
    }

    const STATEMENTS: &str = r#"local base = { speed = 1 }
local function scale(value)
    local doubled = value * 2
    return doubled
end
function MakeMover(name)
    local mover = setmetatable({}, base)
    local label
    label = "mover " .. name
    for key, entry in pairs(player.GetAll()) do
        local seen = entry
        print(key, seen)
    end
    local describe = function(suffix) return label .. suffix end
    print(describe("!"), scale(4))
    return mover
end
"#;

    const STATEMENT_KINDS: [DerivationKind; 7] = [
        DerivationKind::LocalStat,
        DerivationKind::AssignStat,
        DerivationKind::ForRangeStat,
        DerivationKind::Closure,
        DerivationKind::Call,
        DerivationKind::LocalFuncStat,
        DerivationKind::Setmetatable,
    ];

    fn statement_evaluations(ws: &VirtualWorkspace) -> [usize; 7] {
        STATEMENT_KINDS.map(|kind| ws.analysis.compilation.last_stats().evaluations(kind))
    }

    /// How often the edit from `old` to `new` evaluated each of
    /// `STATEMENT_KINDS`, once it left the index as a cold build has it.
    fn edit_statements(old: &str, new: &str) -> [usize; 7] {
        let mut ws = workspace(&[(EDITED, old), USER]);
        ws.def_file(EDITED, new);
        let ran = statement_evaluations(&ws);
        assert_as_cold(&ws, new);
        ran
    }

    #[test]
    fn a_comment_leaves_statements_standing() {
        let cold = workspace(&[(EDITED, STATEMENTS), USER]);
        let graph = cold.analysis.compilation.get_db().reader_graph();
        let file_id = cold.virtual_url_generator.new_uri(EDITED);
        let file_id = cold.analysis.get_file_id(&file_id).unwrap();
        for kind in STATEMENT_KINDS {
            assert!(
                graph.derivations_of_file(file_id).any(|id| id.kind == kind),
                "{kind:?} is not covered"
            );
        }

        for (at, _) in STATEMENTS.match_indices('\n') {
            let new = format!("{}\n-- a comment{}", &STATEMENTS[..at], &STATEMENTS[at..]);
            assert_eq!(edit_statements(STATEMENTS, &new), [0; 7], "{new}");
        }
    }

    #[test]
    fn a_changed_function_runs_its_own_statements_alone() {
        let text = |body: &str| format!("{STATEMENTS}function Edited(p)\n    {body}\nend\n");

        let ran = edit_statements(&text("local a = 1"), &text("local a = \"one\""));

        // The local, and the function that holds it.
        assert_eq!(ran, [1, 0, 0, 1, 0, 0, 0]);
    }

    /// The source layer types both the function and the local by annotation.
    #[test]
    fn a_changed_annotation_reaches_what_was_stored_over_it() {
        let text = |docs: &str, local: &str| {
            format!(
                "{docs}\nlocal function pick(value)\n    return value\nend\n\
                 function Uses()\n    {local}\n    local held = pick(1)\n    print(held)\nend\n"
            )
        };
        let plain = text("", "");
        for annotated in [
            text("---@return string", ""),
            text("---@param value string", ""),
            text("", "---@type number"),
        ] {
            for (from, to) in [(&plain, &annotated), (&annotated, &plain)] {
                edit(from, to);
            }
        }
    }

    /// Both assignments write the type of the local they share.
    #[test]
    fn a_changed_assignment_reaches_the_other_of_its_local() {
        let text = |value: &str| {
            format!(
                "local shared\nfunction Sets()\n    shared = {value}\nend\n\
                 function SetsToo()\n    shared = \"text\"\nend\n\
                 function Reads()\n    local read = shared\n    print(read)\nend\n"
            )
        };

        edit(&text("1"), &text("true"));
        edit(&text("1"), &text("nil"));
        edit(&text("Unknown()"), &text("{}"));
    }

    /// A call types the parameters of the local function it names.
    #[test]
    fn a_changed_call_reaches_the_local_function_it_types() {
        let text = |call: &str| {
            format!(
                "local function inner(value)\n    local held = value\n    print(held)\nend\n\
                 local function outer(value)\n    inner(value)\nend\n{call}\n"
            )
        };

        edit(&text("outer(42)"), &text("outer(\"\")"));
        edit(
            &text("if false then outer(42) end"),
            &text("if 12345 then outer(42) end"),
        );
    }

    /// Places a signature holds are relative to its function.
    #[test]
    fn a_comment_inside_a_constructor_moves_what_its_signature_names() {
        let text = |outside: &str, inside: &str| {
            format!(
                "local meta = {{}}\nmeta.__index = meta\n{outside}\n\
                 function Create(name)\n    {inside}\n    \
                 local made = setmetatable({{ name = name }}, meta)\n    return made\nend\n\
                 function Uses()\n    local thing = Create(\"a\")\n    print(thing.name)\nend\n"
            )
        };

        edit(&text("", ""), &text("-- outside", ""));
        edit(&text("", ""), &text("", "-- inside"));
    }

    /// A fallback covers what the statement left, which is what stands.
    #[test]
    fn a_statement_under_a_local_fallback_keeps_what_it_left() {
        let old = r#"---@class Spot
---@class Drawer
---@field Draw fun(at: Spot)
---@type Drawer
drawer = nil
function Covered()
    local spot = Undefined()
    drawer.Draw(spot)
end
"#;
        let new = old.replace("function Covered", "-- a comment\nfunction Covered");
        let ws = workspace(&[(EDITED, old), USER]);
        let position = u32::try_from(old.find("spot =").unwrap()).unwrap().into();
        let file_id = ws.virtual_url_generator.new_uri(EDITED);
        let file_id = ws.analysis.get_file_id(&file_id).unwrap();
        let types = ws.analysis.compilation.get_db().get_type_index();
        assert!(types.has_fallback_cover(&LuaDeclId::new(file_id, position).into()));

        let ran = edit_statements(old, &new);

        assert_eq!(ran[0], 0);
    }

    const MEMBERS: &str = r#"local PANEL = {}
PANEL.Size = 4
function PANEL:Init() self.label = "text" end
function PANEL:Paint(w, h) return self.label, w end
Tools = Tools or {}
Tools.list = { first = 1, second = "two" }
function Tools.Add(name, value) Tools.list[name] = value end
Tools.Add("third", 3)
local alias = Tools
alias.extra = { nested = { deep = 1 } }
function alias.Extra() return alias.extra.nested.deep end
local rows = { 1, 2 }
for i, row in ipairs(rows) do PANEL[row] = i end
"#;

    const MEMBER_KINDS: [DerivationKind; 3] = [
        DerivationKind::FuncStat,
        DerivationKind::AssignStat,
        DerivationKind::TableField,
    ];

    fn member_evaluations(ws: &VirtualWorkspace) -> [usize; 3] {
        MEMBER_KINDS.map(|kind| ws.analysis.compilation.last_stats().evaluations(kind))
    }

    /// How often the edit from `old` to `new` evaluated each of
    /// `MEMBER_KINDS`, once it and its undoing left the index as a cold build
    /// has it.
    fn edit_members(old: &str, new: &str) -> [usize; 3] {
        let mut ws = workspace(&[(EDITED, old), USER]);
        ws.def_file(EDITED, new);
        let ran = member_evaluations(&ws);
        assert_as_cold(&ws, new);
        ws.def_file(EDITED, old);
        assert_as_cold(&ws, old);
        ran
    }

    #[test]
    fn a_comment_leaves_the_writers_of_members_standing() {
        for (at, _) in MEMBERS.match_indices('\n') {
            let new = format!("{}\n-- a comment{}", &MEMBERS[..at], &MEMBERS[at..]);
            assert_eq!(edit_members(MEMBERS, &new), [0; 3], "{new}");
        }
    }

    #[test]
    fn a_changed_function_leaves_those_that_share_its_local_names_standing() {
        const SIBLING: &str = "function Menu.Other(part)
    local pnl = part
    local v = pnl
    pnl.shown = v
    print(pnl, v)
end
";
        let text = |sibling: &str, size: &str| {
            format!(
                "local function helper(value) local held = value print(held) end\n\
                 Menu = {{}}\n{sibling}\
                 do\nfunction Menu.Open(part)\n    local pnl = part\n    local v = {size}\n    \
                 helper(v)\n    print(pnl, v)\nend\nend\n"
            )
        };
        let ran = |sibling: &str| {
            let new = text(sibling, "\"wide\"");
            let mut ws = workspace(&[(EDITED, &text(sibling, "400")), USER]);
            ws.def_file(EDITED, &new);
            assert_as_cold(&ws, &new);
            (statement_evaluations(&ws), member_evaluations(&ws))
        };

        let alone = ran("");

        assert_eq!(ran(SIBLING), alone);
        // The locals of the edited body, and the helper's.
        assert!(alone.0[0] >= 3, "{alone:?}");
    }

    /// The class a declaration carries is where the members of the global it
    /// names are filed, whoever writes them.
    #[test]
    fn a_changed_declaration_moves_the_members_written_through_it() {
        let text = |declaration: &str| {
            format!(
                "{declaration}\nfunction Held.Get() return Held.value end\nHeld.value = 1\n\
                 local other = Held\nother.more = \"more\"\n"
            )
        };
        let declarations = [
            "Held = {}",
            "Held = Held or {}",
            "local Held = {}",
            "---@class HeldClass\nHeld = {}",
            "---@class OtherClass\nHeld = {}",
            "---@class HeldClass\nlocal Held = {}",
        ];

        for from in declarations {
            for to in declarations {
                if from != to {
                    edit_members(&text(from), &text(to));
                }
            }
        }
    }

    /// Whether a statement of the edited file proposed a class for a global.
    fn proposes_path_class(ws: &VirtualWorkspace) -> bool {
        let graph = ws.analysis.compilation.get_db().reader_graph();
        graph.derivations().any(|id| {
            id.kind.is_statement()
                && graph
                    .outputs_of(id)
                    .any(|key| matches!(key, FactKey::PathClassContrib(_)))
        })
    }

    #[test]
    fn a_statement_that_binds_a_global_to_a_class_keeps_it_bound() {
        let text = |class: &str, middle: &str| {
            format!(
                "---@class {class}\nlocal Fuel = {{}}\nfunction Fuel.Burn() end\n{middle}\n\
                 Engine = Engine or {{}}\nEngine.Fuel = Fuel\n\
                 function Engine.Fuel.Fill(amount) return amount end\nEngine.Fuel.level = 3\n"
            )
        };
        let old = text("Fuel", "");
        assert!(proposes_path_class(&workspace(&[(EDITED, &old), USER])));

        assert_eq!(edit_members(&old, &text("Fuel", "-- a comment")), [0; 3]);
        edit_members(&old, &text("Diesel", ""));
        edit_members(&old, &old.replace("Engine.Fuel = Fuel", "Engine.Fuel = {}"));
    }

    /// Two statements propose a class for one global: with one gone, the
    /// members both name move to the other's.
    #[test]
    fn a_lost_class_proposal_moves_the_members_that_stand() {
        let text = |first: &str| {
            format!(
                "---@class Alpha\nlocal Alpha = {{}}\n---@class Beta\nlocal Beta = {{}}\n\
                 Shared = {{}}\nfunction Shared.First() Shared.Kind = {first} end\n\
                 function Shared.Second() Shared.Kind = Beta end\n\
                 function Shared.Kind.Use() return 1 end\n"
            )
        };

        // A proposal that wins notes the class it won over, so which keys the
        // writers note goes by the order they ran in: what the keys hold does
        // not.
        let values = |ws: &VirtualWorkspace, of: &VirtualWorkspace| {
            let db = ws.analysis.compilation.get_db();
            let graph = of.analysis.compilation.get_db().reader_graph();
            let mut values = graph
                .derivations()
                .flat_map(|id| graph.outputs_of(id))
                .map(|key| format!("{key:?} = {:x}", db.fact_fingerprint(key)))
                .collect::<Vec<_>>();
            values.sort();
            values
        };
        for (from, to) in [("Alpha", "nil"), ("Alpha", "Beta")] {
            let mut ws = workspace(&[(EDITED, &text(from)), USER]);
            for value in [to, from] {
                ws.def_file(EDITED, &text(value));
                let cold = workspace(&[(EDITED, &text(value)), USER]);
                assert_eq!(ws.stale_derivations(), Vec::new());
                assert_eq!(ws.phantom_derivations(), Vec::new());
                assert_eq!(values(&ws, &ws), values(&cold, &ws));
                assert_eq!(values(&ws, &cold), values(&cold, &cold));
                assert_eq!(ws.settled_digest(), cold.settled_digest());
            }
        }
    }

    /// How many evaluations a run makes before the next edit interrupts it.
    /// `None` leaves the readers of what the edit moved unqueued.
    const INTERRUPTED_AFTER: [Option<usize>; 5] = [None, Some(0), Some(5), Some(20), Some(60)];

    /// Takes in each of `texts`, all but the first while the run of the one
    /// before it has made `evaluations`, and settles the last.
    fn type_through(ws: &mut VirtualWorkspace, texts: &[&str], evaluations: Option<usize>) {
        let uri = ws.virtual_url_generator.new_uri(EDITED);
        for (at, text) in texts.iter().enumerate() {
            let file_id = ws
                .analysis
                .update_file_text_only(&uri, text.to_string())
                .unwrap();
            ws.analysis.begin_reindex(vec![file_id]);
            if let Some(evaluations) = evaluations.filter(|_| at + 1 < texts.len()) {
                ws.analysis.advance_reindex(Slice::Evaluations(evaluations));
            }
        }
        let settled = ws.analysis.advance_reindex(Slice::Whole);
        assert!(matches!(settled, UpdateProgress::Settled(_)));
    }

    fn assert_diagnosed_as_cold(ws: &VirtualWorkspace, text: &str) {
        let cold = workspace(&[(EDITED, text), USER]);
        let diagnosed = |ws: &VirtualWorkspace| {
            [EDITED, USER.0].map(|path| {
                let uri = ws.virtual_url_generator.new_uri(path);
                let file_id = ws.analysis.get_file_id(&uri).unwrap();
                ws.analysis
                    .diagnose_file(file_id, tokio_util::sync::CancellationToken::new())
            })
        };
        assert_eq!(diagnosed(ws), diagnosed(&cold), "{text}");
    }

    /// A workspace holding `old`, settled on the last of `texts` as a cold
    /// build has it.
    fn typed(old: &str, texts: &[&str], evaluations: Option<usize>) -> VirtualWorkspace {
        let mut ws = workspace(&[(EDITED, old), USER]);
        type_through(&mut ws, texts, evaluations);
        let last = texts.last().unwrap();
        assert_as_cold(&ws, last);
        assert_diagnosed_as_cold(&ws, last);
        // What settled is what the next edit goes by.
        ws.def_file(EDITED, old);
        assert_as_cold(&ws, old);
        type_through(&mut ws, texts, evaluations);
        ws
    }

    #[test]
    fn comments_typed_into_an_unsettled_run_leave_every_kind_standing() {
        let old = format!("{HEAD}{STATEMENTS}{TAIL}{MEMBERS}");
        let first = format!("-- one\n{old}");
        let second = format!("-- one\n{HEAD}-- and two\n{STATEMENTS}{TAIL}{MEMBERS}");
        for evaluations in INTERRUPTED_AFTER {
            let ws = typed(&old, &[&first, &second], evaluations);

            let ([targets, _, helpers, params, writes], statements, members) = ran(&ws);
            assert_eq!(
                [targets, helpers, params, writes],
                [0; 4],
                "{evaluations:?}"
            );
            assert_eq!(statements, [0; 7], "{evaluations:?}");
            assert_eq!(members, [0; 3], "{evaluations:?}");
        }
    }

    /// Three functions, the last untouched and optional.
    fn functions(first: &str, second: &str, untouched: &str) -> String {
        format!(
            "Menu = {{}}\n\
             function Menu.First(part)\n    local size = {first}\n    \
             part.width = size\n    return size\nend\n\
             function Menu.Second(part)\n    local label = {second}\n    \
             part.text = label\n    return label\nend\n{untouched}"
        )
    }

    const UNTOUCHED: &str = "function Menu.Third(part)
    local held = part
    local shown
    shown = held
    part.visible = shown
    print(held, shown)
    net.Start(\"score\")
    net.Send(part)
end
";

    type Ran = ([usize; 5], [usize; 7], [usize; 3]);

    fn ran(ws: &VirtualWorkspace) -> Ran {
        (
            evaluations(ws),
            statement_evaluations(ws),
            member_evaluations(ws),
        )
    }

    #[test]
    fn a_burst_of_edits_moves_what_stands_through_each() {
        let text = |untouched: &str| {
            let old = functions("1", "\"a\"", untouched);
            let edited = functions("\"wide\"", "\"a\"", untouched);
            [
                format!("\n{old}"),
                format!("\n{edited}"),
                format!("\n-- longer than what it moves\n{edited}"),
                old,
            ]
        };
        for evaluations in INTERRUPTED_AFTER {
            let burst = |untouched: &str| {
                let [first, second, third, old] = text(untouched);
                ran(&typed(&old, &[&first, &second, &third], evaluations))
            };

            assert_eq!(burst(UNTOUCHED).1, burst("").1, "{evaluations:?}");
        }
    }

    /// The run of the first edit left the first function part way.
    #[test]
    fn what_an_unsettled_run_reached_settles_after_an_edit_elsewhere() {
        for evaluations in INTERRUPTED_AFTER {
            let edits = |untouched: &str| {
                let old = functions("1", "\"a\"", untouched);
                let first = functions("\"wide\"", "\"a\"", untouched);
                let second = functions("\"wide\"", "2", untouched);
                ran(&typed(&old, &[&first, &second], evaluations))
            };

            let alone = edits("");

            assert!(alone.1[0] >= 2, "{alone:?}");
            assert_eq!(edits(UNTOUCHED).1, alone.1, "{evaluations:?}");
        }
    }

    /// The config decides the type of the local, which nothing records.
    #[test]
    fn a_config_change_in_an_unsettled_run_leaves_nothing_standing() {
        let old = "---@type string[]\nlocal names = {}\nfunction First()\n    \
                   local first = names[1]\n    print(first)\nend\n";
        let [first, second] = ["-- one\n", "-- one\n-- two\n"].map(|head| format!("{head}{old}"));
        let configured = |strict: bool| {
            let mut emmyrc = Emmyrc::default();
            emmyrc.gmod.enabled = true;
            emmyrc.strict.array_index = strict;
            std::sync::Arc::new(emmyrc)
        };
        let build = |text: &str, strict: bool| {
            let mut ws = VirtualWorkspace::new();
            ws.analysis.apply_config(configured(strict));
            ws.def_file(EDITED, text);
            ws
        };
        assert_ne!(
            build(&second, true).settled_digest(),
            build(&second, false).settled_digest()
        );

        let mut ws = build(old, true);
        let uri = ws.virtual_url_generator.new_uri(EDITED);
        let file_id = ws.analysis.update_file_text_only(&uri, first).unwrap();
        ws.analysis.begin_reindex(vec![file_id]);
        ws.analysis.apply_config(configured(false));
        ws.analysis
            .update_file_text_only(&uri, second.clone())
            .unwrap();
        let files = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_all_file_ids();
        ws.analysis.begin_reindex_files(files);
        ws.analysis.advance_reindex(Slice::Whole);

        assert_eq!(ws.settled_digest(), build(&second, false).settled_digest());
    }

    /// The signature that stands in one file names a place in the other.
    #[test]
    fn what_stands_in_an_unsettled_run_follows_an_edit_of_the_file_it_names() {
        let maker = "function MakeMover()\n    local mover = {}\n    return mover\nend\n";
        let user = "function Uses()\n    local mover = MakeMover()\n    return mover\nend\n";
        let [maker_after, user_after] = [maker, user].map(|text| format!("-- moved\n{text}"));
        let mut ws = workspace(&[(EDITED, maker), (USER.0, user)]);

        for (path, text) in [(USER.0, &user_after), (EDITED, &maker_after)] {
            let uri = ws.virtual_url_generator.new_uri(path);
            let file_id = ws
                .analysis
                .update_file_text_only(&uri, text.clone())
                .unwrap();
            ws.analysis.begin_reindex(vec![file_id]);
        }
        ws.analysis.advance_reindex(Slice::Whole);

        let cold = workspace(&[(EDITED, &maker_after), (USER.0, &user_after)]);
        assert_eq!(stored(&ws), stored(&cold));
        assert_eq!(ws.stale_derivations(), Vec::new());
    }

    /// The first edit moves a fact that what stands in the second file reads,
    /// alone and in a loop, wherever its run is interrupted.
    #[test]
    fn what_reads_a_fact_an_unsettled_run_moved_settles_as_a_cold_build() {
        const READER: &str = "Ring = {}
function ReadsSeed()
    local held = Seed
    return held
end
function TurnsFirst()
    Ring.first = Ring.second or Seed
end
function TurnsSecond()
    Ring.second = Ring.first
end
function Calls(ply)
    Target(ply)
    Ring[ply] = Target
    SendTarget(ply)
end
";
        let [number, text] = [
            "Seed = 1\nfunction Target(p) end\nfunction SendTarget(p) net.Start(\"score\") net.Send(p) end\n",
            "Seed = \"text\"\nTarget = 1\nfunction SendTarget(p, q) net.Start(\"score\") net.Send(q) end\n",
        ];
        let moved = format!("-- moved\n{READER}");
        let mut ws = workspace(&[(EDITED, number), (USER.0, READER)]);
        let cold = workspace(&[(EDITED, text), (USER.0, &moved)]);

        for evaluations in (0..).step_by(3) {
            let mut interrupted = false;
            for (path, text) in [(EDITED, text), (USER.0, moved.as_str())] {
                let uri = ws.virtual_url_generator.new_uri(path);
                let file_id = ws
                    .analysis
                    .update_file_text_only(&uri, text.to_string())
                    .unwrap();
                ws.analysis.begin_reindex(vec![file_id]);
                if path == EDITED {
                    let progress = (0..=evaluations)
                        .map(|_| ws.analysis.advance_reindex(Slice::Evaluations(1)))
                        .find(|progress| *progress != UpdateProgress::Settling);
                    interrupted = progress.is_none();
                }
            }
            ws.analysis.advance_reindex(Slice::Whole);

            assert_eq!(ws.stale_derivations(), Vec::new(), "{evaluations}");
            assert_eq!(stored(&ws), stored(&cold), "{evaluations}");
            assert_eq!(ws.settled_digest(), cold.settled_digest(), "{evaluations}");
            if !interrupted {
                assert!(evaluations > 5, "the run was hardly interrupted");
                return;
            }
            ws.def_files(vec![(EDITED, number), (USER.0, READER)]);
        }
    }
}
