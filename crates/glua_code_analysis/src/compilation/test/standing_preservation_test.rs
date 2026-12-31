//! An edit leaves the derivations of the statements it does not reach with what
//! they stored: they are not evaluated again, and the index comes out as a cold
//! build has it.
#[cfg(test)]
mod test {
    use crate::db_index::derivation::DerivationKind;
    use crate::{Emmyrc, LuaDeclId, VirtualWorkspace};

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
        assert_eq!(stored(ws), stored(&cold));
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
}
