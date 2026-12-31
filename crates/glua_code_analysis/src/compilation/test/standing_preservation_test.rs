//! An edit leaves the derivations of the statements it does not reach with what
//! they stored: they are not evaluated again, and the index comes out as a cold
//! build has it.
#[cfg(test)]
mod test {
    use crate::db_index::derivation::DerivationKind;
    use crate::{Emmyrc, VirtualWorkspace};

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

    /// Every derivation of `KINDS` with what each fact it wrote holds.
    fn stored(ws: &VirtualWorkspace) -> Vec<String> {
        let db = ws.analysis.compilation.get_db();
        let graph = db.reader_graph();
        let mut stored = graph
            .derivations()
            .filter(|id| KINDS.contains(&id.kind))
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
}
