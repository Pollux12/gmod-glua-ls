#[cfg(test)]
mod test {
    use std::sync::mpsc;
    use std::time::Duration;

    use crate::{DiagnosticCode, VirtualWorkspace};

    /// The semantic digest of `source` analysed on its own, or `None` when the
    /// analysis does not settle within a generous bound.
    fn settled_digest(source: &str) -> Option<Vec<String>> {
        let source = source.to_string();
        let (tx, rx) = mpsc::channel();
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || {
                let mut ws = VirtualWorkspace::new_with_init_std_lib();
                ws.def(&source);
                let _ = tx.send(ws.semantic_digest());
            })
            .expect("analysis thread");
        rx.recv_timeout(Duration::from_secs(30)).ok()
    }

    /// `argumentsTable` copies the parameter before the parameter is rewrapped
    /// in a table holding the copy. The rewrap is a later write: the copy reads
    /// what was passed, so neither statement's type feeds the other's.
    #[test]
    fn a_parameter_rewrapped_in_a_table_of_its_own_copy_settles() {
        let digest = settled_digest(
            r#"
            local function run(arguments)
                local argumentsTable = arguments
                arguments = { argumentsTable }
                return arguments
            end
            run({ 10 })
            "#,
        )
        .expect("the analysis settles");
        let copy = digest
            .iter()
            .find(|line| line.contains(": argumentsTable = "))
            .expect("the copy is typed");
        assert!(
            !copy.contains('('),
            "the copy holds what was passed: {copy}"
        );
    }

    /// `c` copies the global before the global is assigned a table holding
    /// the copy, so each statement's type feeds the other's.
    #[test]
    fn a_global_assigned_a_table_of_its_own_copy_settles() {
        let digest = settled_digest("local c = G\nG = { c }\n").expect("the analysis settles");
        let types = digest
            .iter()
            .filter_map(|line| line.split_once(": ").map(|(_, typed)| typed))
            .collect::<Vec<_>>();
        assert_eq!(types, ["G = ((table))", "G = ((table))", "c = ((table))"]);
    }

    /// Each call puts what the other made inside what it makes.
    #[test]
    fn calls_that_wrap_what_one_another_made_settle() {
        const FIELDS: &str = r#"
            Cached = { first = 1, second = 1 }
            function SetFirst() Cached.first = wrap(Cached.second) end
            function SetSecond() Cached.second = wrap(Cached.first) end
            result = Cached.first
        "#;
        const FUNCTIONS: &str = r#"
            local second
            local function first(n) if n > 3 then return 1 end return wrap(second(n + 1)) end
            function second(n) if n > 3 then return 1 end return wrap(first(n + 1)) end
            result = first(1)
        "#;
        const LOOP: &str = r#"
            local values = { a = 1 }
            for _, value in pairs(values) do
                values.b = wrap(value)
                values.c = wrap(values.b)
            end
            result = values.b
        "#;
        let result = |returned: &str, source: &str| {
            let wrap = format!(
                "---@generic T\n---@param value T\n---@return {returned}\nfunction wrap(value) end\n"
            );
            settled_digest(&format!("{wrap}{source}"))?
                .iter()
                .find_map(|line| Some(line.split_once("result = ")?.1.to_string()))
        };
        for returned in ["table<string, T>", "fun(): T", "{ held: T }", "[T, T]"] {
            for source in [FIELDS, FUNCTIONS, LOOP] {
                assert!(
                    result(returned, source).is_some(),
                    "`{returned}` does not settle in {source}"
                );
            }
        }
        assert_eq!(
            [FIELDS, FUNCTIONS, LOOP].map(|source| result("T[]", source)),
            [
                "((integer|table)[]|integer)",
                "((1|table)[]|1)",
                "(1|table)[]"
            ]
            .map(|typ| Some(typ.to_string()))
        );
    }

    #[test]
    fn functions_that_return_each_other_match_themselves() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::AssignTypeMismatch,
            r#"
            Cached = { first = 1, second = 1 }
            function SetFirst()
                local second = Cached.second
                Cached.first = function() return second end
            end
            function SetSecond()
                local first = Cached.first
                Cached.second = function() return first end
            end
            "#,
        ));
    }

    /// A row that holds no summary of the literal keeps its positions, so an
    /// index through it reads the exact value.
    #[test]
    fn a_row_nested_without_a_cycle_keeps_its_positions() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "lua/autorun/sh_rows.lua",
            r#"
            local row = { 1, "x" }
            local rows = { row }
            local value = rows[1][2]
            "#,
        );

        let value = ws.local_ty(file_id, "value");
        assert_eq!(ws.humanize_type(value), "\"x\"");
    }

    #[test]
    fn a_value_read_through_a_nested_row_is_checked_against_its_annotation() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::AssignTypeMismatch,
            r#"
            local row = { 1, "x" }
            local rows = { row }
            ---@type number
            local value = rows[1][2]
            "#,
        ));
    }

    /// A local that caches the entity the function creates is assigned from a
    /// local that reads the cache first.
    #[test]
    fn a_cached_local_read_before_its_assignment_settles() {
        let digest = settled_digest(
            r#"
            ---@meta
            ---@class Entity
            local Entity = {}
            ---@return boolean
            ---@return_cast self Entity
            ---@[self_guard("gmod.entity")]
            function Entity:IsValid() end

            ---@class NULL : Entity
            ---@type NULL
            NULL = nil

            ents = {}
            ---@generic T : Entity
            ---@param class `T`
            ---@return (instance) T|NULL
            function ents.Create(class) end

            local cached = NULL
            local function make(typ)
                local ent = cached:IsValid() and cached or ents.Create("env_entity_dissolver")
                ent:Spawn()
                cached = ent
            end
            "#,
        );
        assert!(digest.is_some(), "the analysis settles");
    }

    #[test]
    fn a_local_written_after_a_guarded_write_of_its_own_comparison_settles() {
        let digest = settled_digest(
            r#"
            ---@class filelib
            file = {}
            ---@param name string
            ---@param content string
            function file.Write(name, content) end

            local last_backup
            function f(data)
                local str = pace.luadata.Encode(data)
                if str ~= last_backup then
                    file.Write("x", str)
                    last_backup = str
                end
            end
            "#,
        );
        assert!(digest.is_some(), "the analysis settles");
    }

    /// A local initialized to a subclass (`Player`), read for a subclass
    /// method before being conditionally reassigned to its superclass
    /// (`Entity`), settles cleanly across every schedule with exact flow types.
    #[test]
    fn a_subclass_local_reassigned_to_its_superclass_after_method_call_settles() {
        let source = r#"
            ---@meta
            ---@class Entity
            local Entity = {}
            ---@return boolean
            ---@return_cast self Entity
            ---@[self_guard("gmod.entity")]
            function Entity:IsValid() end

            ---@class Player : Entity
            local Player = {}
            ---@return Entity
            function Player:GetViewEntity() end
            ---@return Entity
            function Player:lvsGetVehicle() end

            ---@return Player
            local function LocalPlayer() end

            ---@param ent any
            ---@return boolean
            local function IsValid(ent) end

            local function f()
                local Target = LocalPlayer()
                if IsValid(Target) then
                    local veh = Target:lvsGetVehicle()
                    local ViewEnt = Target:GetViewEntity()
                    if IsValid(ViewEnt) then
                        Target = ViewEnt
                        local assigned = Target
                    end
                    local after = Target
                end
            end
        "#;

        let mut digests = Vec::new();
        for schedule in [
            crate::Schedule::Canonical,
            crate::Schedule::Reversed,
            crate::Schedule::Deferred,
        ] {
            let mut ws = VirtualWorkspace::new();
            ws.analysis.compilation.set_schedule(schedule);
            let file_id = ws.def_file("lua/autorun/cl_target.lua", source);

            let veh = ws.local_ty(file_id, "veh");
            let view_ent = ws.local_ty(file_id, "ViewEnt");
            let assigned = ws.local_ty(file_id, "assigned");
            let after = ws.local_ty(file_id, "after");
            assert_eq!(ws.humanize_type(veh), "Entity", "{schedule:?}");
            assert_eq!(ws.humanize_type(view_ent), "Entity", "{schedule:?}");
            assert_eq!(ws.humanize_type(assigned), "Entity", "{schedule:?}");
            let after_ty = ws.humanize_type(after);
            assert!(
                after_ty.contains("Entity"),
                "post-join Target must admit Entity ({schedule:?}): {after_ty}"
            );

            let diagnostics = ws
                .analysis
                .diagnose_file(file_id, tokio_util::sync::CancellationToken::new())
                .unwrap_or_default();
            let forbidden = [
                DiagnosticCode::UndefinedField.get_name(),
                DiagnosticCode::InferUnguardedChild.get_name(),
                DiagnosticCode::NeedCheckNil.get_name(),
            ];
            for diag in &diagnostics {
                let code = match &diag.code {
                    Some(lsp_types::NumberOrString::String(code)) => code.as_str(),
                    _ => "",
                };
                assert!(
                    !forbidden.contains(&code),
                    "unexpected diagnostic under {schedule:?}: {diag:?}"
                );
            }
            digests.push(ws.semantic_digest());
        }

        assert_eq!(digests[1], digests[0], "Reversed matches Canonical");
        assert_eq!(digests[2], digests[0], "Deferred matches Canonical");
    }
}
