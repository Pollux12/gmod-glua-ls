#[cfg(test)]
mod test {
    use glua_parser::LuaAstNode;
    use lsp_types::NumberOrString;
    use rowan::{TextRange, TextSize};
    use tokio_util::sync::CancellationToken;

    use crate::{DiagnosticCode, Emmyrc, FileId, LuaMemberKey, LuaType, VirtualWorkspace};

    const REGISTRY: &str = r#"local Registry = {}
local Siren = { Name = "Siren", Volume = 10, Shape = { Kind = "tone" } }
local Horn = { Name = "Horn", Volume = 20, Shape = { Kind = "brass", Power = 3 } }
local function Register(data)
    Registry[data.Name] = data
end
Register(Siren)
Register(Horn)
local siren_volume = Registry.Siren.Volume
local horn_volume = Registry.Horn.Volume
local siren_shape_kind = Registry.Siren.Shape.Kind
local horn_shape_power = Registry.Horn.Shape.Power
local missing = Registry.Missing
"#;

    pub(super) fn workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.gmod.dynamic_fields_global = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws
    }

    pub(super) fn undefined_fields(ws: &mut VirtualWorkspace, file_id: FileId) -> Vec<String> {
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedField);
        let code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        ws.analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == code)
            .map(|diagnostic| diagnostic.message)
            .collect()
    }

    pub(super) fn is_integer_literal(typ: &LuaType, value: i64) -> bool {
        matches!(
            typ,
            LuaType::IntegerConst(actual) | LuaType::DocIntegerConst(actual) if *actual == value
        )
    }

    pub(super) fn is_string_literal(typ: &LuaType, value: &str) -> bool {
        match typ {
            LuaType::StringConst(actual) | LuaType::DocStringConst(actual) => {
                actual.as_str() == value
            }
            _ => false,
        }
    }

    pub(super) fn type_contains_integer_literal(typ: &LuaType, value: i64) -> bool {
        match typ {
            LuaType::IntegerConst(actual) | LuaType::DocIntegerConst(actual) => *actual == value,
            LuaType::Union(union) => union
                .types()
                .any(|inner| type_contains_integer_literal(inner, value)),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(inner, _)| type_contains_integer_literal(inner, value)),
            _ => false,
        }
    }

    #[test]
    fn conditional_numeric_update_preserves_array_index_policy() {
        let mut ws = workspace();
        let path = "lua/autorun/client/cl_array_update.lua";
        let source = r#"
            local function replace(t, k)
                local x = t[k].x
                t[k] = { y = x }
            end
            local function run(src)
                local t = {}
                local i = #src
                while i >= 1 do
                    t[i] = {}
                    if t[i].x and (i == 1 or i == 2) then
                        replace(t, i)
                    end
                    i = i - 1
                end
                if #src > 0 then print(t[1].y) end
            end
        "#;
        for (strict, text, expected) in [
            (false, source.to_string(), false),
            (true, source.to_string(), true),
            (false, source.replace("t[i] = {}", ""), true),
            (false, source.to_string(), false),
        ] {
            let mut config = Emmyrc::default();
            config.strict.array_index = strict;
            ws.update_emmyrc(config);
            let file = ws.def_file(path, &text);
            ws.analysis
                .diagnostic
                .enable_only(DiagnosticCode::NeedCheckNil);
            let diagnostics = ws
                .analysis
                .diagnose_file(file, CancellationToken::new())
                .unwrap_or_default();
            assert_eq!(
                diagnostics
                    .iter()
                    .any(|d| d.message.contains("t[1] may be nil")),
                expected,
                "{strict} {diagnostics:?}"
            );
        }
    }

    #[test]
    fn installed_vararg_decorator_preserves_wrapped_arguments() {
        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/server/sv_registry.lua",
            r#"
            Registry = {}
            ---@param value number
            ---@return {id: number}?
            function Registry.Action(value) if value > 0 then return {id=value} end end
        "#,
        );
        let path = "lua/autorun/server/sv_decorate.lua";
        let decorator = r#"
            local function Decorate(key)
                local previous = Registry[key]
                Registry[key] = function(...)
                    local result = previous(...)
                    print(result)
                    return result
                end
            end
            Decorate("Action")
        "#;
        ws.def_file(path, decorator);
        let reader = ws.def_file(
            "lua/autorun/server/sv_use.lua",
            r#"
            Registry.Action("bad")
            local action = Registry.Action
            local result = Registry.Action(1)
            print(result.id)
        "#,
        );
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::ParamTypeMismatch);
        let mismatches = |ws: &mut VirtualWorkspace| {
            ws.analysis
                .diagnose_file(reader, CancellationToken::new())
                .unwrap_or_default()
                .into_iter()
                .filter(|d| d.message.contains("expected `number`"))
                .count()
        };
        assert_eq!(mismatches(&mut ws), 1);
        ws.def_file(path, &decorator.replace("previous(...)", "previous(1)"));
        assert_eq!(mismatches(&mut ws), 0);
        ws.def_file(path, decorator);
        assert_eq!(mismatches(&mut ws), 1);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::NeedCheckNil);
        let nullable = |ws: &mut VirtualWorkspace| {
            ws.analysis
                .diagnose_file(reader, CancellationToken::new())
                .unwrap_or_default()
                .iter()
                .any(|d| d.message.contains("result may be nil"))
        };
        assert!(nullable(&mut ws));
        let wrapper = ws.def_file(path, &decorator.replace("return result", "return {id=1}"));
        let action = ws.local_ty(reader, "action");
        assert!(
            matches!(&action, LuaType::Union(arms) if arms.types().any(|arm| matches!(arm, LuaType::Signature(id) if id.get_file_id() == wrapper))),
            "{action:?}"
        );
    }

    #[test]
    fn local_captured_registry_resolves_distinct_call_values_and_shapes() {
        let mut ws = workspace();
        let file_id = ws.def_file("lua/autorun/sh_registry.lua", REGISTRY);

        let siren_volume = ws.local_ty(file_id, "siren_volume");
        let horn_volume = ws.local_ty(file_id, "horn_volume");
        let siren_shape_kind = ws.local_ty(file_id, "siren_shape_kind");
        let horn_shape_power = ws.local_ty(file_id, "horn_shape_power");

        assert!(
            is_integer_literal(&siren_volume, 10),
            "Siren.Volume should resolve to 10, got {siren_volume:?}"
        );
        assert!(
            is_integer_literal(&horn_volume, 20),
            "Horn.Volume should resolve to 20, got {horn_volume:?}"
        );
        assert!(
            is_string_literal(&siren_shape_kind, "tone"),
            "Siren.Shape.Kind should resolve to \"tone\", got {siren_shape_kind:?}"
        );
        assert!(
            is_integer_literal(&horn_shape_power, 3),
            "Horn.Shape.Power should resolve to 3, got {horn_shape_power:?}"
        );

        let diagnostics = undefined_fields(&mut ws, file_id);
        assert_eq!(
            diagnostics.len(),
            1,
            "only `Missing` is undefined: {diagnostics:?}"
        );
        assert!(
            diagnostics[0].contains("Missing"),
            "diagnostic should name `Missing`: {diagnostics:?}"
        );
    }

    #[test]
    fn local_captured_registry_list_and_definition_follow_calls() {
        let mut ws = workspace();
        let file_id = ws.def_file("lua/autorun/sh_registry.lua", REGISTRY);
        let expected_lhs = occurrence_range(REGISTRY, "Registry[data.Name]", 0);
        let table_range = occurrence_range(REGISTRY, "{}", 0);
        let db = ws.analysis.compilation.get_db();
        let owner = db
            .get_dynamic_field_index()
            .iter_all_field_definitions()
            .find_map(|(owner, fields)| fields.contains_key("Siren").then(|| owner.clone()))
            .expect("Registry should own an installed Siren field");
        let definitions = db
            .get_dynamic_field_index()
            .field_definitions(&owner, "Siren");
        assert_eq!(
            definitions,
            &[crate::InFiled::new(file_id, expected_lhs)],
            "Siren's definition should be the true LHS write in Register"
        );

        let prefix_type = LuaType::TableConst(crate::InFiled::new(file_id, table_range));
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let mut names = semantic_model
            .get_member_infos(&prefix_type)
            .expect("member infos")
            .into_iter()
            .filter_map(|member| member.key.get_name().map(str::to_string))
            .collect::<Vec<_>>();
        names.sort();
        assert!(names.contains(&"Siren".to_string()), "members: {names:?}");
        assert!(names.contains(&"Horn".to_string()), "members: {names:?}");
        assert!(
            !names.contains(&"Missing".to_string()),
            "members: {names:?}"
        );
        let siren_members = semantic_model
            .get_member_info_with_key(&prefix_type, LuaMemberKey::name("Siren"), false)
            .expect("keyed member lookup");
        assert_eq!(siren_members.len(), 1);
    }

    #[test]
    fn local_captured_registry_removal_revert_edit_rename_and_reopen() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_registry.lua";
        let file_id = ws.def_file(path, REGISTRY);
        assert!(is_integer_literal(
            &ws.local_ty(file_id, "siren_volume"),
            10
        ));

        ws.def_file(path, &REGISTRY.replace("Register(Siren)\n", ""));
        let after_remove = undefined_fields(&mut ws, file_id);
        assert!(
            after_remove.iter().any(|message| message.contains("Siren")),
            "removing the Siren call should withdraw Siren: {after_remove:?}"
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "horn_volume"), 20),
            "removing Siren must keep Horn"
        );

        ws.def_file(path, REGISTRY);
        assert!(is_integer_literal(
            &ws.local_ty(file_id, "siren_volume"),
            10
        ));

        ws.def_file(path, &REGISTRY.replace("Volume = 10", "Volume = 99"));
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "siren_volume"), 99),
            "same-length value edit should update the installed value"
        );

        ws.def_file(
            path,
            &REGISTRY
                .replace("Name = \"Siren\"", "Name = \"Alarm\"")
                .replace(
                    "local horn_volume = Registry.Horn.Volume",
                    "local horn_volume = Registry.Horn.Volume\nlocal alarm_volume = Registry.Alarm.Volume",
                ),
        );
        let after_rename = undefined_fields(&mut ws, file_id);
        assert!(
            after_rename.iter().any(|message| message.contains("Siren")),
            "renaming the key should withdraw Siren: {after_rename:?}"
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "alarm_volume"), 10),
            "Alarm should still carry the Siren-shaped table"
        );

        let uri = ws.virtual_url_generator.new_uri(path);
        ws.analysis
            .update_file_by_uri(&uri, None)
            .expect("file should be removed");
        let reopened_id = ws.def_file(path, REGISTRY);
        assert!(
            is_integer_literal(&ws.local_ty(reopened_id, "siren_volume"), 10),
            "reopening the file should behave like a cold build"
        );
    }

    #[test]
    fn absent_key_is_discovered_and_withdrawn_when_installer_changes() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_registry.lua";
        let empty_installer =
            REGISTRY.replace("    Registry[data.Name] = data\n", "    return data\n");
        let file_id = ws.def_file(path, &empty_installer);
        {
            let db = ws.analysis.compilation.get_db();
            let graph = db.reader_graph();
            let reads = graph
                .derivations_of_file(file_id)
                .filter(|id| id.kind == crate::db_index::derivation::DerivationKind::CallSiteParam)
                .flat_map(|id| graph.reads_of(id).cloned().collect::<Vec<_>>())
                .collect::<Vec<_>>();
            assert!(
                reads.iter().any(|key| matches!(
                    key,
                    crate::db_index::derivation::FactKey::InstallerSummary(_)
                )),
                "a call to a closure without an installer summary must read the negative summary key: {reads:?}"
            );
        }
        let initial = undefined_fields(&mut ws, file_id);
        assert!(
            initial.iter().any(|message| message.contains("Siren")),
            "without the write Siren is absent: {initial:?}"
        );

        ws.def_file(path, REGISTRY);
        assert!(is_integer_literal(
            &ws.local_ty(file_id, "siren_volume"),
            10
        ));
        assert!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam)
                >= 1,
            "adding the installer effect must wake its call sites"
        );
        let installed = undefined_fields(&mut ws, file_id);
        assert!(
            !installed.iter().any(|message| message.contains("Siren")),
            "installing Siren must clear its absence: {installed:?}"
        );

        ws.def_file(path, &empty_installer);
        assert!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam)
                >= 1,
            "removing the installer effect must wake its call sites"
        );
        let withdrawn = undefined_fields(&mut ws, file_id);
        assert!(
            withdrawn.iter().any(|message| message.contains("Siren")),
            "removing the installer contract must restore Siren's absence: {withdrawn:?}"
        );
    }

    #[test]
    fn unrelated_closure_edits_do_not_replay_caller_but_installer_changes_do() {
        let mut ws = workspace();
        let lib_path = "lua/autorun/sh_projection_lib.lua";
        let caller_path = "lua/autorun/sh_projection_caller.lua";
        let source = "M = {}\nlocal Registry = {}\nlocal function Register(data)\n    Registry[data.Name] = data\nend\nM.Register = Register\nlocal function Unrelated(x)\n    return x + 1\nend\n";
        let lib_id = ws.def_file(lib_path, source);
        let caller_id = ws.def_file(
            caller_path,
            "local Siren = { Name = \"Siren\", Volume = 10 }\nM.Register(Siren)\n",
        );
        let installed_site = {
            let db = ws.analysis.compilation.get_db();
            let site = db
                .get_dynamic_field_index()
                .iter_installed_sites()
                .find(|(site, _)| site.file_id == caller_id)
                .map(|(site, _)| site.clone())
                .expect("the cross-file call should publish an installed site");
            let record = db
                .get_dynamic_field_index()
                .get_installed_site(&site)
                .expect("installed site record");
            assert!(
                record.bindings.iter().any(|binding| binding.owner == {
                    let owner = db
                        .get_dynamic_field_index()
                        .iter_all_field_definitions()
                        .find_map(|(owner, fields)| {
                            fields.contains_key("Siren").then(|| owner.clone())
                        })
                        .expect("Registry should own Siren");
                    owner
                } && binding.field_name == "Siren"),
                "the call should bind Siren: {record:?}"
            );
            assert!(!record.bindings.is_empty());
            let signature_id = record.bindings[0].signature_id;
            let graph = db.reader_graph();
            let reads: Vec<_> = graph
                .derivations_of_file(caller_id)
                .filter(|id| id.kind == crate::db_index::derivation::DerivationKind::CallSiteParam)
                .flat_map(|id| graph.reads_of(id).cloned().collect::<Vec<_>>())
                .collect();
            assert!(
                reads.iter().any(|key| matches!(
                    key,
                    crate::db_index::derivation::FactKey::InstallerSummary(id) if *id == signature_id
                )),
                "call-site params should depend on InstallerSummary({signature_id:?}): {reads:?}"
            );
            site
        };
        let _ = lib_id;

        let edited_source = source.replace("return x + 1", "return x + 2");
        ws.def_file(lib_path, &edited_source);
        assert_eq!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam),
            0,
            "editing an unrelated closure must not replay call-site params"
        );

        let unrelated_installer = edited_source.replace(
            "local function Unrelated(x)\n    return x + 2\nend",
            "local function Unrelated(x)\n    Registry[x.Name] = x\n    return x + 2\nend",
        );
        assert_ne!(unrelated_installer, edited_source);
        ws.def_file(lib_path, &unrelated_installer);
        assert_eq!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam),
            0,
            "an unrelated closure gaining an installer write must not replay other callers"
        );

        let removed = unrelated_installer.replace("    Registry[data.Name] = data\n", "");
        ws.def_file(lib_path, &removed);
        assert_eq!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam),
            1,
            "removing Register's installer write must replay its caller"
        );
        assert!(
            ws.analysis
                .compilation
                .get_db()
                .get_dynamic_field_index()
                .get_installed_site(&installed_site)
                .is_none(),
            "withdrawing the installer contract must withdraw its caller's installed site"
        );

        ws.def_file(lib_path, &unrelated_installer);
        assert_eq!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam),
            1,
            "reinstalling Register's write must replay its caller"
        );
        let restored = ws
            .analysis
            .compilation
            .get_db()
            .get_dynamic_field_index()
            .get_installed_site(&installed_site)
            .expect("the caller should republish its installed site");
        assert!(!restored.bindings.is_empty());
    }

    #[test]
    fn unresolved_and_escaped_installer_keep_the_registry_open() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_registry.lua";
        let escaped = format!(
            "{REGISTRY}\nlocal function Expose(fn)\n    return fn\nend\nExpose(Register)\n"
        );
        let file_id = ws.def_file(path, &escaped);
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            !diagnostics
                .iter()
                .any(|message| message.contains("Missing")),
            "an escaped installer keeps the registry open: {diagnostics:?}"
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "siren_volume"), 10),
            "an escaped installer still keeps the precise installed Siren value"
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "horn_volume"), 20),
            "an escaped installer still keeps the precise installed Horn value"
        );
        let expected_lhs = occurrence_range(&escaped, "Registry[data.Name]", 0);
        assert_eq!(
            installed_binding_definitions(&ws, "Siren"),
            vec![expected_lhs]
        );

        let unknown_key = REGISTRY.replace(
            "Register(Horn)",
            "local Unknown = { Name = GetUnknownName() }\nRegister(Unknown)",
        );
        ws.def_file(path, &unknown_key);
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            !diagnostics
                .iter()
                .any(|message| message.contains("Missing")),
            "an unknown bound key emits open evidence: {diagnostics:?}"
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "siren_volume"), 10),
            "an unknown bound key must not erase a known installed value"
        );
        let db = ws.analysis.compilation.get_db();
        let index = db.get_dynamic_field_index();
        assert!(
            index
                .iter_installed_sites()
                .any(|(_, record)| record.bindings.is_empty() && !record.open_owners.is_empty()),
            "the unknown-key call must publish open owner evidence without speculative bindings"
        );
        let owner = index
            .iter_all_field_definitions()
            .find_map(|(owner, fields)| fields.contains_key("Siren").then(|| owner.clone()))
            .expect("Registry owner");
        assert!(
            index.field_definitions(&owner, "nil").is_empty(),
            "a computed unknown key must not become the string `nil`"
        );
    }

    #[test]
    fn alias_and_shadow_controls_are_scoped_to_the_captured_declaration() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_registry.lua";
        let aliased = REGISTRY.replace("Register(Siren)", "local Alias = Register\nAlias(Siren)");
        let file_id = ws.def_file(path, &aliased);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "siren_volume"), 10),
            "an alias call should still install Siren"
        );

        let shadowed = REGISTRY.replace(
            "Register(Siren)",
            "do\n    local Registry = {}\n    local function Register(data)\n        Registry[data.Name] = data\n    end\n    Register(Siren)\n    local inner = Registry.Siren\nend\nRegister(Siren)",
        );
        ws.def_file(path, &shadowed);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "siren_volume"), 10),
            "the outer registry must still install Siren"
        );
    }

    pub(super) fn occurrence_range(source: &str, needle: &str, nth: usize) -> TextRange {
        let start = source.match_indices(needle).nth(nth).expect("occurrence").0;
        let start = TextSize::new(start as u32);
        TextRange::new(start, start + TextSize::new(needle.len() as u32))
    }

    fn installed_binding_definitions(ws: &VirtualWorkspace, field_name: &str) -> Vec<TextRange> {
        let db = ws.analysis.compilation.get_db();
        let mut definitions = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(_, record)| record.bindings.iter())
            .filter(|binding| binding.field_name == field_name)
            .map(|binding| binding.definition.value)
            .collect::<Vec<_>>();
        definitions.sort_unstable_by_key(|range| (range.start(), range.end()));
        definitions.dedup();
        definitions
    }

    #[test]
    fn stage1_parenthesized_overwritten_callee_publishes_only_closing_installer() {
        let source = r#"local Registry = {}
local function ParenInitial(data)
end
local function ParenFinal(data)
    Registry[data.Name] = data
end
local ParenOverwritten = ParenInitial
ParenOverwritten = ParenFinal;
(ParenOverwritten)({ Name = "ParenOverwritten", Volume = 7 })
local paren_value = Registry.ParenOverwritten.Volume
"#;
        let mut ws = workspace();
        let file_id = ws.def_file("lua/autorun/sh_paren_callee.lua", source);
        let expected = occurrence_range(source, "Registry[data.Name]", 0);
        let definitions = installed_binding_definitions(&ws, "ParenOverwritten");
        assert_eq!(
            definitions,
            vec![expected],
            "the call must publish the closing closure's write, not the initial one"
        );
        assert_eq!(
            installed_binding_definitions(&ws, "ParenInitial"),
            Vec::<TextRange>::new()
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "paren_value"), 7),
            "the installed value should resolve through the selected write"
        );
    }

    #[test]
    fn stage1_ambiguous_declared_member_publishes_both_callable_arms() {
        let source = r#"local Registry = {}
---@class P1Dual
P1Dual = {}
function P1Dual:Install(data)
    Registry[data.Name] = data
end
P1Dual.Install = function(self, data)
    Registry[data.Name] = data
end
P1Dual:Install({ Name = "DualMember", Volume = 15 })
local dual_value = Registry.DualMember.Volume
"#;
        let mut ws = workspace();
        let file_id = ws.def_file("lua/autorun/sh_dual_member.lua", source);
        let declared = occurrence_range(source, "Registry[data.Name]", 0);
        let assigned = occurrence_range(source, "Registry[data.Name]", 1);
        let definitions = installed_binding_definitions(&ws, "DualMember");
        assert_eq!(
            definitions,
            vec![declared, assigned],
            "the ambiguous member call must publish both callable arms"
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "dual_value"), 15),
            "the installed value should resolve"
        );
    }

    #[test]
    fn stage1_ambiguous_member_does_not_broaden_ordinary_parameter_inference() {
        use glua_parser::LuaAstNode;
        let source = r#"local M = {}
function M.Run(ply)
end
function M.Run(ply)
end
local actual = 7
M.Run(actual)
"#;
        let mut ws = workspace();
        let file_id = ws.def_file("lua/autorun/sh_ambiguous_param.lua", source);
        let db = ws.analysis.compilation.get_db();
        let tree = db.get_vfs().get_syntax_tree(&file_id).unwrap();
        let signatures = tree
            .get_chunk_node()
            .descendants::<glua_parser::LuaClosureExpr>()
            .map(|closure| crate::LuaSignatureId::from_closure(file_id, &closure))
            .collect::<Vec<_>>();
        assert_eq!(signatures.len(), 2);
        let index = db.get_call_site_param_index();
        assert!(
            !index.has_param_evidence(&signatures[0], 0),
            "the earlier ambiguous arm must not receive ordinary call-site parameter evidence"
        );
        let inferred = index
            .get_inferred_param(&signatures[1], 0)
            .expect("the later declaration selected by the source path should receive evidence");
        assert!(
            matches!(
                inferred,
                LuaType::IntegerConst(7) | LuaType::DocIntegerConst(7)
            ),
            "selected arm parameter should be 7, got {inferred:?}"
        );
    }

    #[test]
    fn stage1_shadowed_member_path_publishes_each_scoped_call() {
        let source = r#"local Registry = {}
local ShadowTable = {}
function ShadowTable.Write(data)
    Registry[data.Name] = data
end
ShadowTable.Write({ Name = "ShadowOuter", Volume = 26 })
do
    local ShadowTable = {}
    function ShadowTable.Write(data)
        Registry[data.Name] = data
    end
    ShadowTable.Write({ Name = "ShadowInner", Volume = 25 })
end
local outer_value = Registry.ShadowOuter.Volume
local inner_value = Registry.ShadowInner.Volume
"#;
        let mut ws = workspace();
        let file_id = ws.def_file("lua/autorun/sh_shadow_member.lua", source);
        let outer = occurrence_range(source, "Registry[data.Name]", 0);
        let inner = occurrence_range(source, "Registry[data.Name]", 1);
        assert_eq!(
            installed_binding_definitions(&ws, "ShadowOuter"),
            vec![outer],
            "the outer call must use the outer member, not the flat source path hint"
        );
        assert_eq!(
            installed_binding_definitions(&ws, "ShadowInner"),
            vec![inner],
            "the inner call must use the inner member"
        );
        assert!(is_integer_literal(&ws.local_ty(file_id, "outer_value"), 26));
        assert!(is_integer_literal(&ws.local_ty(file_id, "inner_value"), 25));
    }

    #[test]
    fn stage1_included_table_member_literal_key_selects_only_that_member() {
        let inc_source = r#"local Registry = {}
local M = {}
function M:Install(data)
    Registry[data.Name] = data
end
function M:Other(data)
    Registry[data.Name] = data
end
return M
"#;
        let loader_source = r#"P1Shared = {}
P1Shared.Methods = include("p1_inc_lib.lua")
local key = "Install"
local IncludedAlias = P1Shared.Methods[key]
IncludedAlias(P1Shared, { Name = "IncludedAlias", Volume = 22 })
local unknown_key = P1Shared.Key or "Install"
local IncludedUnknown = P1Shared.Methods[unknown_key]
IncludedUnknown(P1Shared, { Name = "IncludedUnknown", Volume = 23 })
"#;
        let mut ws = workspace();
        let inc_id = ws.def_file("lua/autorun/p1_inc_lib.lua", inc_source);
        let loader_id = ws.def_file("lua/autorun/sh_p1_inc_loader.lua", loader_source);
        let install_def = occurrence_range(inc_source, "Registry[data.Name]", 0);
        let other_def = occurrence_range(inc_source, "Registry[data.Name]", 1);

        let alias_defs = installed_binding_definitions(&ws, "IncludedAlias");
        assert_eq!(
            alias_defs,
            vec![install_def],
            "a concrete key must select only the matching returned-table member"
        );
        assert!(
            !alias_defs.contains(&other_def),
            "the sibling returned-table member must not publish for a literal key"
        );
        let unknown_defs = installed_binding_definitions(&ws, "IncludedUnknown");
        assert_eq!(
            unknown_defs,
            vec![install_def, other_def],
            "a dynamic key keeps the conservative union of returned-table members"
        );
        let _ = (inc_id, loader_id);
    }

    fn installer_digest(ws: &VirtualWorkspace, file_id: FileId) -> u64 {
        let db = ws.analysis.compilation.get_db();
        let summaries = db
            .raw_function_summaries::<crate::compilation::analyzer::function_summary::FileFunctionSummaries>(file_id)
            .expect("installer summaries");
        let position = summaries.installer_positions()[0];
        summaries.installer_digest_at(position).expect("digest")
    }

    fn snapshot(
        ws: &mut VirtualWorkspace,
        file_id: FileId,
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
        let types = [
            "siren_volume",
            "horn_volume",
            "siren_shape_kind",
            "horn_shape_power",
        ]
        .into_iter()
        .map(|name| format!("{name}={:?}", ws.local_ty(file_id, name)))
        .collect::<Vec<_>>();
        let mut diagnostics = undefined_fields(ws, file_id);
        diagnostics.sort();
        let definitions = {
            let db = ws.analysis.compilation.get_db();
            let mut entries = db
                .get_dynamic_field_index()
                .iter_all_field_definitions()
                .flat_map(|(owner, fields)| {
                    fields.iter().flat_map(move |(name, defs)| {
                        defs.iter()
                            .map(move |definition| format!("{owner:?} {name} {definition:?}"))
                    })
                })
                .collect::<Vec<_>>();
            entries.sort();
            entries
        };
        (types, diagnostics, definitions)
    }

    #[test]
    fn unresolved_call_creates_no_speculative_fields_and_resolves_later() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_unresolved_installer.lua";
        let unresolved = r#"local Registry = {}
UnknownInstaller(Registry, { Name = "Ghost", Volume = 31 })
local ghost = Registry.Ghost
"#;
        let file_id = ws.def_file(path, unresolved);
        {
            let db = ws.analysis.compilation.get_db();
            let index = db.get_dynamic_field_index();
            assert_eq!(
                index.iter_installed_sites().count(),
                0,
                "an unresolved callee must not publish an installed site"
            );
            assert!(
                index
                    .iter_all_field_definitions()
                    .all(|(_, fields)| !fields.contains_key("Ghost")),
                "an unresolved callee must not create a speculative Ghost field"
            );
        }
        let initial = undefined_fields(&mut ws, file_id);
        assert!(
            initial.iter().any(|message| message.contains("Ghost")),
            "Ghost should remain an undefined field: {initial:?}"
        );

        let resolved = r#"local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
Register({ Name = "Ghost", Volume = 31 })
local ghost = Registry.Ghost.Volume
"#;
        ws.def_file(path, resolved);
        assert!(is_integer_literal(&ws.local_ty(file_id, "ghost"), 31));
        let expected_lhs = occurrence_range(resolved, "Registry[data.Name]", 0);
        assert_eq!(
            installed_binding_definitions(&ws, "Ghost"),
            vec![expected_lhs]
        );
        let installed = undefined_fields(&mut ws, file_id);
        assert!(
            !installed.iter().any(|message| message.contains("Ghost")),
            "resolving the caller installs Ghost: {installed:?}"
        );

        ws.def_file(path, unresolved);
        let withdrawn = undefined_fields(&mut ws, file_id);
        assert!(
            withdrawn.iter().any(|message| message.contains("Ghost")),
            "becoming unresolved again withdraws Ghost: {withdrawn:?}"
        );
        let db = ws.analysis.compilation.get_db();
        assert_eq!(
            db.get_dynamic_field_index().iter_installed_sites().count(),
            0
        );
        assert!(
            db.get_dynamic_field_index()
                .iter_all_field_definitions()
                .all(|(_, fields)| !fields.contains_key("Ghost"))
        );
    }

    #[test]
    fn cross_file_member_installer_appears_and_withdraws_on_delete_and_reopen() {
        let mut ws = workspace();
        let caller_path = "lua/autorun/sh_dynamic_caller.lua";
        let caller_source = r#"M = M or {}
local Data = { Name = "Dyn", Volume = 41 }
M.Dynamic(Data)
"#;
        let caller_id = ws.def_file(caller_path, caller_source);
        {
            let db = ws.analysis.compilation.get_db();
            assert!(
                db.get_dynamic_field_index()
                    .iter_installed_sites()
                    .all(|(site, _)| site.file_id != caller_id),
                "an unresolved member call publishes no site"
            );
        }

        let lib_path = "lua/autorun/sh_dynamic_lib.lua";
        let lib_source = r#"M = M or {}
local Registry = {}
function M.Dynamic(data)
    Registry[data.Name] = data
end
"#;
        let lib_id = ws.def_file(lib_path, lib_source);
        let owner = crate::DynamicFieldOwner::Table(crate::InFiled::new(
            lib_id,
            occurrence_range(lib_source, "{}", 1),
        ));
        let definition = crate::InFiled::new(
            lib_id,
            occurrence_range(lib_source, "Registry[data.Name]", 0),
        );
        {
            let db = ws.analysis.compilation.get_db();
            let index = db.get_dynamic_field_index();
            let (_, record) = index
                .iter_installed_sites()
                .find(|(site, _)| site.file_id == caller_id)
                .expect("the resolved member call should publish a site");
            assert!(
                record.bindings.iter().any(|binding| {
                    binding.owner == owner
                        && binding.field_name == "Dyn"
                        && binding.definition == definition
                }),
                "site should bind Dyn to the member installer write: {record:?}"
            );
        }

        let uri = ws.virtual_url_generator.new_uri(lib_path);
        ws.analysis
            .update_file_by_uri(&uri, None)
            .expect("the member library should be removed");
        {
            let db = ws.analysis.compilation.get_db();
            let index = db.get_dynamic_field_index();
            assert!(
                index
                    .iter_installed_sites()
                    .all(|(site, _)| site.file_id != caller_id),
                "deleting the member library must withdraw the caller's installed site"
            );
            assert!(index.field_definitions(&owner, "Dyn").is_empty());
        }

        let reopened_lib = ws.def_file(lib_path, lib_source);
        assert_ne!(reopened_lib, lib_id);
        let reopened_owner = crate::DynamicFieldOwner::Table(crate::InFiled::new(
            reopened_lib,
            occurrence_range(lib_source, "{}", 1),
        ));
        let db = ws.analysis.compilation.get_db();
        let index = db.get_dynamic_field_index();
        let (_, record) = index
            .iter_installed_sites()
            .find(|(site, _)| site.file_id == caller_id)
            .expect("reopening the member library should republish the site");
        assert!(
            record
                .bindings
                .iter()
                .any(|binding| { binding.owner == reopened_owner && binding.field_name == "Dyn" })
        );
    }

    #[test]
    fn cross_file_installer_body_shift_remaps_binding_without_caller_replay() {
        let mut ws = workspace();
        let lib_path = "lua/autorun/sh_shift_lib.lua";
        let caller_path = "lua/autorun/sh_shift_caller.lua";
        let lib_source = r#"M = M or {}
local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
M.Register = Register
local siren_volume = Registry.Siren.Volume
"#;
        let caller_source = r#"M = M or {}
local Siren = { Name = "Siren", Volume = 10 }
M.Register(Siren)
"#;
        let lib_id = ws.def_file(lib_path, lib_source);
        let caller_id = ws.def_file(caller_path, caller_source);
        assert!(is_integer_literal(&ws.local_ty(lib_id, "siren_volume"), 10));
        let old_definition = crate::InFiled::new(
            lib_id,
            occurrence_range(lib_source, "Registry[data.Name]", 0),
        );

        let shifted_lib = lib_source.replace(
            "local function Register(data)\n",
            "local function Register(data)\n    -- shifted body prefix\n",
        );
        ws.def_file(lib_path, &shifted_lib);
        assert_eq!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam),
            0,
            "shifting an unrelated body line must not replay the cross-file caller"
        );
        let new_definition = crate::InFiled::new(
            lib_id,
            occurrence_range(&shifted_lib, "Registry[data.Name]", 0),
        );
        assert_ne!(new_definition, old_definition);
        {
            let db = ws.analysis.compilation.get_db();
            let index = db.get_dynamic_field_index();
            let (_, record) = index
                .iter_installed_sites()
                .find(|(site, _)| site.file_id == caller_id)
                .expect("the installed site survives the shift");
            assert!(
                record
                    .bindings
                    .iter()
                    .any(|binding| binding.field_name == "Siren"
                        && binding.definition == new_definition),
                "binding definition should be remapped to the shifted write: {record:?}"
            );
        }
        assert!(is_integer_literal(&ws.local_ty(lib_id, "siren_volume"), 10));

        let moved_signature_lib = format!("-- signature prefix\n{shifted_lib}");
        ws.def_file(lib_path, &moved_signature_lib);
        let final_definition = crate::InFiled::new(
            lib_id,
            occurrence_range(&moved_signature_lib, "Registry[data.Name]", 0),
        );
        assert!(
            is_integer_literal(&ws.local_ty(lib_id, "siren_volume"), 10),
            "moving the signature must keep the installed value"
        );
        {
            let db = ws.analysis.compilation.get_db();
            let index = db.get_dynamic_field_index();
            let (_, record) = index
                .iter_installed_sites()
                .find(|(site, _)| site.file_id == caller_id)
                .expect("moving the signature preserves the installed site");
            let binding = record
                .bindings
                .iter()
                .find(|binding| binding.field_name == "Siren")
                .expect("Siren binding");
            assert_eq!(binding.definition, final_definition);
            let summaries = db
                .raw_function_summaries::<crate::compilation::analyzer::function_summary::FileFunctionSummaries>(lib_id)
                .expect("lib summaries");
            assert!(
                summaries
                    .installer_digest_at(binding.signature_id.get_position())
                    .is_some(),
                "binding signature id should name the shifted closure"
            );
        }

        let mut cold = workspace();
        let cold_lib = cold.def_file(lib_path, &moved_signature_lib);
        cold.def_file(caller_path, caller_source);
        assert_eq!(
            ws.local_ty(lib_id, "siren_volume"),
            cold.local_ty(cold_lib, "siren_volume")
        );
        assert_eq!(
            installed_binding_definitions(&ws, "Siren"),
            installed_binding_definitions(&cold, "Siren"),
            "warm remapped definitions should match a cold build"
        );
    }

    #[test]
    fn cold_and_warm_results_match_after_edits() {
        let mut warm = workspace();
        let path = "lua/autorun/sh_parity.lua";
        let file_id = warm.def_file(path, REGISTRY);
        warm.def_file(path, &REGISTRY.replace("Register(Siren)\n", ""));
        warm.def_file(path, REGISTRY);
        warm.def_file(path, &REGISTRY.replace("Volume = 10", "Volume = 99"));
        let final_source = REGISTRY
            .replace("Name = \"Horn\"", "Name = \"Alarm\"")
            .replace(
                "local horn_volume = Registry.Horn.Volume",
                "local horn_volume = Registry.Alarm.Volume",
            )
            .replace("Volume = 10", "Volume = 99");
        warm.def_file(path, &final_source);

        let mut cold = workspace();
        let cold_file = cold.def_file(path, &final_source);
        assert_eq!(file_id, cold_file);
        let warm_snapshot = snapshot(&mut warm, file_id);
        let cold_snapshot = snapshot(&mut cold, file_id);
        assert_eq!(
            warm_snapshot, cold_snapshot,
            "edited workspace should match a cold build"
        );
        assert!(
            warm_snapshot.0[0].contains("99") || warm_snapshot.0[0].contains("Integer"),
            "warm Siren value: {:?}",
            warm_snapshot.0
        );
    }

    #[test]
    fn installer_summary_digest_tracks_semantics_not_positions() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_digest.lua";
        let source = r#"local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
local function Unrelated(x)
    return x + 1
end
local function Expose(fn)
    return fn
end
local Siren = { Name = "Siren", Label = "Other", Volume = 10 }
Register(Siren)
local siren_volume = Registry.Siren.Volume
local missing = Registry.Missing
"#;
        let file_id = ws.def_file(path, source);
        let original = installer_digest(&ws, file_id);

        ws.def_file(path, &source.replace("return x + 1", "return x + 2"));
        assert_eq!(
            installer_digest(&ws, file_id),
            original,
            "unrelated closure body keeps digest"
        );

        let shifted = source.replace(
            "local function Register(data)\n",
            "local function Register(data)\n    -- body prefix\n",
        );
        ws.def_file(path, &shifted);
        assert_eq!(
            installer_digest(&ws, file_id),
            original,
            "position-only body shift keeps semantic digest"
        );
        assert!(is_integer_literal(
            &ws.local_ty(file_id, "siren_volume"),
            10
        ));

        ws.def_file(path, &shifted.replace("data.Name", "data.Label"));
        assert_ne!(
            installer_digest(&ws, file_id),
            original,
            "key source change updates digest"
        );
        let changed = undefined_fields(&mut ws, file_id);
        assert!(
            changed.iter().any(|message| message.contains("Siren")),
            "changing the key field withdraws Siren: {changed:?}"
        );
        assert_eq!(
            installed_binding_definitions(&ws, "Siren"),
            Vec::<TextRange>::new(),
            "the key source change removes the Siren binding"
        );
        assert!(!installed_binding_definitions(&ws, "Other").is_empty());

        let escaped = shifted.replace(
            "local Siren = { Name = \"Siren\", Label = \"Other\", Volume = 10 }",
            "local Siren = { Name = \"Siren\", Label = \"Other\", Volume = 10 }\nExpose(Register)",
        );
        assert_ne!(escaped, shifted, "escape edit should apply");
        ws.def_file(path, &escaped);
        assert_ne!(
            installer_digest(&ws, file_id),
            original,
            "escaping installer updates digest"
        );
        let escaped_diag = undefined_fields(&mut ws, file_id);
        assert!(
            !escaped_diag
                .iter()
                .any(|message| message.contains("Missing")),
            "escaped installer opens the registry: {escaped_diag:?}"
        );
    }

    #[test]
    fn position_only_shift_of_open_installer_summary_does_not_replay_caller() {
        let mut ws = workspace();
        let lib_path = "lua/autorun/sh_shift_lib.lua";
        let caller_path = "lua/autorun/sh_shift_caller.lua";
        let source = r#"M = {}
do
    local offset = {}
    function M.Probe(origin, maxHeight)
        offset[3] = maxHeight or 100
        return offset
    end
end
"#;
        let lib_id = ws.def_file(lib_path, source);
        let caller_id = ws.def_file(
            caller_path,
            r#"local Data = { Name = "Probe" }
local hit = M.Probe(Data, 500)
"#,
        );
        {
            let db = ws.analysis.compilation.get_db();
            let graph = db.reader_graph();
            let reads: Vec<_> = graph
                .derivations_of_file(caller_id)
                .filter(|id| id.kind == crate::db_index::derivation::DerivationKind::CallSiteParam)
                .flat_map(|id| graph.reads_of(id).cloned().collect::<Vec<_>>())
                .collect();
            assert!(
                reads.iter().any(|key| matches!(
                    key,
                    crate::db_index::derivation::FactKey::InstallerSummary(_)
                )),
                "the caller must read the callee's installer summary key: {reads:?}"
            );
        }
        let original = installer_digest(&ws, lib_id);
        let shifted = format!("-- position-only shift\n{source}");
        ws.def_file(lib_path, &shifted);
        let shifted_digest = installer_digest(&ws, lib_id);
        {
            let db = ws.analysis.compilation.get_db();
            let summaries = db
                .raw_function_summaries::<crate::compilation::analyzer::function_summary::FileFunctionSummaries>(lib_id)
                .expect("installer summaries");
            let position = summaries.installer_positions()[0];
            let key = crate::db_index::derivation::FactKey::InstallerSummary(
                crate::LuaSignatureId::new(lib_id, position),
            );
            let edits = crate::db_index::derivation::EditMaps::new([(
                lib_id,
                crate::PositionMap::new(source, &shifted),
            )]);
            let before = crate::db_index::derivation::fingerprint_before_edits(&edits, || {
                db.fact_fingerprint(&key)
            });
            assert_eq!(
                before, original,
                "the shifted summary must fingerprint as it did before the shift"
            );
        }
        assert_eq!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam),
            0,
            "a position-only shift must not replay the caller"
        );
        let changed = shifted.replace(
            "offset[3] = maxHeight or 100",
            "offset[4] = maxHeight or 100",
        );
        assert_ne!(changed, shifted, "semantic edit should apply");
        ws.def_file(lib_path, &changed);
        assert_ne!(
            installer_digest(&ws, lib_id),
            shifted_digest,
            "a semantic change must move the summary digest"
        );
        assert!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam)
                >= 1,
            "a semantic change to the summary must wake its caller"
        );
    }

    #[test]
    fn unrelated_closure_becoming_installer_in_installer_only_file_does_not_replay_caller() {
        let mut ws = workspace();
        let lib_path = "lua/autorun/sh_proj_only_lib.lua";
        let caller_path = "lua/autorun/sh_proj_only_caller.lua";
        let source = r#"M = {}
local Registry = {}
local function Run(data)
    return data
end
local function Other(data)
    return data
end
M.Run = Run
M.Other = Other
"#;
        ws.def_file(lib_path, source);
        let caller_id = ws.def_file(
            caller_path,
            r#"local Data = { Name = "Run", Volume = 7 }
local result = M.Run(Data)
"#,
        );
        {
            let db = ws.analysis.compilation.get_db();
            let graph = db.reader_graph();
            let reads: Vec<_> = graph
                .derivations_of_file(caller_id)
                .filter(|id| id.kind == crate::db_index::derivation::DerivationKind::CallSiteParam)
                .flat_map(|id| graph.reads_of(id).cloned().collect::<Vec<_>>())
                .collect();
            assert!(
                reads.iter().any(|key| matches!(
                    key,
                    crate::db_index::derivation::FactKey::InstallerSummary(_)
                )),
                "a call to a closure without an installer summary must read the negative summary key: {reads:?}"
            );
        }

        let other_installer = source.replace(
            "local function Other(data)\n    return data\nend",
            "local function Other(data)\n    Registry[data.Name] = data\n    return data\nend",
        );
        ws.def_file(lib_path, &other_installer);
        assert_eq!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam),
            0,
            "an unrelated installer closure must not wake a caller of another closure in an installer-only file"
        );

        let run_installer = other_installer.replace(
            "local function Run(data)\n    return data\nend",
            "local function Run(data)\n    Registry[data.Name] = data\n    return data\nend",
        );
        ws.def_file(lib_path, &run_installer);
        assert!(
            ws.analysis
                .compilation
                .last_stats()
                .evaluations(crate::db_index::derivation::DerivationKind::CallSiteParam)
                >= 1,
            "making the called closure an installer must wake its caller"
        );
        let run_lhs = occurrence_range(&run_installer, "Registry[data.Name]", 0);
        assert_eq!(
            installed_binding_definitions(&ws, "Run"),
            vec![run_lhs],
            "the called closure's own LHS is the binding definition"
        );
    }

    #[test]
    fn installer_representation_changes_update_open_diagnostics_and_residual() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_representation.lua";
        let source = REGISTRY;
        let file_id = ws.def_file(path, source);
        let closed = undefined_fields(&mut ws, file_id);
        assert!(
            closed.iter().any(|message| message.contains("Missing")),
            "closed registry reports Missing: {closed:?}"
        );

        let escaped = format!(
            "{REGISTRY}\nlocal function Expose(fn)\n    return fn\nend\nExpose(Register)\n"
        );
        ws.def_file(path, &escaped);
        let open = undefined_fields(&mut ws, file_id);
        assert!(
            !open.iter().any(|message| message.contains("Missing")),
            "escaping the installer must open the registry: {open:?}"
        );
        assert!(is_integer_literal(
            &ws.local_ty(file_id, "siren_volume"),
            10
        ));
        assert!(is_integer_literal(&ws.local_ty(file_id, "horn_volume"), 20));

        ws.def_file(path, source);
        let closed_again = undefined_fields(&mut ws, file_id);
        assert!(
            closed_again
                .iter()
                .any(|message| message.contains("Missing")),
            "closing the installer again must restore Missing: {closed_again:?}"
        );
        assert!(is_integer_literal(
            &ws.local_ty(file_id, "siren_volume"),
            10
        ));
    }

    #[test]
    fn installer_key_uses_the_reaching_table_field_write() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_reassigned_registry_key.lua",
            r#"
local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
local data = { Name = "Old", Volume = 17 }
data.Name = "New"
Register(data)
data.Name = "Later"
local value = Registry.New.Volume
local missing_old = Registry.Old
local missing_later = Registry.Later

local other = { Name = "Initial", Volume = 23 }
Register(other)
other.Name = "After"
local original = Registry.Initial.Volume
"#,
        );
        assert!(is_integer_literal(&ws.local_ty(file, "value"), 17));
        assert!(is_integer_literal(&ws.local_ty(file, "original"), 23));
        let diagnostics = undefined_fields(&mut ws, file);
        for absent in ["Old", "Later"] {
            assert!(
                diagnostics.iter().any(|message| message.contains(absent)),
                "{absent} was not registered: {diagnostics:?}"
            );
        }
    }

    #[test]
    fn installer_writes_to_alternative_receivers_are_optional() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_receiver_alternatives.lua",
            r#"
local function Put(t, k, v)
    t[k] = v
end
local A, B, C = {}, {}, {}
---@type boolean
local flag = GetConVar("some_setting"):GetBool()
local target = flag and A or B
Put(target, "X", 17)
Put(C, "X", 23)
local a = A.X
local b = B.X
local c = C.X
"#,
        );
        for name in ["a", "b"] {
            let typ = ws.local_ty(file, name);
            assert!(type_contains_integer_literal(&typ, 17), "{name}: {typ:?}");
            assert!(
                typ.is_nullable(),
                "{name} may not receive the write: {typ:?}"
            );
        }
        assert!(is_integer_literal(&ws.local_ty(file, "c"), 23));
    }

    #[test]
    fn installed_fields_respect_file_scope_when_dynamic_fields_not_global() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.gmod.dynamic_fields_global = false;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let lib_source = r#"M = M or {}
local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
M.Register = Register
M.Registry = Registry
"#;
        let lib_id = ws.def_file("lua/autorun/sh_scope_lib.lua", lib_source);
        let caller_id = ws.def_file(
            "lua/autorun/sh_scope_caller.lua",
            r#"local Data = { Name = "Siren", Volume = 10 }
M.Register(Data)
local in_caller = M.Registry.Siren.Volume
"#,
        );
        let other_id = ws.def_file(
            "lua/autorun/sh_scope_other.lua",
            "local in_other = M.Registry.Siren.Volume\n",
        );

        assert!(
            is_integer_literal(&ws.local_ty(caller_id, "in_caller"), 10),
            "the file owning the call site should see its installed field"
        );
        let other_type = ws.local_ty(other_id, "in_other");
        assert!(
            !is_integer_literal(&other_type, 10),
            "a file without the call site must not see the installed field: {other_type:?}"
        );

        let prefix_type = LuaType::TableConst(crate::InFiled::new(
            lib_id,
            occurrence_range(lib_source, "{}", 1),
        ));
        let names_for = |file_id| {
            let semantic_model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("semantic model");
            let mut names = semantic_model
                .get_member_infos(&prefix_type)
                .expect("member infos")
                .into_iter()
                .filter_map(|member| member.key.get_name().map(str::to_string))
                .collect::<Vec<_>>();
            names.sort();
            names
        };
        assert!(
            names_for(caller_id).contains(&"Siren".to_string()),
            "the call-site file should list the installed field"
        );
        assert!(
            !names_for(lib_id).contains(&"Siren".to_string()),
            "the definition file must not list the caller's installed field"
        );
        assert!(
            !names_for(other_id).contains(&"Siren".to_string()),
            "another file must not list the installed field when dynamic_fields_global=false"
        );
    }

    #[test]
    fn installed_sites_follow_file_move() {
        let mut ws = workspace();
        let old_path = "lua/autorun/sh_move_registry.lua";
        let new_path = "lua/autorun/sh_moved_registry.lua";
        let file_id = ws.def_file(old_path, REGISTRY);
        assert!(is_integer_literal(
            &ws.local_ty(file_id, "siren_volume"),
            10
        ));

        ws.analysis.apply_file_system_changes(vec![
            (ws.virtual_url_generator.new_uri(old_path), None),
            (
                ws.virtual_url_generator.new_uri(new_path),
                Some(REGISTRY.to_string()),
            ),
        ]);
        let moved_id = ws
            .analysis
            .get_file_id(&ws.virtual_url_generator.new_uri(new_path))
            .expect("the moved file keeps an id");
        assert_eq!(moved_id, file_id);
        assert!(is_integer_literal(
            &ws.local_ty(moved_id, "siren_volume"),
            10
        ));
        assert_eq!(
            installed_binding_definitions(&ws, "Siren"),
            vec![occurrence_range(REGISTRY, "Registry[data.Name]", 0)],
            "moving the file keeps its installed binding and definition"
        );
    }

    #[test]
    fn captured_table_without_an_installer_effect_does_not_open_wildcards() {
        let mut ws = workspace();
        let source = r#"local META = {}
META.__index = META
function META:Use()
    return self.PART
end
local function Build()
    return setmetatable({ PART = {} }, META)
end
local built = Build()
local missing = META.Part
"#;
        let file_id = ws.def_file("lua/autorun/sh_no_effect_capture.lua", source);
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics.iter().any(|message| message.contains("Part")),
            "a closure that only passes a captured table to setmetatable must not open its fields: {diagnostics:?}"
        );
        let db = ws.analysis.compilation.get_db();
        let index = db.get_dynamic_field_index();
        assert_eq!(
            index.iter_installed_sites().count(),
            0,
            "no closure without an installer effect should publish an installed site"
        );
        let meta_owner = crate::DynamicFieldOwner::Table(crate::InFiled::new(
            file_id,
            occurrence_range(source, "{}", 0),
        ));
        assert!(
            !index.has_wildcard_definitions(&meta_owner),
            "a captured table without a write must not gain open wildcard evidence"
        );
    }

    #[test]
    fn read_before_call_does_not_see_the_later_installed_value() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
local before = Registry.Siren.Volume
Register({ Name = "Siren", Volume = 10 })
local after = Registry.Siren.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_order.lua", source);
        assert!(is_integer_literal(&ws.local_ty(file_id, "after"), 10));
        let before = ws.local_ty(file_id, "before");
        assert!(
            !is_integer_literal(&before, 10),
            "a read before the call must not see the later installed value: {before:?}"
        );
    }

    fn assert_member_edit_matches_cold(
        initial_lib: &str,
        edited_lib: &str,
        caller_source: &str,
        expected_initial_definitions: usize,
        expected_edited_definitions: usize,
    ) {
        let lib_path = "lua/autorun/sh_member_edit_lib.lua";
        let caller_path = "lua/autorun/sh_member_edit_caller.lua";
        let mut warm = workspace();
        warm.def_file(lib_path, initial_lib);
        let caller_id = warm.def_file(caller_path, caller_source);
        assert_eq!(
            installed_binding_definitions(&warm, "Siren").len(),
            expected_initial_definitions,
            "initial installer should publish before the edit"
        );

        warm.def_file(lib_path, edited_lib);
        let warm_definitions = installed_binding_definitions(&warm, "Siren");
        let warm_type = warm.humanize_type(warm.local_ty(caller_id, "siren"));
        let warm_diagnostics = undefined_fields(&mut warm, caller_id);

        let mut cold = workspace();
        cold.def_file(lib_path, edited_lib);
        let cold_caller = cold.def_file(caller_path, caller_source);
        let cold_definitions = installed_binding_definitions(&cold, "Siren");
        let cold_type = cold.humanize_type(cold.local_ty(cold_caller, "siren"));
        let cold_diagnostics = undefined_fields(&mut cold, cold_caller);

        assert_eq!(
            warm_definitions, cold_definitions,
            "edited member declaration must match a cold build"
        );
        assert_eq!(warm_definitions.len(), expected_edited_definitions);
        assert_eq!(warm_type, cold_type, "edited caller read must match cold");
        assert_eq!(warm_diagnostics, cold_diagnostics);
    }

    #[test]
    fn installer_member_identity_and_declaration_form_edits_match_cold() {
        let caller = r#"M.Install({ Name = "Siren", Volume = 10 })
local siren = M.Read()
"#;
        let rename_initial = r#"local Registry = {}
M = {}
function M.Install(data)
    Registry[data.Name] = data
end
function M.Read()
    return Registry.Siren.Volume
end
"#;
        assert_member_edit_matches_cold(
            rename_initial,
            &rename_initial.replace("function M.Install", "function M.Changed"),
            caller,
            1,
            0,
        );

        let owner_initial = r#"local Registry = {}
M = {}
N = {}
function M.Install(data)
    Registry[data.Name] = data
end
function M.Read()
    return Registry.Siren.Volume
end
"#;
        assert_member_edit_matches_cold(
            owner_initial,
            &owner_initial.replace("function M.Install", "function N.Install"),
            caller,
            1,
            0,
        );

        let form_initial = r#"local Registry = {}
M = {}
function M.Install(data)
    Registry[data.Name] = data
end
function M.Read()
    return Registry.Siren.Volume
end
"#;
        assert_member_edit_matches_cold(
            form_initial,
            &form_initial.replace("function M.Install", "function M:Install"),
            caller,
            1,
            0,
        );

        let negative_initial = r#"local Registry = {}
function Install(data)
    Registry[data.Name] = data
end
M = {}
M.Install = Install
function M.Read()
    return Registry.Siren.Volume
end
"#;
        let negative_edited = r#"local Registry = {}
function M.Install(data)
    Registry[data.Name] = data
end
function M.Install(data)
    Registry[data.Name] = data
end
M = {}
function M.Read()
    return Registry.Siren.Volume
end
"#;
        assert_member_edit_matches_cold(&negative_initial, negative_edited, caller, 1, 2);
    }

    #[test]
    fn parameter_receiver_and_bare_setter_separate_key_and_value_sources() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Register(Target, key, value)
    Target[key] = value
end
Register(Registry, "Siren", { Name = "Siren", Volume = 10 })
Register(Registry, "Horn", { Name = "Horn", Volume = 20 })
local siren = Registry.Siren.Volume
local horn = Registry.Horn.Volume
local missing = Registry.Missing
"#;
        let file_id = ws.def_file("lua/autorun/sh_parameter_setter.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "siren"), 10),
            "parameter receiver and bare key/value should install Siren: {:?}",
            ws.local_ty(file_id, "siren")
        );
        assert!(is_integer_literal(&ws.local_ty(file_id, "horn"), 20));
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert_eq!(
            diagnostics.len(),
            1,
            "only Missing should be undefined: {diagnostics:?}"
        );
    }

    #[test]
    fn implicit_self_colon_and_dot_receiver_forms_publish_bindings() {
        let mut ws = workspace();
        let source = r#"local M = {}
function M:Register(data)
    self[data.Name] = data
end
M:Register({ Name = "ColonSiren", Volume = 10 })
M.Register(M, { Name = "DotHorn", Volume = 20 })
local colon_value = M.ColonSiren.Volume
local dot_value = M.DotHorn.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_self_receiver.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "colon_value"), 10),
            "colon call self receiver should install: {:?}",
            ws.local_ty(file_id, "colon_value")
        );
        assert!(is_integer_literal(&ws.local_ty(file_id, "dot_value"), 20));
    }

    #[test]
    fn captured_table_alias_receiver_installs_on_the_base_table() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local Alias = Registry
local function Register(data)
    Alias[data.Name] = data
end
Register({ Name = "Siren", Volume = 10 })
local value = Registry.Siren.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_alias_receiver.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "value"), 10),
            "alias table receiver should bind the base table: {:?}",
            ws.local_ty(file_id, "value")
        );
    }

    #[test]
    fn path_receiver_installs_on_global_path_table() {
        let mut ws = workspace();
        let source = r#"Photon2 = Photon2 or {}
Photon2.Library = {}
local function Add(data)
    Photon2.Library[data.Name] = data
end
Add({ Name = "Commands", Folder = "commands", Volume = 10 })
local folder = Photon2.Library.Commands.Folder
"#;
        let file_id = ws.def_file("lua/autorun/sh_path_receiver.lua", source);
        let folder_type = ws.local_ty(file_id, "folder");
        assert!(
            is_string_literal(&folder_type, "commands"),
            "path receiver should install Commands on Photon2.Library: {folder_type:?}"
        );
    }

    #[test]
    fn recursive_concat_key_with_setmetatable_alias_matches_library_register() {
        let mut ws = workspace();
        let source = r#"Photon2 = Photon2 or {}
local meta = {}
function meta.New(properties)
    local result = setmetatable(properties, { __index = meta })
    Photon2["Register" .. result.Singular] = result
    return result
end
meta.New({ Name = "Sirens", Folder = "sirens", Singular = "Siren", Volume = 10 })
local registered = Photon2.RegisterSiren.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_library_register.lua", source);
        let registered_type = ws.local_ty(file_id, "registered");
        assert!(
            is_integer_literal(&registered_type, 10),
            "Register..Singular concat key should bind Siren value: {registered_type:?}"
        );
    }

    #[test]
    fn multiple_effects_in_one_installer_publish_each_key() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Register(data)
    Registry[data.Name] = data
    Registry[data.Name .. "Meta"] = data
end
Register({ Name = "Siren", Volume = 10 })
local direct = Registry.Siren.Volume
local meta = Registry.SirenMeta.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_multi_effect.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "direct"), 10),
            "first effect should install Siren: {:?}",
            ws.local_ty(file_id, "direct")
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "meta"), 10),
            "second concat effect should install SirenMeta: {:?}",
            ws.local_ty(file_id, "meta")
        );
    }

    #[test]
    fn reassigned_local_target_uses_reaching_installer_values() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function InstallA(data)
    Registry[data.Name] = data
end
local function InstallB(data)
    Registry[data.Name] = data
end
local Install = InstallA
Install({ Name = "Siren", Volume = 10 })
Install = InstallB
Install({ Name = "Horn", Volume = 20 })
local siren = Registry.Siren.Volume
local horn = Registry.Horn.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_reassigned_installer.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "siren"), 10),
            "first call should use InstallA binding: {:?}",
            ws.local_ty(file_id, "siren")
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "horn"), 20),
            "second call should use InstallB binding: {:?}",
            ws.local_ty(file_id, "horn")
        );
    }

    #[test]
    fn local_forwarding_wrapper_publishes_inner_definition_value_and_withdraws() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_forward_wrapper.lua";
        let source = r#"local Registry = {}
local function Install(Target, data)
    Target[data.Name] = data
end
local function Wrap(Target, data)
    Install(Target, data)
end
Wrap(Registry, { Name = "WrappedSiren", Volume = 10 })
local value = Registry.WrappedSiren.Volume
"#;
        let file_id = ws.def_file(path, source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "value"), 10),
            "wrapper should install through the inner installer: {:?}",
            ws.local_ty(file_id, "value")
        );
        let expected_definition = occurrence_range(source, "Target[data.Name]", 0);
        assert_eq!(
            installed_binding_definitions(&ws, "WrappedSiren"),
            vec![expected_definition],
            "wrapper binding definition should point at the inner write"
        );
        let forwarding_range = occurrence_range(source, "Install(Target, data)", 1);
        let db = ws.analysis.compilation.get_db();
        let forwarding = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(_, record)| record.bindings.iter())
            .filter(|binding| binding.field_name == "WrappedSiren")
            .flat_map(|binding| binding.forwarding.iter().map(|site| site.value))
            .collect::<Vec<_>>();
        assert!(
            forwarding.contains(&forwarding_range),
            "binding should record the forwarding call identity: {forwarding:?}"
        );

        let removed_call = source.replace(
            "Wrap(Registry, { Name = \"WrappedSiren\", Volume = 10 })\n",
            "",
        );
        ws.def_file(path, &removed_call);
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics
                .iter()
                .any(|message| message.contains("WrappedSiren")),
            "removing wrapper call should withdraw the key: {diagnostics:?}"
        );

        ws.def_file(path, source);
        assert!(is_integer_literal(&ws.local_ty(file_id, "value"), 10));
    }

    #[test]
    fn chained_wrappers_resolve_and_recursive_wrappers_terminate() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Install(data)
    Registry[data.Name] = data
end
local function WrapA(data)
    Install(data)
end
local function WrapB(data)
    WrapA(data)
end
WrapB({ Name = "Chained", Volume = 12 })
local value = Registry.Chained.Volume
local function LoopA(data)
    LoopB(data)
end
local function LoopB(data)
    LoopA(data)
end
LoopA({ Name = "NeverInstalled", Volume = 13 })
"#;
        let file_id = ws.def_file("lua/autorun/sh_chained_wrapper.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "value"), 12),
            "chained wrappers should install through both layers: {:?}",
            ws.local_ty(file_id, "value")
        );
        assert!(installed_binding_definitions(&ws, "NeverInstalled").is_empty());
    }

    #[test]
    fn escaped_forwarding_wrapper_stays_open_but_keeps_exact_value() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Install(data)
    Registry[data.Name] = data
end
local function Wrap(data)
    Install(data)
end
local function Expose(fn)
    return fn
end
Expose(Wrap)
Wrap({ Name = "Siren", Volume = 10 })
local value = Registry.Siren.Volume
local missing = Registry.Missing
"#;
        let file_id = ws.def_file("lua/autorun/sh_escaped_wrapper.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "value"), 10),
            "escaped wrapper still keeps precise value: {:?}",
            ws.local_ty(file_id, "value")
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            !diagnostics
                .iter()
                .any(|message| message.contains("Missing")),
            "escaped wrapper should keep registry open: {diagnostics:?}"
        );
    }

    #[test]
    fn escaped_fixed_setter_keeps_named_body_fallback_without_duplicate_filing() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_escaped_fixed_setter.lua";
        let with_calls = r#"local Registry = {}
local function SetValue(value)
    Registry.Value = value
end
local function Expose(fn)
    return fn
end
SetValue("known")
SetValue(GetUnknown())
Expose(SetValue)
local value = Registry.Value
local listed = Registry.Missing
"#;
        let file_id = ws.def_file(path, with_calls);
        let lhs = occurrence_range(with_calls, "Registry.Value", 0);
        let table_range = occurrence_range(with_calls, "{}", 0);
        let owner = ws
            .analysis
            .compilation
            .get_db()
            .get_dynamic_field_index()
            .iter_all_field_definitions()
            .find_map(|(owner, fields)| fields.contains_key("Value").then(|| owner.clone()))
            .expect("escaped fixed setter should file the named field");
        let key_lhs = TextRange::new(lhs.start() + TextSize::of("Registry."), lhs.end());
        let definitions = ws
            .analysis
            .compilation
            .get_db()
            .get_dynamic_field_index()
            .field_definitions(&owner, "Value");
        assert_eq!(
            definitions,
            &[
                crate::InFiled::new(file_id, lhs),
                crate::InFiled::new(file_id, key_lhs),
            ],
            "the write should keep one installed definition and one legacy body definition"
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            !diagnostics
                .iter()
                .any(|message| message.contains("Missing")),
            "escaped setter should keep the registry open: {diagnostics:?}"
        );
        let prefix_type = LuaType::TableConst(crate::InFiled::new(file_id, table_range));
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let names = semantic_model
            .get_member_infos(&prefix_type)
            .expect("member infos")
            .into_iter()
            .filter_map(|member| member.key.get_name().map(str::to_string))
            .collect::<Vec<_>>();
        assert!(
            names.iter().filter(|name| *name == "Value").count() == 1,
            "Value should be listed once: {names:?}"
        );

        let escaped_only = r#"local Registry = {}
local function SetValue(value)
    Registry.Value = value
end
local function Expose(fn)
    return fn
end
Expose(SetValue)
local value = Registry.Value
"#;
        ws.def_file(path, escaped_only);
        let definitions = ws
            .analysis
            .compilation
            .get_db()
            .get_dynamic_field_index()
            .field_definitions(&owner, "Value");
        assert_eq!(
            definitions,
            &[crate::InFiled::new(file_id, key_lhs)],
            "escape without a visible call must keep the named body fallback once"
        );
        let names = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model")
            .get_member_infos(&prefix_type)
            .expect("member infos")
            .into_iter()
            .filter_map(|member| member.key.get_name().map(str::to_string))
            .collect::<Vec<_>>();
        assert!(
            names.iter().any(|name| name == "Value"),
            "escaped setter should still list its body field: {names:?}"
        );
        assert!(
            !ws.local_ty(file_id, "value").is_nil(),
            "escaped setter body field should resolve a value: {:?}",
            ws.local_ty(file_id, "value")
        );

        let escaped_known = r#"local Registry = {}
local function SetValue(value)
    Registry.Value = value
end
local function Expose(fn)
    return fn
end
SetValue("known")
Expose(SetValue)
local known_value = Registry.Value
"#;
        ws.def_file(path, escaped_known);
        assert!(
            is_string_literal(&ws.local_ty(file_id, "known_value"), "known"),
            "escaped fixed setter should preserve its exact visible registration: {:?}",
            ws.local_ty(file_id, "known_value")
        );
    }

    #[test]
    fn nested_closure_capture_installs_through_outer_call() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Make(data)
    local function Inner(entry)
        Registry[entry.Name] = entry
    end
    Inner(data)
end
Make({ Name = "Nested", Volume = 10 })
local value = Registry.Nested.Volume
local missing = Registry.Missing
"#;
        let file_id = ws.def_file("lua/autorun/sh_nested_capture.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "value"), 10),
            "nested closure installer called through outer function should install: {:?}",
            ws.local_ty(file_id, "value")
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics
                .iter()
                .any(|message| message.contains("Missing")),
            "closed nested installer should still report Missing: {diagnostics:?}"
        );
    }

    #[test]
    fn parameter_receiver_follows_actual_argument_not_definition_table() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local Other = {}
local function Register(Target, data)
    Target[data.Name] = data
end
Register(Other, { Name = "Siren", Volume = 10 })
local on_other = Other.Siren.Volume
local on_registry = Registry.Siren.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_param_actual.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "on_other"), 10),
            "parameter receiver should install on the actual Other table: {:?}",
            ws.local_ty(file_id, "on_other")
        );
        assert!(
            !is_integer_literal(&ws.local_ty(file_id, "on_registry"), 10),
            "the unrelated Registry table must not receive Siren: {:?}",
            ws.local_ty(file_id, "on_registry")
        );
    }

    #[test]
    fn a_table_passed_to_a_function_has_the_fields_it_writes_there() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_registry.lua";
        let source = r#"Registry = { List = {} }
function Registry.Add(id, data)
    data.id = id
    data.count = 7
    Registry.List[id] = data
end
Registry.Add("gun", { damage = 5 })
local plain = { damage = 6 }
Registry.Add("bat", plain)
"#;
        ws.def_file(path, source);
        let reads = ws.def_file(
            "lua/autorun/sh_reads.lua",
            r#"
local id = Registry.List.gun.id
local count = Registry.List.gun.count
local damage = Registry.List.bat.damage
local bat = Registry.List.bat.id
local missing = Registry.List.gun.missing
"#,
        );
        assert!(is_string_literal(&ws.local_ty(reads, "id"), "gun"));
        assert!(is_integer_literal(&ws.local_ty(reads, "count"), 7));
        assert!(is_integer_literal(&ws.local_ty(reads, "damage"), 6));
        assert!(is_string_literal(&ws.local_ty(reads, "bat"), "bat"));
        assert_eq!(
            undefined_fields(&mut ws, reads),
            ["Undefined field `missing`. "]
        );

        ws.def_file(path, &source.replace("    data.id = id\n", ""));
        assert_eq!(undefined_fields(&mut ws, reads).len(), 3);

        ws.def_file(path, source);
        assert_eq!(undefined_fields(&mut ws, reads).len(), 1);
    }

    #[test]
    fn a_stored_table_has_what_is_written_through_its_slot_and_its_methods() {
        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/sh_registry.lua",
            r#"Registry = { List = {} }
function Registry.Add(id, data)
    Registry.List[id] = data
    Registry.List[id].id = id
    function data:Go() return 7 end
end
Registry.Add("gun", { damage = 5 })
"#,
        );
        let reads = ws.def_file(
            "lua/autorun/sh_reads.lua",
            "local id = Registry.List.gun.id\nlocal went = Registry.List.gun:Go()\n",
        );
        assert!(is_string_literal(&ws.local_ty(reads, "id"), "gun"));
        assert!(is_integer_literal(&ws.local_ty(reads, "went"), 7));
    }

    #[test]
    fn a_named_write_reaches_the_table_beside_a_forwarded_computed_one() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_forward.lua",
            r#"local T = {}
local function Put(t, k, v) t[k] = v end
local function Mark(t, v) t.marked = v end
local function Middle(t, k, v)
    Put(t, "fixed", v)
    Mark(t, v)
    t[k] = v
end
local function Outer(k, v) Middle(T, k, v) end
Outer("other", 17)
local fixed = T.fixed
local marked = T.marked
Data = {}
Mark(Data, 17)
local global = Data.marked
"#,
        );
        for name in ["fixed", "marked", "global"] {
            let typ = ws.local_ty(file, name);
            assert!(type_contains_integer_literal(&typ, 17), "{name}: {typ:?}");
        }
    }

    #[test]
    fn a_table_that_may_not_be_stored_has_nothing_written_through_the_slot() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_registry.lua",
            r#"local List = {}
local function Skip(id, data, replace)
    if replace then List[id] = data end
    List[id].id = id
end
local function Replace(id, data, replace)
    if replace then
        List[id] = data
        List[id].id = id
    end
end
local skipped = { damage = 5 }
Skip("skipped", skipped, false)
local replaced = { damage = 5 }
Replace("replaced", replaced, true)
local none = skipped.id
local id = replaced.id
"#,
        );
        let id = ws.local_ty(file, "id");
        assert_eq!(ws.humanize_type(id), "\"replaced\"?");
        assert_eq!(undefined_fields(&mut ws, file), ["Undefined field `id`. "]);
    }

    #[test]
    fn a_table_replaced_in_its_slot_has_nothing_written_through_the_slot() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_registry.lua",
            r#"local List = {}
local function Lookup() return "x" end
local function Mark(t) t.marked = 7 end
local function Reset(id) List[id] = {} end
local function Put(t, k, v) t[k] = v end
local function Before(id, a, b)
    List[id] = a
    Mark(List[id])
    List[id] = b
end
local function Named(id, data)
    List[id] = data
    List["x"] = {}
    List[id].marked = 7
end
local function Computed(id, data)
    List[id] = data
    List[Lookup()] = {}
    List[id].marked = 7
end
local function Called(id, data)
    List[id] = data
    Reset(id)
    List[id].marked = 7
end
local function Kept(id, data)
    List[id] = data
    List.last = id
    List.latest = data
    List.count = List.count + 1
    Put(List, "total", 1)
    List[id].marked = 7
end
local first, second, named, computed, called, kept = {}, {}, {}, {}, {}, {}
Before("x", first, second)
Named("x", named)
Computed("x", computed)
Called("x", called)
Kept("y", kept)
local on_first = first.marked
local on_kept = kept.marked
local on_second = second.marked
local on_named = named.marked
local on_computed = computed.marked
local on_called = called.marked
"#,
        );
        for name in ["on_first", "on_kept"] {
            assert_ne!(ws.local_ty(file, name), LuaType::Nil, "{name}");
        }
        for name in ["on_second", "on_named", "on_computed", "on_called"] {
            assert_eq!(ws.local_ty(file, name), LuaType::Nil, "{name}");
        }
    }

    #[test]
    fn a_field_an_object_sets_itself_gains_no_nil_from_a_function_it_is_passed_to() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_own_field.lua",
            r#"local meta = {}
meta.__index = meta
local function make(n)
    return setmetatable({ count = n }, meta)
end
function meta:reset() self.count = 1 end
local function bump(self, n)
    if n then self.count = self.count + n end
end
function meta:add(n) bump(self, n) end
function meta:read()
    local count = self.count
    return count
end
local one = make(0)
one:add(3)
"#,
        );
        assert_eq!(ws.local_ty(file, "count"), LuaType::Integer);
    }

    #[test]
    fn a_fixed_field_written_on_a_class_parameter_stays_with_its_body() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_class_param.lua",
            r#"---@class Thing
local thing = {}
---@param target Thing
local function Mark(target)
    target.marked = 5
end
local function Forward(target)
    Mark(target)
end
Forward(thing)
---@param other Thing
local function Read(other)
    local marked = other.marked
end
"#,
        );
        assert!(type_contains_integer_literal(
            &ws.local_ty(file, "marked"),
            5
        ));
        assert!(undefined_fields(&mut ws, file).is_empty());
    }

    #[test]
    fn an_annotated_member_keeps_its_type_when_a_function_writes_it() {
        let mut ws = workspace();
        let library = ws.virtual_url_generator.new_uri("lib/vehicle.lua");
        ws.analysis.add_library_workspace(
            crate::uri_to_file_path(&library)
                .unwrap()
                .parent()
                .unwrap()
                .into(),
        );
        ws.analysis.update_file_by_uri(
            &library,
            Some("---@meta\n---@class Engine\nlocal Engine = {}\n---@return string\nfunction Engine:Name() end\n".into()),
        );
        let file = ws.def_file(
            "lua/autorun/sh_annotated.lua",
            r#"
                ---@class Vehicle
                ---@field speed integer
                ---@field run fun(gear: integer): string
                function Set(t, k, v) t[k] = v end

                ---@param vehicle Vehicle
                ---@param engine Engine
                function Change(vehicle, engine)
                    Set(engine, "Name", function() return 1 end)
                    Name = engine:Name()
                    Set(vehicle, "speed", "fast")
                    Set(vehicle, "run", function() return 1 end)
                    Set(vehicle, "colour", "red")
                end

                ---@type Vehicle
                local vehicle = { speed = 1 }
                Set(vehicle, "speed", "fast")
                local speed = vehicle.speed
                local run = vehicle.run(1)

                local options = {
                    ---@type integer
                    size = 1,
                }
                Set(options, "size", "large")
                local size = options.size

                ---@type Vehicle
                local other
                local other_speed = other.speed
                local colour = other.colour
            "#,
        );
        let types = ["speed", "run", "size", "other_speed", "colour"].map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        let name = ws.expr_ty("Name");
        assert_eq!(ws.humanize_type(name), "string");
        assert_eq!(
            types,
            ["integer", "string", "integer", "integer", "\"red\"?"]
        );
    }

    #[test]
    fn an_inherited_annotation_keeps_its_type_when_a_function_writes_it() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_inherited.lua",
            r#"
                ---@class Vehicle
                ---@field speed integer
                ---@class Car: Vehicle
                ---@class Taxi: Car
                ---@class Van: Vehicle
                function Set(t, k, v) t[k] = v end

                ---@type Car
                local car
                Set(car, "speed", "fast")
                Set(car, "colour", "red")
                local speed = car.speed
                local colour = car.colour

                ---@type Taxi
                local taxi
                local taxi_speed = taxi.speed

                ---@type Van
                local van
                van.speed = "slow"
                local van_speed = van.speed
            "#,
        );
        let types = ["speed", "colour", "taxi_speed", "van_speed"].map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        assert_eq!(types, ["integer", "\"red\"", "integer", "\"slow\""]);
    }

    #[test]
    fn a_local_function_reads_the_declared_types_of_the_locals_passed_to_it() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_declared.lua",
            r#"
                ---@class Vehicle
                ---@field speed integer
                local function paint(target) target.colour = 5 end
                ---@type Vehicle
                local vehicle = { speed = 1 }
                paint(vehicle)
                local colour = vehicle.colour

                local function wash(ent) local washed = ent end
                ---@type Vehicle
                local other
                other = vehicle
                wash(other)

                local function count(index) local counted = index end
                for i = 1, 3 do count(i) end
            "#,
        );
        assert!(type_contains_integer_literal(
            &ws.local_ty(file, "colour"),
            5
        ));
        assert_eq!(ws.local_ty(file, "counted"), LuaType::Integer);
        let washed = ws.local_ty(file, "washed");
        assert_eq!(ws.humanize_type(washed), "Vehicle");
        assert!(undefined_fields(&mut ws, file).is_empty());
    }

    #[test]
    fn parameter_receiver_call_edit_removes_and_reverts_value() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_param_edit.lua";
        let source = r#"local Registry = {}
local function Register(Target, data)
    Target[data.Name] = data
end
Register(Registry, { Name = "Siren", Volume = 10 })
local value = Registry.Siren.Volume
"#;
        let file_id = ws.def_file(path, source);
        assert!(is_integer_literal(&ws.local_ty(file_id, "value"), 10));
        ws.def_file(
            path,
            &source.replace(
                "Register(Registry, { Name = \"Siren\", Volume = 10 })\n",
                "",
            ),
        );
        assert!(
            !is_integer_literal(&ws.local_ty(file_id, "value"), 10),
            "removing the call should withdraw the installed value: {:?}",
            ws.local_ty(file_id, "value")
        );
        ws.def_file(path, source);
        assert!(is_integer_literal(&ws.local_ty(file_id, "value"), 10));
    }

    #[test]
    fn same_call_reassigned_target_edit_replaces_its_key_like_cold() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_target_change.lua";
        let initial = r#"local Registry = {}
local function A(data)
    Registry["A" .. data.Name] = data
end
local function B(data)
    Registry["B" .. data.Name] = data
end
local Install = A
Install({ Name = "Key", Volume = 10 })
local a_value = Registry.AKey.Volume
local b_value = Registry.BKey.Volume
"#;
        let edited = initial.replace("local Install = A", "local Install = B");
        let file_id = ws.def_file(path, initial);
        assert!(is_integer_literal(&ws.local_ty(file_id, "a_value"), 10));
        assert!(!is_integer_literal(&ws.local_ty(file_id, "b_value"), 10));

        ws.def_file(path, &edited);
        let a_type = ws.local_ty(file_id, "a_value");
        let b_type = ws.local_ty(file_id, "b_value");
        assert!(
            !is_integer_literal(&a_type, 10),
            "editing the target should withdraw A's key: {a_type:?}"
        );
        assert!(
            is_integer_literal(&b_type, 10),
            "editing the target should publish B's key: {b_type:?}"
        );

        let mut cold = workspace();
        let cold_id = cold.def_file(path, &edited);
        assert_eq!(
            format!("{:?}", cold.local_ty(cold_id, "a_value")),
            format!("{a_type:?}")
        );
        assert_eq!(
            format!("{:?}", cold.local_ty(cold_id, "b_value")),
            format!("{b_type:?}")
        );
    }

    #[test]
    fn multiple_sites_same_key_union_and_single_removal_keeps_other() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_same_key_sites.lua";
        let source = r#"local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
Register({ Name = "Shared", Volume = 10 })
Register({ Name = "Shared", Volume = 20 })
local value = Registry.Shared.Volume
"#;
        let file_id = ws.def_file(path, source);
        let typ = ws.local_ty(file_id, "value");
        assert!(
            type_contains_integer_literal(&typ, 10) && type_contains_integer_literal(&typ, 20),
            "same key from two sites should union values: {typ:?}"
        );
        ws.def_file(
            path,
            &source.replace("Register({ Name = \"Shared\", Volume = 10 })\n", ""),
        );
        let remaining = ws.local_ty(file_id, "value");
        assert!(
            is_integer_literal(&remaining, 20),
            "removing one site should keep the other key value: {remaining:?}"
        );
    }

    #[test]
    fn dynamic_key_union_read_joins_installed_values() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Register(data)
    Registry[data.Name] = data
end
Register({ Name = "Siren", Volume = 10 })
Register({ Name = "Horn", Volume = 20 })
---@type "Siren"|"Horn"
local key = "Siren"
local entry = Registry[key]
local volume = entry.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_dynamic_key_union.lua", source);
        let volume_type = ws.local_ty(file_id, "volume");
        assert!(
            type_contains_integer_literal(&volume_type, 10)
                && type_contains_integer_literal(&volume_type, 20),
            "dynamic string-union key should join both installed values: {volume_type:?}"
        );
    }

    #[test]
    fn conditional_effect_keeps_possible_nil_value() {
        let mut ws = workspace();
        let source = r#"local Registry = {}
local function Register(data, enabled)
    if enabled then
        Registry[data.Name] = data
    end
end
Register({ Name = "Maybe", Volume = 10 }, flag)
local value = Registry.Maybe
local volume = Registry.Maybe.Volume
"#;
        let file_id = ws.def_file("lua/autorun/sh_conditional_effect.lua", source);
        let value_type = ws.local_ty(file_id, "value");
        assert!(
            value_type.is_nullable(),
            "conditional registration should keep nil possibility: {value_type:?}"
        );
        let volume_type = ws.local_ty(file_id, "volume");
        assert!(
            type_contains_integer_literal(&volume_type, 10),
            "conditional registration should still resolve its value: {volume_type:?}"
        );
    }
    #[test]
    fn review_122_conditional_calls_keep_installed_entries_optional() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_review122_conditional.lua",
            r#"
            local Registry = {}
            local function Put(key, value)
                Registry[key] = value
            end
            local function ForwardWithReturn(key, value, skip)
                if skip then return end
                Put(key, value)
            end
            local function ForwardWithGuard(key, value, enabled)
                local ignored = enabled and Put(key, value)
            end
            ForwardWithReturn("Early", { Value = 1 }, unknown_flag)
            ForwardWithGuard("Guard", { Value = 2 }, unknown_flag)
            local ignored = unknown_flag and Put("Direct", { Value = 3 })
            Put("Certain", { Value = 4 })
            local early = Registry.Early
            local guard = Registry.Guard
            local short = Registry.Direct
            local certain = Registry.Certain
            if unknown_flag then return end
            Put("Chunk", { Value = 5 })
            "#,
        );
        for label in ["early", "guard", "short"] {
            let typ = ws.local_ty(file, label);
            assert!(typ.is_nullable(), "{label}: {typ:?}");
        }
        let control = ws.local_ty(file, "certain");
        assert!(!control.is_nullable(), "{control:?}");
        let db = ws.analysis.compilation.get_db();
        let i = db.get_dynamic_field_index();
        let syntax = db.get_vfs().get_syntax_tree(&file).unwrap();
        let chunk_call = syntax
            .get_red_root()
            .descendants()
            .filter_map(glua_parser::LuaCallExpr::cast)
            .find(|call| call.get_text().contains("Put(\"Chunk\""))
            .unwrap();
        let site = crate::InFiled::new(file, chunk_call.get_range());
        let record = i.get_installed_site(&site).expect("chunk call recorded");
        assert!(
            record
                .bindings
                .iter()
                .any(|binding| binding.field_name == "Chunk" && binding.conditional)
        );
    }

    #[test]
    fn review_122_rebound_key_is_not_substituted_with_the_original_argument() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_review122_rebind.lua",
            r#"
            local Registry = {}
            local function Register(key, value)
                key = "actual"
                Registry[key] = value
            end
            Register("requested", 12)
            local requested = Registry.requested
            "#,
        );
        let ty = ws.local_ty(file, "requested");
        assert!(!type_contains_integer_literal(&ty, 12), "{ty:?}");
    }

    #[test]
    fn review_round4_122_mutated_projection_does_not_install_stale_key() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_register_normalized.lua",
            r#"
            local Registry = {}
            local function Register(data)
                data.Name = "Normalized"
                Registry[data.Name] = data
            end
            local function RegisterStable(data)
                data.Other = true
                Registry[data.Name] = data
            end
            Register({ Name = "Unnormalized", Tag = 17 })
            RegisterStable({ Name = "Stable", Tag = 23 })
            local stale = Registry.Unnormalized
            local stable = Registry.Stable.Tag
            "#,
        );
        assert!(is_integer_literal(&ws.local_ty(file, "stable"), 23));
        let stale = installed_binding_definitions(&ws, "Unnormalized");
        assert!(
            stale.is_empty(),
            "original name was never installed: {stale:?}"
        );
    }

    #[test]
    fn review_round4_122_forwarder_does_not_reuse_reassigned_callee() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_register_reassigned.lua",
            r#"
            local Registry = {}
            local function Install(data)
                Registry[data.Name] = data
            end
            local function Wrap(data)
                Install(data)
            end
            local function InstallStable(data)
                Registry[data.Name] = data
            end
            local Stable = InstallStable
            local function WrapStable(data)
                Stable(data)
            end
            Install = function(data) end
            Wrap({ Name = "Ghost", Tag = 17 })
            WrapStable({ Name = "Stable", Tag = 23 })
            local ghost = Registry.Ghost
            local stable = Registry.Stable.Tag
            "#,
        );
        assert!(is_integer_literal(&ws.local_ty(file, "stable"), 23));
        let ghost = installed_binding_definitions(&ws, "Ghost");
        assert!(
            ghost.is_empty(),
            "replacement never installs Ghost: {ghost:?}"
        );
    }

    #[test]
    fn review_round4_122_installer_allocations_do_not_share_named_fields() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_registry_pair.lua",
            r#"
            local Registry = {}
            local function Prepare(name)
                Registry[name] = { Kind = "state" }
                Registry[name .. "Meta"] = { Kind = "metadata" }
            end
            Prepare("Siren")
            Prepare("Horn")
            local state = Registry.Siren
            local meta = Registry.SirenMeta
            local state_kind = state.Kind
            local meta_kind = meta.Kind
            state.Extra = 17
            local on_state = state.Extra
            local on_meta = meta.Extra
            local on_other_call = Registry.Horn.Extra
            local function PrepareSingle(name)
                Registry[name] = { Kind = "single" }
                Registry[name .. "Label"] = "label"
            end
            PrepareSingle("Direct")
            local direct = Registry.Direct
            direct.Other = 23
            local single_write = direct.Other
            "#,
        );
        assert!(is_string_literal(&ws.local_ty(file, "state_kind"), "state"));
        assert!(is_string_literal(
            &ws.local_ty(file, "meta_kind"),
            "metadata"
        ));
        let on_meta = ws.local_ty(file, "on_meta");
        assert!(
            !type_contains_integer_literal(&on_meta, 17),
            "a write on state must not appear on its separate metadata table: {on_meta:?}"
        );
        let on_other = ws.local_ty(file, "on_other_call");
        assert!(
            !type_contains_integer_literal(&on_other, 17),
            "a write on one call must not appear on another: {on_other:?}"
        );
        assert!(is_integer_literal(&ws.local_ty(file, "single_write"), 23));
        assert!(undefined_fields(&mut ws, file).is_empty());
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::InjectField);
        let diagnostics = ws
            .analysis
            .diagnose_file(file, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            !diagnostics.iter().any(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::InjectField.get_name().to_string(),
                    ))
            }),
            "ordinary writes to these mutable shapes are allowed: {diagnostics:?}"
        );
    }

    #[test]
    fn review_122_mixed_key_union_retains_absent_alternative() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_review122_mixed_keys.lua",
            r#"
            local Slots = {}
            local function Put(key, value)
                Slots[key] = value
            end
            Put(1, { Value = 10 })
            ---@type 1|true
            local key
            local maybe = Slots[key]
            Put(true, { Value = 20 })
            local both = Slots[key]
            local numbered = Slots[1].Value
            "#,
        );
        let maybe = ws.local_ty(file, "maybe");
        assert!(maybe.is_nullable(), "{maybe:?}");
        let both = ws.local_ty(file, "both");
        assert!(!both.is_nullable(), "{both:?}");
        let numbered = ws.local_ty(file, "numbered");
        assert!(type_contains_integer_literal(&numbered, 10), "{numbered:?}");
    }

    #[test]
    fn review_122_type_guard_can_exclude_installed_field_alternatives() {
        let mut ws = workspace();
        ws.def_gmod_type_predicates();
        let file = ws.def_file(
            "lua/autorun/sh_review122_guard.lua",
            r#"
            local Registry = { Value = 10 }
            local function Put(key, value)
                Registry[key] = value
            end
            if unknown_flag then Put("Value", "text") end
            local unguarded = Registry.Value
            if isnumber(Registry.Value) then
                local number_only = Registry.Value
            end
            "#,
        );
        let unguarded = ws.humanize_type(ws.local_ty(file, "unguarded"));
        assert!(
            unguarded.contains("text") || unguarded.contains("string"),
            "{unguarded}"
        );
        let guarded = ws.humanize_type(ws.local_ty(file, "number_only"));
        assert!(
            !guarded.contains("text") && !guarded.contains("string"),
            "{guarded}"
        );
        assert!(
            guarded.contains("10") || guarded.contains("number") || guarded.contains("integer"),
            "{guarded}"
        );
    }
    #[test]
    fn review_122_projected_installer_value_respects_the_call_realm() {
        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/sh_review122_projection.lua",
            r#"
            ReviewData = {}
            ReviewRegistry = {}
            function ReviewRegister(key, payload)
                ReviewRegistry[key] = payload.Value
            end
            "#,
        );
        ws.def_file(
            "lua/autorun/client/review122_projection.lua",
            "ReviewData.Value = \"client\"",
        );
        let file = ws.def_file(
            "lua/autorun/server/review122_projection.lua",
            r#"
            ReviewData.Value = 42
            ReviewRegister("Server", ReviewData)
            local value = ReviewRegistry.Server
            "#,
        );
        let value = ws.local_ty(file, "value");
        assert!(type_contains_integer_literal(&value, 42), "{value:?}");
        assert!(!ws.humanize_type(value).contains("client"));
    }
}

#[cfg(test)]
mod test_i2a {
    use super::test::{is_integer_literal, is_string_literal, undefined_fields, workspace};
    use crate::LuaType;

    fn type_is_nil(typ: &LuaType) -> bool {
        match typ {
            LuaType::Nil => true,
            LuaType::Union(union) => union.types().all(type_is_nil),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .all(|(inner, _)| type_is_nil(inner)),
            _ => false,
        }
    }

    #[test]
    fn integer_and_boolean_keys_bind_and_read_distinctly_from_strings() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_numeric_keys.lua",
            r#"
                local Slots = {}
                local function Put(key, value)
                    Slots[key] = value
                end
                Put(1, "one")
                Put(true, { Label = "yes" })
                Put(false, "no")
                local one = Slots[1]
                local yes = Slots[true].Label
                local no = Slots[false]
                local string_one = Slots["1"]
                local missing = Slots[2]
            "#,
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "one"), "one"),
            "Slots[1] should read the installed integer-key value: {:?}",
            ws.local_ty(file_id, "one")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "yes"), "yes"),
            "Slots[true].Label should read the installed shape: {:?}",
            ws.local_ty(file_id, "yes")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "no"), "no"),
            "Slots[false] should read the installed boolean-key value: {:?}",
            ws.local_ty(file_id, "no")
        );
        assert!(
            !is_string_literal(&ws.local_ty(file_id, "string_one"), "one"),
            "string key \"1\" must stay distinct from integer key 1"
        );
    }

    #[test]
    fn sentinel_string_keys_coexist_with_integer_and_boolean_keys_in_reads_and_listing() {
        let mut ws = workspace();
        let source = r#"local Slots = {}
local function Put(key, value)
    Slots[key] = value
end
Put("\1i:1", { Label = "sentinel-int" })
Put("\1b:1", "sentinel-bool")
Put(1, "int-one")
Put(true, "bool-true")
Slots["\1i:2"] = { Label = "legacy-sentinel" }
local sentinel_int = Slots["\1i:1"].Label
local sentinel_bool = Slots["\1b:1"]
local int_one = Slots[1]
local bool_true = Slots[true]
local legacy_sentinel = Slots["\1i:2"].Label
"#;
        let file_id = ws.def_file("lua/autorun/sh_sentinel_keys.lua", source);
        assert!(
            is_string_literal(&ws.local_ty(file_id, "sentinel_int"), "sentinel-int"),
            "sentinel string key should keep its real string identity: {:?}",
            ws.local_ty(file_id, "sentinel_int")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "sentinel_bool"), "sentinel-bool"),
            "boolean-looking sentinel string key should keep its string identity: {:?}",
            ws.local_ty(file_id, "sentinel_bool")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "int_one"), "int-one"),
            "integer key 1 must stay distinct from sentinel string key: {:?}",
            ws.local_ty(file_id, "int_one")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "bool_true"), "bool-true"),
            "boolean key true must stay distinct from sentinel string key: {:?}",
            ws.local_ty(file_id, "bool_true")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "legacy_sentinel"), "legacy-sentinel"),
            "legacy raw sentinel string field should still resolve: {:?}",
            ws.local_ty(file_id, "legacy_sentinel")
        );

        let table_range = super::test::occurrence_range(source, "{}", 0);
        let prefix_type = LuaType::TableConst(crate::InFiled::new(file_id, table_range));
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let mut names = semantic_model
            .get_member_infos(&prefix_type)
            .expect("member infos")
            .into_iter()
            .filter_map(|member| member.key.get_name().map(str::to_string))
            .collect::<Vec<_>>();
        names.sort();
        assert_eq!(
            names.iter().filter(|name| *name == "\u{1}i:1").count(),
            1,
            "sentinel string key should be listed once: {names:?}"
        );
        assert_eq!(
            names.iter().filter(|name| *name == "\u{1}b:1").count(),
            1,
            "boolean-looking sentinel string key should be listed once: {names:?}"
        );
        assert!(
            names.iter().any(|name| name == "\u{1}i:2"),
            "legacy raw sentinel key should be listed: {names:?}"
        );
        let keyed = semantic_model
            .get_member_info_with_key(
                &prefix_type,
                crate::LuaMemberKey::name(smol_str::SmolStr::new("\u{1}i:1")),
                false,
            )
            .expect("keyed sentinel lookup");
        assert_eq!(keyed.len(), 1, "sentinel keyed lookup should be unique");
    }

    #[test]
    fn default_or_key_and_omitted_rhs_match_installer_defaults() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_defaults.lua",
            r#"
                local function install(tbl, name, prefix, val)
                    local key = (prefix or "Get") .. name
                    tbl[key] = val
                end
                T_INSTALL = {}
                install(T_INSTALL, "Health", nil, function() return 100 end)
                install(T_INSTALL, "Armor", "Fetch")
                local hp = T_INSTALL.GetHealth()
                local armor = T_INSTALL.FetchArmor
                local missing = T_INSTALL.GetArmor
            "#,
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "hp"), 100),
            "default prefix Get should install GetHealth closure returning 100: {:?}",
            ws.local_ty(file_id, "hp")
        );
        assert!(
            type_is_nil(&ws.local_ty(file_id, "armor")),
            "omitted value should install a known nil: {:?}",
            ws.local_ty(file_id, "armor")
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert_eq!(
            diagnostics.len(),
            1,
            "only GetArmor is missing: {diagnostics:?}"
        );
        assert!(diagnostics[0].contains("GetArmor"), "got: {diagnostics:?}");
    }

    #[test]
    fn or_default_only_accepts_nil_and_false() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_or_truthy.lua",
            r#"
                local Slots = {}
                local function Put(key, value)
                    Slots[key or "Fallback"] = value
                end
                Put(false, 1)
                Put(nil, 2)
                Put(0, 3)
                Put("", 4)
                local fallback = Slots["Fallback"]
                local zero = Slots[0]
                local empty = Slots[""]
                local string_zero = Slots["0"]
            "#,
        );
        let fallback = ws.local_ty(file_id, "fallback");
        assert!(
            super::test::type_contains_integer_literal(&fallback, 1)
                && super::test::type_contains_integer_literal(&fallback, 2),
            "nil/false default should union 1 and 2: {fallback:?}"
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "zero"), 3),
            "0 is truthy for or defaults: {:?}",
            ws.local_ty(file_id, "zero")
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "empty"), 4),
            "empty string is truthy for or defaults: {:?}",
            ws.local_ty(file_id, "empty")
        );
        assert!(
            !is_integer_literal(&ws.local_ty(file_id, "string_zero"), 3),
            "integer 0 key must stay distinct from string \"0\""
        );
    }

    #[test]
    fn concat_and_tostring_conversions_and_nil_key_invalidity() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_conversion.lua",
            r#"
                local Registry = {}
                local Other = {}
                local function Register(key, value)
                    Registry["Str_" .. key] = value
                    Other[tostring(key)] = value
                end
                Register(5, "five")
                Register(true, "yes")
                Register(nil, "nil-key")
                local str_five = Registry.Str_5
                local str_true = Registry.Str_true
                local five = Other["5"]
                local yes = Other["true"]
                local nil_text = Other["nil"]
                local raw_nil = Registry["nil"]
            "#,
        );
        assert!(is_string_literal(&ws.local_ty(file_id, "str_five"), "five"));
        assert!(
            !is_string_literal(&ws.local_ty(file_id, "str_true"), "yes"),
            "concat with boolean errors at runtime instead of creating Str_true"
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "five"), "five"),
            "tostring(5) should produce string key \"5\": {:?}",
            ws.local_ty(file_id, "five")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "yes"), "yes"),
            "tostring(true) should produce string key \"true\": {:?}",
            ws.local_ty(file_id, "yes")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "nil_text"), "nil-key"),
            "explicit tostring(nil) should produce string key \"nil\": {:?}",
            ws.local_ty(file_id, "nil_text")
        );
        assert!(
            !is_string_literal(&ws.local_ty(file_id, "raw_nil"), "nil-key"),
            "raw nil key is invalid, not the string \"nil\""
        );
    }

    #[test]
    fn nil_only_installed_value_is_known_but_omitted_from_completion() {
        let mut ws = workspace();
        let source = r#"
            local Registry = {}
            local function Add(key, value)
                Registry[key] = value
            end
            Add("Empty", nil)
            Add("Full", 10)
            local empty = Registry.Empty
            local full = Registry.Full
            local missing = Registry.Missing
        "#;
        let file_id = ws.def_file("lua/autorun/sh_nil_completion.lua", source);
        let empty_type = ws.local_ty(file_id, "empty");
        assert!(type_is_nil(&empty_type), "empty type: {empty_type:?}");
        assert!(is_integer_literal(&ws.local_ty(file_id, "full"), 10));
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert_eq!(
            diagnostics.len(),
            1,
            "only Missing is undefined: {diagnostics:?}"
        );
        assert!(diagnostics[0].contains("Missing"), "got: {diagnostics:?}");

        let table_range = super::test::occurrence_range(source, "{}", 0);
        let prefix_type = LuaType::TableConst(crate::InFiled::new(file_id, table_range));
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let names = semantic_model
            .get_member_infos(&prefix_type)
            .expect("member infos")
            .into_iter()
            .filter_map(|member| member.key.get_name().map(str::to_string))
            .collect::<Vec<_>>();
        assert!(names.contains(&"Full".to_string()), "names: {names:?}");
        assert!(
            !names.contains(&"Empty".to_string()),
            "nil-only installed value must be omitted from completion: {names:?}"
        );
    }

    #[test]
    fn duplicate_table_literal_fields_last_write_wins() {
        let mut ws = workspace();
        let source = r#"
            local Registry = {}
            local function Add(data)
                Registry[data.Name] = data
            end
            Add({ Name = "First", Name = "Second", Value = 7 })
            local data = { Name = "Third", Name = "Fourth", Value = 8 }
            Add(data)
            local second = Registry.Second
            local fourth = Registry.Fourth
            local first = Registry.First
            local third = Registry.Third
        "#;
        let file_id = ws.def_file("lua/autorun/sh_duplicate_fields.lua", source);
        let second = ws.local_ty(file_id, "second");
        let fourth = ws.local_ty(file_id, "fourth");
        assert!(
            matches!(second, LuaType::TableConst(_) | LuaType::Instance(_)),
            "Second key should be installed: {second:?}"
        );
        assert!(
            matches!(fourth, LuaType::TableConst(_) | LuaType::Instance(_)),
            "Fourth key should be installed: {fourth:?}"
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics.iter().any(|message| message.contains("First")),
            "superseded first Name key should be missing: {diagnostics:?}"
        );
        assert!(
            diagnostics.iter().any(|message| message.contains("Third")),
            "superseded third Name key should be missing: {diagnostics:?}"
        );
    }
}

#[cfg(test)]
mod test_i2a_more {
    use super::test::{
        is_integer_literal, is_string_literal, type_contains_integer_literal, undefined_fields,
        workspace,
    };
    use crate::{DiagnosticCode, FileId, LuaType, VirtualWorkspace};
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    fn type_is_nil(typ: &LuaType) -> bool {
        match typ {
            LuaType::Nil => true,
            LuaType::Union(union) => union.types().all(type_is_nil),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .all(|(inner, _)| type_is_nil(inner)),
            _ => false,
        }
    }

    #[test]
    fn expanded_tail_slot_is_unknown_while_absent_slot_is_nil() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_tail_slots.lua",
            r#"
                local Registry = {}
                local function Put(key, filler, first, second)
                    Registry[key] = second
                end
                local function provide()
                    return 10, 42
                end
                Put("Definite", 0, 1)
                Put("Expanded", 0, provide())
                local definite = Registry.Definite
                local expanded = Registry.Expanded
            "#,
        );
        let definite = ws.local_ty(file_id, "definite");
        assert!(
            type_is_nil(&definite),
            "a definitely absent tail slot is nil: {definite:?}"
        );
        let expanded = ws.local_ty(file_id, "expanded");
        assert!(
            !type_is_nil(&expanded),
            "an expanded tail slot must not be treated as definitely nil: {expanded:?}"
        );
        assert!(
            !is_integer_literal(&expanded, 10) && !is_integer_literal(&expanded, 42),
            "expanded tail slot is unknown, not a guessed return value: {expanded:?}"
        );
    }

    #[test]
    fn review_round5_122_mutated_rhs_field_does_not_use_stale_input() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_registry_rhs_mutation.lua",
            r#"
                local Registry = {}
                local function Register(data)
                    local source = data
                    source.Value = nil
                    Registry[data.Name] = data.Value
                end
                local function Stable(data)
                    data.Other = true
                    Registry[data.Name] = data.Value
                end
                Register({Name = "Cleared", Value = 17})
                Stable({Name = "Stable", Value = 23})
                local cleared = Registry.Cleared
                local stable = Registry.Stable
            "#,
        );
        let stable = ws.local_ty(file, "stable");
        assert!(is_integer_literal(&stable, 23), "{stable:?}");
        let cleared = ws.local_ty(file, "cleared");
        assert!(
            !type_contains_integer_literal(&cleared, 17),
            "the installer cleared the field before reading it: {cleared:?}"
        );
    }

    #[test]
    fn review_round5_122_forwarded_mutated_rhs_field_does_not_use_stale_input() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_registry_forwarded_rhs_mutation.lua",
            r#"
                local Registry = {}
                local function Install(data)
                    Registry[data.Name] = data.Value
                end
                local function ClearThenInstall(data)
                    data.Value = nil
                    Install(data)
                end
                local function InstallStable(data)
                    data.Other = true
                    Install(data)
                end
                ClearThenInstall({Name = "Cleared", Value = 17})
                InstallStable({Name = "Stable", Value = 23})
                local cleared = Registry.Cleared
                local stable = Registry.Stable
            "#,
        );
        let stable = ws.local_ty(file, "stable");
        assert!(is_integer_literal(&stable, 23), "{stable:?}");
        let cleared = ws.local_ty(file, "cleared");
        assert!(
            !type_contains_integer_literal(&cleared, 17),
            "the forwarder cleared the field before calling Install: {cleared:?}"
        );
    }

    #[test]
    fn review_round5_122_forwarded_expanded_slot_is_not_definitely_nil() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_registry_forwarded_tail_slots.lua",
            r#"
                local Registry = {}
                local function Put(key, filler, first, second)
                    Registry[key] = second
                end
                local function Provide()
                    return 10, 42
                end
                local function WrapExpanded(key)
                    Put(key, 0, Provide())
                end
                local function WrapScalar(key)
                    Put(key, 0, (Provide()))
                end
                local function WrapKnown(key, value)
                    Put(key, 0, 1, value)
                end
                WrapExpanded("Expanded")
                WrapScalar("Definite")
                WrapKnown("Known", 23)
                local definite = Registry.Definite
                local known = Registry.Known
                local expanded = Registry.Expanded
            "#,
        );
        let definite = ws.local_ty(file, "definite");
        assert!(
            type_is_nil(&definite),
            "parenthesized call is scalar: {definite:?}"
        );
        let known = ws.local_ty(file, "known");
        assert!(is_integer_literal(&known, 23), "{known:?}");
        let expanded = ws.local_ty(file, "expanded");
        assert!(
            !type_is_nil(&expanded),
            "an expanded slot must not be treated as definitely nil: {expanded:?}"
        );
    }

    #[test]
    fn correlated_union_arm_binds_matching_key_and_value_fields() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_correlated_alias.lua",
            r#"
                local Registry = {}
                local function Register(data)
                    Registry[data.Name] = data.Value
                end
                local first = { Name = "First", Value = 1 }
                local second = { Name = "Second", Value = 2 }
                local choice = math.random() > 0.5 and first or second
                Register(choice)
                local first_value = Registry.First
                local second_value = Registry.Second
            "#,
        );
        let first_value = ws.local_ty(file_id, "first_value");
        let second_value = ws.local_ty(file_id, "second_value");
        assert!(
            first_value.is_nullable()
                && type_contains_integer_literal(&first_value, 1)
                && !type_contains_integer_literal(&first_value, 2),
            "First should keep its own Value and may not be installed: {first_value:?}"
        );
        assert!(
            second_value.is_nullable()
                && type_contains_integer_literal(&second_value, 2)
                && !type_contains_integer_literal(&second_value, 1),
            "Second should keep its own Value and may not be installed: {second_value:?}"
        );
    }

    #[test]
    fn same_parameter_key_and_value_keeps_key_scalar() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_same_param.lua",
            r#"
                local Registry = {}
                local function Add(key)
                    Registry[key] = key
                end
                Add("Alpha")
                local choice = math.random() > 0.5 and "Beta" or "Gamma"
                Add(choice)
                local alpha = Registry.Alpha
                local beta = Registry.Beta
                local gamma = Registry.Gamma
            "#,
        );
        assert!(is_string_literal(&ws.local_ty(file_id, "alpha"), "Alpha"));
        assert!(
            matches!(&ws.local_ty(file_id, "beta"),
                LuaType::Union(union) if union.types().any(|typ| is_string_literal(typ, "Beta"))
                    && union.types().any(LuaType::is_nil)),
            "Beta value should be its own key or absent: {:?}",
            ws.local_ty(file_id, "beta")
        );
        assert!(
            matches!(&ws.local_ty(file_id, "gamma"),
                LuaType::Union(union) if union.types().any(|typ| is_string_literal(typ, "Gamma"))
                    && union.types().any(LuaType::is_nil)),
            "Gamma value should be its own key or absent: {:?}",
            ws.local_ty(file_id, "gamma")
        );
    }

    #[test]
    fn review122_installs_on_a_reassigned_receiver_not_its_original_table() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_reassigned_receiver.lua",
            r#"
            local function Register(target, key, value)
                target[key] = value
            end
            local target = {}
            local original = target
            target = {}
            Register(target, "Current", 17)
            local original_value = original.Current
            local replacement_value = target.Current
        "#,
        );
        let original = ws.local_ty(file_id, "original_value");
        let replacement = ws.local_ty(file_id, "replacement_value");
        assert!(
            !type_contains_integer_literal(&original, 17),
            "{original:?}"
        );
        assert!(is_integer_literal(&replacement, 17), "{replacement:?}");
    }

    #[test]
    fn review122_a_shared_call_keeps_each_provider_in_its_own_realm() {
        let mut ws = workspace();
        ws.def_file("lua/autorun/sh_realm_roots.lua", "Modes = { Values = {} }");
        ws.def_file(
            "lua/autorun/client/cl_installer.lua",
            r#"
            function Modes.Install(client, server)
                Modes.Values.Client = client
            end
        "#,
        );
        ws.def_file(
            "lua/autorun/server/sv_installer.lua",
            r#"
            function Modes.Install(client, server)
                Modes.Values.Server = server
            end
        "#,
        );
        ws.def_file("lua/autorun/sh_call.lua", "Modes.Install(11, 12)");
        let client = ws.def_file(
            "lua/autorun/client/cl_reads.lua",
            r#"
            local matched = Modes.Values.Client
            local foreign = Modes.Values.Server
        "#,
        );
        let server = ws.def_file(
            "lua/autorun/server/sv_reads.lua",
            r#"
            local matched = Modes.Values.Server
            local foreign = Modes.Values.Client
        "#,
        );
        let c = ws.local_ty(client, "matched");
        let s = ws.local_ty(server, "matched");
        assert!(type_contains_integer_literal(&c, 11), "{c:?}");
        assert!(type_contains_integer_literal(&s, 12), "{s:?}");
        assert!(!type_contains_integer_literal(
            &ws.local_ty(client, "foreign"),
            12
        ));
        assert!(!type_contains_integer_literal(
            &ws.local_ty(server, "foreign"),
            11
        ));
    }

    #[test]
    fn anonymous_closure_values_from_call_and_installer_body_resolve() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_closure_values.lua",
            r#"
                local Registry = {}
                local function Add(key, value)
                    Registry[key] = value
                end
                Add("Greet", function() return "hello" end)
                local greet = Registry.Greet()

                local function Provide()
                    Registry.Answer = function() return 77 end
                end
                Provide()
                local answer = Registry.Answer()
            "#,
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "greet"), "hello"),
            "caller anonymous closure should return hello: {:?}",
            ws.local_ty(file_id, "greet")
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "answer"), 77),
            "installer-body anonymous closure should return 77: {:?}",
            ws.local_ty(file_id, "answer")
        );
    }

    #[test]
    fn table_result_rhs_keeps_call_specific_identity() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_table_results.lua",
            r#"
                local Registry = {}
                local function Add(key, value)
                    Registry[key] = value
                end
                local function Make()
                    return {}
                end
                local function MakeLabel(label)
                    return { Label = label }
                end
                Add("A", Make())
                Add("B", Make())
                Add("Labeled", MakeLabel("alpha"))
                Add("Literal", { Label = "direct" })
                local labeled = Registry.Labeled.Label
                local literal = Registry.Literal.Label
                local a = Registry.A
                a.OnlyA = 1
                local on_a = a.OnlyA
                local on_b = Registry.B.OnlyA
            "#,
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "labeled"), "alpha"),
            "factory table result should resolve its field: {:?}",
            ws.local_ty(file_id, "labeled")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "literal"), "direct"),
            "literal table actual should resolve its field"
        );
        assert!(is_integer_literal(&ws.local_ty(file_id, "on_a"), 1));
        let on_b = ws.local_ty(file_id, "on_b");
        assert!(
            !is_integer_literal(&on_b, 1),
            "writes on one call's made table must not leak to another call's table: {on_b:?}"
        );
    }

    #[test]
    fn installer_body_table_rhs_has_call_specific_identity() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_body_table.lua",
            r#"
                local Registry = {}
                local function Make(key)
                    Registry[key] = { Kind = "made" }
                end
                Make("A")
                Make("B")
                local kind = Registry.A.Kind
                local a = Registry.A
                local b = Registry.B
                a.Extra = 1
                local on_a = a.Extra
                local on_b = b.Extra
            "#,
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "kind"), "made"),
            "body table literal shape should resolve: {:?}",
            ws.local_ty(file_id, "kind")
        );
        assert!(is_integer_literal(&ws.local_ty(file_id, "on_a"), 1));
        let on_b = ws.local_ty(file_id, "on_b");
        assert!(
            !is_integer_literal(&on_b, 1),
            "body table made per call must not share fields between calls: {on_b:?}"
        );
    }

    #[test]
    fn installer_definition_rhs_edits_reach_reader_like_cold() {
        let installer_path = "lua/autorun/sh_def_values.lua";
        let reader_path = "lua/autorun/sh_def_reader.lua";
        let installer = |number: &str, answer: &str| {
            format!(
                r#"
                Registry = {{}}
                function SetVals()
                    Registry.Num = {number}
                    Registry.Fn = function() return {answer} end
                end
                SetVals()
                "#
            )
        };
        let mut ws = workspace();
        ws.def_file(installer_path, &installer("10", "77"));
        let reader = ws.def_file(
            reader_path,
            r#"
                local num = Registry.Num
                local answer = Registry.Fn()
            "#,
        );
        assert!(is_integer_literal(&ws.local_ty(reader, "num"), 10));
        assert!(is_integer_literal(&ws.local_ty(reader, "answer"), 77));

        let updated = installer("20", "88");
        ws.def_file(installer_path, &updated);

        let mut cold = workspace();
        cold.def_file(installer_path, &updated);
        let cold_reader = cold.def_file(
            reader_path,
            r#"
                local num = Registry.Num
                local answer = Registry.Fn()
            "#,
        );
        assert_eq!(
            ws.humanize_type(ws.local_ty(reader, "num")),
            cold.humanize_type(cold.local_ty(cold_reader, "num"))
        );
        assert_eq!(
            ws.humanize_type(ws.local_ty(reader, "answer")),
            cold.humanize_type(cold.local_ty(cold_reader, "answer"))
        );
        assert!(
            is_integer_literal(&ws.local_ty(reader, "num"), 20),
            "same-length body literal edit should update reader: {:?}",
            ws.local_ty(reader, "num")
        );
        assert!(
            is_integer_literal(&ws.local_ty(reader, "answer"), 88),
            "same-length body closure edit should update reader: {:?}",
            ws.local_ty(reader, "answer")
        );
    }

    fn contains_string_literal(typ: &LuaType, value: &str) -> bool {
        match typ {
            LuaType::StringConst(actual) | LuaType::DocStringConst(actual) => {
                actual.as_str() == value
            }
            LuaType::Union(union) => union
                .types()
                .any(|inner| contains_string_literal(inner, value)),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(inner, _)| contains_string_literal(inner, value)),
            _ => false,
        }
    }

    fn diagnostics_for_code(
        ws: &mut VirtualWorkspace,
        file_id: FileId,
        code: DiagnosticCode,
    ) -> Vec<String> {
        ws.analysis.diagnostic.enable_only(code);
        let code_name = Some(NumberOrString::String(code.get_name().to_string()));
        ws.analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == code_name)
            .map(|diagnostic| diagnostic.message)
            .collect()
    }

    #[test]
    fn cross_file_cyclic_definition_rhs_resolution_is_bounded_and_follows_edits_and_withdrawal() {
        let lib_path = "lua/autorun/sh_writer_lib.lua";
        let reader_path = "lua/autorun/sh_writer_reader.lua";
        let with_calls = |value: &str, generated_body: &str| {
            let mut source = String::from(
                r#"
                Pace = Pace or {}
                function Pace.Refresh(key)
                    GENERATED_BODY
                    Pace["A" .. key] = Pace["B" .. key]
                    Pace["B" .. key] = Pace["A" .. key]
                end
                "#,
            );
            for _ in 0..24 {
                source.push_str("Pace.Refresh(\"Generated\")\n");
            }
            source
                .replace("GENERATED_BODY", generated_body)
                .replace("VALUE", value)
        };
        let mut ws = workspace();
        ws.def_file(lib_path, &with_calls("42", "Pace[key] = VALUE"));
        crate::semantic::INSTALLED_DEFINITION_RHS_INFERENCES.with(|count| count.set(0));
        let reader_id = ws.def_file(
            reader_path,
            r#"
                local generated = Pace.Generated
                local a = Pace.AGenerated
                local b = Pace.BGenerated
            "#,
        );
        assert!(is_integer_literal(&ws.local_ty(reader_id, "generated"), 42));
        let _ = ws.local_ty(reader_id, "a");
        let _ = ws.local_ty(reader_id, "b");
        let uncached =
            crate::semantic::INSTALLED_DEFINITION_RHS_INFERENCES.with(|count| count.get());
        assert!(
            uncached > 0 && uncached <= 8,
            "24 call sites sharing computed-key cyclic Definition RHSs must resolve them without replaying uncached writer inference across files: {uncached}"
        );

        let edited = with_calls("43", "Pace[key] = VALUE");
        ws.def_file(lib_path, &edited);
        assert!(is_integer_literal(&ws.local_ty(reader_id, "generated"), 43));

        let withdrawn = with_calls("43", "-- generated field withdrawn");
        ws.def_file(lib_path, &withdrawn);
        let withdrawn_ty = ws.local_ty(reader_id, "generated");
        assert!(
            !is_integer_literal(&withdrawn_ty, 42) && !is_integer_literal(&withdrawn_ty, 43),
            "removing the computed-key writer should withdraw the generated field: {withdrawn_ty:?}"
        );

        ws.def_file(lib_path, &edited);
        assert!(is_integer_literal(&ws.local_ty(reader_id, "generated"), 43));
    }

    #[test]
    fn fresh_default_tables_do_not_share_their_installed_member_identity() {
        fn made_range(typ: &LuaType) -> Option<crate::InFiled<rowan::TextRange>> {
            match typ {
                LuaType::Instance(value) => Some(value.get_range().clone()),
                LuaType::Union(arms) => arms.types().find_map(made_range),
                _ => None,
            }
        }

        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/cl_shared_data.lua",
            r#"
            Xgui = { data = {} }
            function Xgui.Prepare(name, location)
                if not Xgui.data[name] then
                    Xgui.data[name] = location or {}
                end
            end
        "#,
        );
        let id = ws.def_file(
            "lua/autorun/cl_editor_settings.lua",
            r#"
            Xgui.Prepare("bans")
            Xgui.Prepare("groups")
            local bans = Xgui.data.bans
            local groups = Xgui.data.groups
            Xgui.data.bans.cache = { count = 59 }
            local ban_cache = Xgui.data.bans.cache
            local passed = { original = true }
            Xgui.Prepare("provided", passed)
            local provided = Xgui.data.provided
        "#,
        );
        let bans = ws.local_ty(id, "bans");
        let groups = ws.local_ty(id, "groups");
        let (bans_range, groups_range) = (made_range(&bans), made_range(&groups));
        assert!(
            bans_range.is_some() && groups_range.is_some() && bans_range != groups_range,
            "each default literal is allocated by its own installation: {bans:?} / {groups:?}"
        );

        // Installing separate computed keys remains observable; the proof is
        // about the two fallback allocations, not removing either key.
        let db = ws.analysis.compilation.get_db();
        let mut names = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(_, r)| r.bindings.iter().map(|b| b.field_name.as_str()));
        assert!(names.any(|name| name == "bans"));
        assert!(
            db.get_dynamic_field_index()
                .iter_installed_sites()
                .any(|(_, r)| r.bindings.iter().any(|b| b.field_name == "groups"))
        );
    }

    #[test]
    fn ordinary_cross_file_fixed_name_global_write_keeps_legacy_nonnullable_type() {
        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/sh_shared_writer.lua",
            r#"
                Shared = Shared or {}
                function Shared.Build()
                    Shared.Panel = { Name = "panel" }
                end
            "#,
        );
        let main_id = ws.def_file(
            "lua/autorun/sh_shared_user.lua",
            r#"
                function Shared.Init()
                    Shared.Build()
                end
                function Shared.Read()
                    local panel = Shared.Panel
                    local panel_name = panel.Name
                end
            "#,
        );
        let panel = ws.local_ty(main_id, "panel");
        assert!(
            !panel.is_nullable(),
            "ordinary fixed-name write should keep legacy nonnullable ownership: {panel:?}"
        );
        assert!(is_string_literal(
            &ws.local_ty(main_id, "panel_name"),
            "panel"
        ));
    }

    #[test]
    fn ordinary_cross_file_fixed_name_global_write_preserves_gmod_null_warning() {
        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/sh_null_annotations.lua",
            r#"
                ---@class Entity
                Entity = {}
                ---@class NULL: Entity
                local NullEntity = {}
                ---@type NULL
                NULL = nil
                ---@return Entity|NULL
                function GetEntityOrNULL() end
                ---@param value any
                ---@return boolean
                ---@return_cast value -NULL
                ---@[valid_guard]
                function IsValid(value) end
                function Entity:GetPos() end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_shared_null_writer.lua",
            r#"
                Shared = Shared or {}
                function Shared.Reset()
                    Shared.Target = GetEntityOrNULL()
                end
            "#,
        );
        let main_id = ws.def_file(
            "lua/autorun/sh_shared_null_user.lua",
            r#"
                function Shared.Init()
                    Shared.Reset()
                end
                function Shared.Use()
                    if Shared.Target then
                        Shared.Target:GetPos()
                    end
                end
            "#,
        );
        let warnings = diagnostics_for_code(&mut ws, main_id, DiagnosticCode::GmodNullCheck);
        assert!(
            warnings
                .iter()
                .any(|message| message.contains("NULL is truthy")),
            "ordinary fixed-name write must not lose NULL truthiness warning: {warnings:?}"
        );
        let nil_warnings = diagnostics_for_code(&mut ws, main_id, DiagnosticCode::NeedCheckNil);
        assert!(
            nil_warnings.iter().any(|message| {
                message == "Shared.Target may be NULL; check IsValid before calling Entity methods"
            }) && !nil_warnings
                .iter()
                .any(|message| message.contains("Shared.Target may be nil or NULL")),
            "ordinary fixed-name write must preserve its NULL-only warning: {nil_warnings:?}"
        );
    }

    #[test]
    fn mixed_function_keeps_legacy_ordinary_write_and_installed_computed_and_value_keys() {
        let mut ws = workspace();
        let provider = ws.def_file(
            "lua/autorun/sh_mixed_lib.lua",
            r#"
                Shared = Shared or {}
                function Shared.Build(key, flag, value, unrelated)
                    local direct_evidence = unrelated
                    if flag then
                        Shared["Entry" .. key] = 42
                    end
                    Shared.Legacy = "legacy"
                    Shared.Answer = value
                    Shared.Primary = key
                    Shared.Tuple = { Key = key, Label = value }
                end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_mixed_call.lua",
            r#"
                function Shared.Init()
                    Shared.Build("One", true, "value", 99)
                end
            "#,
        );
        let reader_id = ws.def_file(
            "lua/autorun/sh_mixed_reader.lua",
            r#"
                local entry = Shared.EntryOne
                local legacy = Shared.Legacy
                local answer = Shared.Answer
                local primary = Shared.Primary
            "#,
        );
        assert_eq!(ws.local_ty(provider, "direct_evidence"), LuaType::Integer);
        let entry = ws.local_ty(reader_id, "entry");
        assert!(
            type_contains_integer_literal(&entry, 42) && entry.is_nullable(),
            "conditional computed-key installer should retain value and nilability: {entry:?}"
        );
        let legacy = ws.local_ty(reader_id, "legacy");
        assert!(
            is_string_literal(&legacy, "legacy") && !legacy.is_nullable(),
            "ordinary fixed-name write in a mixed function should keep legacy nonnullable ownership: {legacy:?}"
        );
        assert!(
            contains_string_literal(&ws.local_ty(reader_id, "answer"), "value"),
            "literal-key installer whose value depends on an actual must remain installed: {:?}",
            ws.local_ty(reader_id, "answer")
        );
        assert!(
            contains_string_literal(&ws.local_ty(reader_id, "primary"), "One"),
            "literal-key installer whose value is the key actual must remain installed: {:?}",
            ws.local_ty(reader_id, "primary")
        );
        let db = ws.analysis.compilation.get_db();
        let has_tuple_binding =
            db.get_dynamic_field_index()
                .iter_installed_sites()
                .any(|(_, record)| {
                    record
                        .bindings
                        .iter()
                        .any(|binding| binding.field_name == "Tuple")
                });
        assert!(
            has_tuple_binding,
            "fixed-key constructed table containing actuals must remain installed"
        );
    }

    #[test]
    fn partial_known_and_unknown_keys_keep_exact_registrations_open() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_partial_keys.lua",
            r#"
                local Registry = {}
                local function Register(data)
                    Registry[data.Name] = data.Value
                end
                Register({ Name = "Known", Value = 42 })
                Register({ Name = getExternalName(), Value = 0 })
                local known = Registry.Known
                local missing = Registry.Missing
            "#,
        );
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "known"), 42),
            "exact known key should keep its own value: {:?}",
            ws.local_ty(file_id, "known")
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics.is_empty(),
            "unknown key call opens the registry for diagnostics: {diagnostics:?}"
        );
    }
}

#[cfg(test)]
mod test_i2a_extra {
    use super::test::{
        is_integer_literal, is_string_literal, type_contains_integer_literal, undefined_fields,
        workspace,
    };
    use crate::LuaType;

    fn type_contains_string_literal(typ: &LuaType, value: &str) -> bool {
        match typ {
            LuaType::StringConst(actual) | LuaType::DocStringConst(actual) => {
                actual.as_str() == value
            }
            LuaType::Union(union) => union
                .types()
                .any(|inner| type_contains_string_literal(inner, value)),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(inner, _)| type_contains_string_literal(inner, value)),
            _ => false,
        }
    }

    #[test]
    fn explicit_nil_clear_direct_writes_and_residual_open_keep_precision() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_clear_direct.lua",
            r#"
                local Registry = {}
                local function Add(key, value)
                    Registry[key] = value
                end
                Add("Gone", 10)
                Add("Gone", nil)
                Registry.Direct = "direct"
                Add("Direct", 11)
                local gone = Registry.Gone
                local direct = Registry.Direct
            "#,
        );
        let gone = ws.local_ty(file_id, "gone");
        assert!(
            gone.is_nullable(),
            "explicit nil RHS keeps possible nil on the cleared slot: {gone:?}"
        );
        assert!(
            type_contains_integer_literal(&gone, 10),
            "possible-writer union keeps the earlier non-nil write: {gone:?}"
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            !diagnostics.iter().any(|message| message.contains("Gone")),
            "known cleared slot is not a typo: {diagnostics:?}"
        );

        let direct = ws.local_ty(file_id, "direct");
        assert!(
            type_contains_string_literal(&direct, "direct")
                && type_contains_integer_literal(&direct, 11),
            "direct explicit writer and installer value should union: {direct:?}"
        );

        let residual_id = ws.def_file(
            "lua/autorun/sh_residual_open.lua",
            r#"
                local Registry = {}
                local function Register(data)
                    Registry[data.Name] = data.Value
                    Registry[getDynamicKey()] = 99
                end
                Register({ Name = "Exact", Value = 22 })
                local exact = Registry.Exact
                local missing = Registry.Missing
            "#,
        );
        let exact = ws.local_ty(residual_id, "exact");
        assert!(
            type_contains_integer_literal(&exact, 22),
            "exact registration should survive the residual open write: {exact:?}"
        );
        let diagnostics = undefined_fields(&mut ws, residual_id);
        assert!(
            diagnostics.is_empty(),
            "residual dynamic write keeps the registry open: {diagnostics:?}"
        );
    }

    #[test]
    fn setmetatable_constructor_and_partial_table_values_resolve() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_constructor_values.lua",
            r#"
                local Base = {}
                Base.__index = Base
                function Base:Greet()
                    return "hi"
                end
                local function New()
                    return setmetatable({ Label = "w" }, Base)
                end
                local Registry = {}
                local function Add(key, value)
                    Registry[key] = value
                end
                Add("Widget", New())
                Add("Partial", setmetatable({ Label = "p" }, Base))
                local widget_label = Registry.Widget.Label
                local widget_greet = Registry.Widget:Greet()
                local partial_label = Registry.Partial.Label
                local partial_greet = Registry.Partial:Greet()
            "#,
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "widget_label"), "w"),
            "constructor table field should resolve: {:?}",
            ws.local_ty(file_id, "widget_label")
        );
        assert!(
            is_string_literal(&ws.local_ty(file_id, "widget_greet"), "hi"),
            "constructor metatable method should resolve: {:?}",
            ws.local_ty(file_id, "widget_greet")
        );
        let partial_label = ws.local_ty(file_id, "partial_label");
        let partial_greet = ws.local_ty(file_id, "partial_greet");
        assert!(
            is_string_literal(&partial_label, "p"),
            "partial table field should resolve: {partial_label:?}"
        );
        assert!(
            is_string_literal(&partial_greet, "hi"),
            "partial table metatable method should resolve: {partial_greet:?}"
        );
    }

    #[test]
    fn installer_rhs_cycles_terminate_and_seed_removal_matches_cold() {
        let mut ws = workspace();
        let path = "lua/autorun/sh_rhs_cycles.lua";
        let with_seed = r#"
            local Registry = {}
            local function Register(key, value)
                Registry[key] = value
            end
            Register("Seed", 10)
            Register("A", Registry.B)
            Register("B", Registry.A)
            Register("C", Registry.Seed)
            local seed = Registry.Seed
            local c = Registry.C
            local a = Registry.A
            local b = Registry.B
        "#;
        let file_id = ws.def_file(path, with_seed);
        assert!(is_integer_literal(&ws.local_ty(file_id, "seed"), 10));
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "c"), 10),
            "derived cycle member should see the seed value: {:?}",
            ws.local_ty(file_id, "c")
        );
        let _ = ws.local_ty(file_id, "a");
        let _ = ws.local_ty(file_id, "b");

        let without_seed = with_seed.replace("Register(\"Seed\", 10)\n", "");
        ws.def_file(path, &without_seed);
        let c_after = ws.local_ty(file_id, "c");
        assert!(
            !is_integer_literal(&c_after, 10),
            "removing the seed must withdraw the derived answer: {c_after:?}"
        );
        let mut cold = workspace();
        let cold_id = cold.def_file(path, &without_seed);
        let names = ["seed", "c", "a", "b"];
        for name in names {
            assert_eq!(
                format!("{:?}", ws.local_ty(file_id, name)),
                format!("{:?}", cold.local_ty(cold_id, name)),
                "warm and cold should agree for {name} after seed removal"
            );
        }
    }

    #[test]
    fn same_key_from_multiple_files_unions_and_removal_keeps_other() {
        let mut ws = workspace();
        let lib_path = "lua/autorun/sh_shared_lib.lua";
        ws.def_file(
            lib_path,
            r#"
                Registry = {}
                function PublicRegister(data)
                    Registry[data.Name] = data
                end
            "#,
        );
        let caller_a = "lua/autorun/sh_caller_a.lua";
        let caller_b = "lua/autorun/sh_caller_b.lua";
        let reader_path = "lua/autorun/sh_reader_shared.lua";
        ws.def_file(
            caller_a,
            "PublicRegister({ Name = \"Shared\", Volume = 10 })\n",
        );
        ws.def_file(
            caller_b,
            "PublicRegister({ Name = \"Shared\", Volume = 20 })\n",
        );
        let reader_id = ws.def_file(
            reader_path,
            "local value = Registry.Shared.Volume\nlocal missing = Registry.Missing\n",
        );
        let value = ws.local_ty(reader_id, "value");
        assert!(
            type_contains_integer_literal(&value, 10) && type_contains_integer_literal(&value, 20),
            "same key from two files should union values: {value:?}"
        );
        let diagnostics = undefined_fields(&mut ws, reader_id);
        assert!(
            diagnostics.is_empty(),
            "public cross-file installer stays open: {diagnostics:?}"
        );

        let uri = ws.virtual_url_generator.new_uri(caller_a);
        ws.analysis
            .update_file_by_uri(&uri, None)
            .expect("remove caller a");
        let remaining = ws.local_ty(reader_id, "value");
        assert!(
            is_integer_literal(&remaining, 20),
            "removing one caller file keeps the other value: {remaining:?}"
        );
    }

    #[test]
    fn realm_divergent_member_callback_preserves_shapes_and_proven_transfers() {
        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/sh_realm_roots.lua",
            "Modes = { Client = {}, Server = {}, Common = {} }",
        );
        ws.def_file(
            "lua/autorun/client/cl_realm_impl.lua",
            r#"
            function Modes.Install(first, second)
                Modes.Client.client_value = first
                Modes.Common.same_value = second
            end
        "#,
        );
        ws.def_file(
            "lua/autorun/server/sv_realm_impl.lua",
            r#"
            function Modes.Install(first, second)
                Modes.Server.server_value = first
                Modes.Common.same_value = second
            end
        "#,
        );
        let shared = ws.def_file("lua/autorun/sh_exact_shared.lua", "Modes.Install(11, 12)");
        let lexical = ws.def_file(
            "lua/autorun/client/cl_exact_client.lua",
            "Modes.Install(21, 22)",
        );
        let opaque = ws.def_file(
            "lua/autorun/sh_opaque_member.lua",
            r#"
            Callbacks = {}
            function Callbacks:Unspecified()
                Modes.Install(31, 32)
            end
        "#,
        );
        let annotated = ws.def_file(
            "lua/autorun/sh_proven_member.lua",
            r#"
            Proven = {}
            ---@realm server
            function Proven:ServerOnly()
                Modes.Install(41, 42)
            end
        "#,
        );
        let db = ws.analysis.compilation.get_db();
        let bindings = |file| {
            let mut rows: Vec<_> = db
                .get_dynamic_field_index()
                .iter_installed_sites()
                .filter(|(site, _)| site.file_id == file)
                .flat_map(|(_, record)| &record.bindings)
                .map(|binding| (binding.field_name.as_str(), binding.rhs_unknown))
                .collect();
            rows.sort_unstable();
            rows.dedup();
            rows
        };
        assert_eq!(
            bindings(shared),
            vec![
                ("client_value", false),
                ("same_value", false),
                ("server_value", false)
            ]
        );
        assert_eq!(
            bindings(lexical),
            vec![("client_value", false), ("same_value", false)]
        );
        assert_eq!(
            bindings(opaque),
            vec![
                ("client_value", true),
                ("same_value", false),
                ("server_value", true)
            ]
        );
        assert_eq!(
            bindings(annotated),
            vec![("same_value", false), ("server_value", false)]
        );
    }

    #[test]
    fn realm_filtered_installed_bindings_keep_each_files_value() {
        let mut ws = workspace();
        ws.def_file(
            "lua/autorun/sh_realm_lib.lua",
            r#"
                M = M or {}
                local Registry = {}
                local function Register(data)
                    Registry[data.Name] = data
                end
                function M.Register(data)
                    Register(data)
                end
                M.Registry = Registry
            "#,
        );
        let client_id = ws.def_file(
            "lua/autorun/client/cl_realm_registry.lua",
            r#"
                M.Register({ Name = "Realm", Volume = 111 })
                local client_value = M.Registry.Realm.Volume
            "#,
        );
        let server_id = ws.def_file(
            "lua/autorun/server/sv_realm_registry.lua",
            r#"
                M.Register({ Name = "Realm", Volume = 222 })
                local server_value = M.Registry.Realm.Volume
            "#,
        );
        let client_value = ws.local_ty(client_id, "client_value");
        let server_value = ws.local_ty(server_id, "server_value");
        assert!(
            is_integer_literal(&client_value, 111),
            "client read should keep its own call value: {client_value:?}"
        );
        assert!(
            is_integer_literal(&server_value, 222),
            "server read should keep its own call value: {server_value:?}"
        );
    }
}

#[cfg(test)]
mod test_i1b_extra {
    use super::test::{
        is_integer_literal, type_contains_integer_literal, undefined_fields, workspace,
    };

    #[test]
    fn escaped_receiver_passed_as_value_keeps_registry_open() {
        let mut ws = workspace();
        let source = r#"
            local Registry = {}
            local function Register(data)
                Registry[data.Name] = data
            end
            local function Expose(value)
                return value
            end
            Expose(Registry)
            Register({ Name = "Siren", Volume = 10 })
            local value = Registry.Siren.Volume
            local missing = Registry.Missing
        "#;
        let file_id = ws.def_file("lua/autorun/sh_escaped_receiver.lua", source);
        assert!(
            is_integer_literal(&ws.local_ty(file_id, "value"), 10),
            "escaped receiver still resolves exact registrations: {:?}",
            ws.local_ty(file_id, "value")
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics.is_empty(),
            "passing the receiver as a value keeps its fields open: {diagnostics:?}"
        );
    }

    #[test]
    fn hook_callback_registration_is_not_an_installer_call_site() {
        let mut ws = workspace();
        let source = r#"
            local Registry = {}
            local function Register(data)
                Registry[data.Name] = data
            end
            hook.Add("Init", "installer", Register)
            local installed = Registry.HookKey
            local missing = Registry.Missing
        "#;
        let file_id = ws.def_file("lua/autorun/sh_hook_callback.lua", source);
        let db = ws.analysis.compilation.get_db();
        assert!(
            db.get_dynamic_field_index()
                .iter_installed_sites()
                .all(|(_, record)| record.bindings.is_empty()),
            "passing an installer as a hook callback must publish no installed key"
        );
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics.is_empty(),
            "escaped hook installer keeps the registry open: {diagnostics:?}"
        );
        let installed = ws.local_ty(file_id, "installed");
        assert!(
            !is_integer_literal(&installed, 10),
            "hook callback body must not invent values: {installed:?}"
        );
    }

    #[test]
    fn conditional_call_site_keeps_possible_nilability() {
        let mut ws = workspace();
        let source = r#"
            local Registry = {}
            local function Register(data)
                Registry[data.Name] = data
            end
            local enabled = flag()
            if enabled then
                Register({ Name = "MaybeCall", Volume = 10 })
            end
            local value = Registry.MaybeCall
            local volume = Registry.MaybeCall.Volume
        "#;
        let file_id = ws.def_file("lua/autorun/sh_conditional_caller.lua", source);
        let value = ws.local_ty(file_id, "value");
        assert!(
            value.is_nullable(),
            "a call inside a conditional branch should stay nilable: {value:?}"
        );
        let volume = ws.local_ty(file_id, "volume");
        assert!(
            type_contains_integer_literal(&volume, 10),
            "conditional caller still keeps the registered value: {volume:?}"
        );
    }

    #[test]
    fn same_site_multiple_writes_keep_both_values() {
        let mut ws = workspace();
        let source = r#"
            local Registry = {}
            local function Register(data)
                Registry[data.Name] = 10
                Registry[data.Name] = data.Volume
            end
            Register({ Name = "Double", Volume = 20 })
            local value = Registry.Double
        "#;
        let file_id = ws.def_file("lua/autorun/sh_same_site_writes.lua", source);
        let value = ws.local_ty(file_id, "value");
        assert!(
            type_contains_integer_literal(&value, 10) && type_contains_integer_literal(&value, 20),
            "two writes in one installer body should still union values: {value:?}"
        );
    }

    #[test]
    fn unrelated_table_readers_stay_unchanged() {
        let mut ws = workspace();
        let source = r#"
            local Registry = {}
            local Other = { Present = 5 }
            local function Register(data)
                Registry[data.Name] = data
            end
            Register({ Name = "Siren", Volume = 10 })
            local value = Registry.Siren.Volume
            local unrelated_present = Other.Present
            local unrelated_missing = Other.Missing
        "#;
        let file_id = ws.def_file("lua/autorun/sh_unrelated_reader.lua", source);
        assert!(is_integer_literal(&ws.local_ty(file_id, "value"), 10));
        let diagnostics = undefined_fields(&mut ws, file_id);
        assert!(
            diagnostics
                .iter()
                .any(|message| message.contains("Missing")),
            "an unrelated missing field still reports: {diagnostics:?}"
        );
        assert!(
            !diagnostics
                .iter()
                .any(|message| message.contains("Present")),
            "an unrelated present field is not a typo: {diagnostics:?}"
        );
        let unrelated_present = ws.local_ty(file_id, "unrelated_present");
        assert!(
            !type_contains_integer_literal(&unrelated_present, 10),
            "installed values must not leak to unrelated tables: {unrelated_present:?}"
        );
    }
}

#[cfg(test)]
mod test_i2b {
    use std::collections::BTreeMap;

    use glua_parser::LuaAstNode;
    use rowan::{TextRange, TextSize};

    use super::test::{
        is_string_literal, occurrence_range, type_contains_integer_literal, workspace,
    };
    use crate::{DiagnosticCode, FileId, LuaMemberKey, LuaType, VirtualWorkspace};

    const PAC3_VIEW: &str = r#"
pace = pace or {}

local acsfnc = function(key, def)
	pace["View" .. key] = def
	pace["SetView" .. key] = function(val) pace["View" .. key] = val end
	pace["GetView" .. key] = function() return pace["View" .. key] or def end
end

acsfnc("Entity", NULL)
acsfnc("Pos", Vector(5,5,5))
acsfnc("Angles", Angle(0,0,0))
acsfnc("FOV", 75)

local registered_entity = pace.ViewEntity
local registered_pos = pace.ViewPos
local registered_angles = pace.ViewAngles
local registered_fov = pace.ViewFOV
local registered_get_pos = pace.GetViewPos()
local registered_get_angles = pace.GetViewAngles()
local registered_get_fov = pace.GetViewFOV()
local registered_get_pos_value = pace.GetViewPos
local registered_get_angles_value = pace.GetViewAngles
local registered_get_fov_value = pace.GetViewFOV
local registered_set_pos = pace.SetViewPos
local registered_set_angles = pace.SetViewAngles
local registered_set_pos_call = pace.SetViewPos(Vector(1, 2, 3))
local registered_set_angles_call = pace.SetViewAngles(Angle(1, 2, 3))

function pace.UpdateView()
	local update_read_pos = pace.ViewPos
	local update_read_angles = pace.ViewAngles
	pace.ViewAngles = Angle(0, 0, 0)
	pace.ViewPos = Vector(1, 2, 3)
	local update_rewritten_pos = pace.ViewPos
	local update_rewritten_angles = pace.ViewAngles
end

local after_update_pos = pace.ViewPos
local after_update_angles = pace.ViewAngles

pace.SetViewPos(Vector(1, 2, 3))
local after_setter_pos = pace.ViewPos
"#;

    const PAC3_PARTS_READER: &str = r#"
local bone_pos, bone_ang = Vector(0, 0, 0), Angle(0, 0, 0)
local parts_pos, parts_ang = WorldToLocal(pace.ViewPos, pace.view_roll and pace.ViewAngles_postRoll or pace.ViewAngles, bone_pos, bone_ang)
"#;

    const PAC3_STUBS: &str = r#"
---@class Vector
---@class Angle
---@return Vector
function Vector(x, y, z) end
---@return Angle
function Angle(p, y, r) end
NULL = nil
function pac.LocalPlayer() end
function pac.GetLocalParts() end
---@return Vector
---@return Angle
function WorldToLocal(pos, ang, pos2, ang2) end
"#;

    fn mentions_type(typ: &LuaType, name: &str) -> bool {
        match typ {
            LuaType::Ref(id) | LuaType::Def(id) => id.get_simple_name() == name,
            LuaType::Union(union) => union.types().any(|inner| mentions_type(inner, name)),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(inner, _)| mentions_type(inner, name)),
            LuaType::TypeGuard(inner) => mentions_type(inner, name),
            LuaType::Instance(instance) => mentions_type(instance.get_base(), name),
            LuaType::TableOf(inner) => mentions_type(inner, name),
            _ => false,
        }
    }

    fn type_is_nil_only(typ: &LuaType) -> bool {
        match typ {
            LuaType::Nil => true,
            LuaType::Union(union) => union.types().all(type_is_nil_only),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .all(|(inner, _)| type_is_nil_only(inner)),
            LuaType::TypeGuard(inner) => type_is_nil_only(inner),
            _ => false,
        }
    }

    fn has_signature(typ: &LuaType) -> bool {
        match typ {
            LuaType::Signature(_) | LuaType::DocFunction(_) => true,
            LuaType::Union(union) => union.types().any(has_signature),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(inner, _)| has_signature(inner)),
            LuaType::TypeGuard(inner) => has_signature(inner),
            _ => false,
        }
    }

    fn build_pac3(view_source: &str) -> (VirtualWorkspace, FileId, FileId) {
        let mut ws = workspace();
        ws.def_file("lua/autorun/pac3_stubs.lua", PAC3_STUBS);
        let view_id = ws.def_file("lua/pac3/editor/client/view.lua", view_source);
        let parts_id = ws.def_file("lua/pac3/editor/client/parts.lua", PAC3_PARTS_READER);
        (ws, view_id, parts_id)
    }

    fn subrange(
        source: &str,
        anchor: &str,
        anchor_nth: usize,
        target: &str,
        target_nth: usize,
    ) -> TextRange {
        let anchor_range = occurrence_range(source, anchor, anchor_nth);
        let relative = anchor
            .match_indices(target)
            .nth(target_nth)
            .expect("target inside anchor")
            .0;
        let start = anchor_range.start() + TextSize::new(relative as u32);
        TextRange::new(start, start + TextSize::new(target.len() as u32))
    }

    fn hover_type(
        ws: &VirtualWorkspace,
        file_id: FileId,
        source: &str,
        anchor: &str,
        anchor_nth: usize,
        target: &str,
        target_nth: usize,
    ) -> LuaType {
        let range = subrange(source, anchor, anchor_nth, target, target_nth);
        let db = ws.analysis.compilation.get_db();
        let tree = db.get_vfs().get_syntax_tree(&file_id).expect("syntax tree");
        let token = tree
            .get_chunk_node()
            .syntax()
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .find(|token| token.text_range() == range)
            .expect("token at anchor target");
        let model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        model
            .get_semantic_info(rowan::NodeOrToken::Token(token))
            .expect("semantic info")
            .display_typ()
            .clone()
    }

    fn completion_entries(
        ws: &VirtualWorkspace,
        file_id: FileId,
        source: &str,
        anchor: &str,
        anchor_nth: usize,
    ) -> BTreeMap<String, Vec<String>> {
        let range = occurrence_range(source, anchor, anchor_nth);
        let prefix_start = range.start()
            + TextSize::new(anchor.find("pace").expect("anchor contains pace") as u32);
        let prefix_range = TextRange::new(prefix_start, prefix_start + TextSize::new(4));
        let db = ws.analysis.compilation.get_db();
        let tree = db.get_vfs().get_syntax_tree(&file_id).expect("syntax tree");
        let token = tree
            .get_chunk_node()
            .syntax()
            .descendants_with_tokens()
            .filter_map(|element| element.into_token())
            .find(|token| token.text_range() == prefix_range)
            .expect("pace token");
        let model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let prefix_type = model
            .get_semantic_info(rowan::NodeOrToken::Token(token))
            .expect("pace semantic info")
            .display_typ()
            .clone();
        let members = model
            .get_member_info_map_at_offset(&prefix_type, range.end())
            .unwrap_or_default();
        let mut entries = BTreeMap::new();
        for (key, infos) in members {
            let LuaMemberKey::Name(name) = key else {
                continue;
            };
            let mut types = infos
                .into_iter()
                .map(|info| ws.humanize_type_detailed(info.typ))
                .collect::<Vec<_>>();
            types.sort();
            types.dedup();
            entries.insert(name.to_string(), types);
        }
        entries
    }

    fn installed_binding_descriptors(ws: &VirtualWorkspace) -> Vec<String> {
        let db = ws.analysis.compilation.get_db();
        let mut descriptors = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(site, record)| {
                record.bindings.iter().map(move |binding| {
                    format!(
                        "{} site={:?} owner={:?} field={} definition={:?} rhs={:?} deferred={} conditional={}",
                        binding.signature_id.get_file_id().id,
                        (site.value.start(), site.value.end()),
                        binding.owner,
                        binding.field_name,
                        (binding.definition.value.start(), binding.definition.value.end()),
                        binding.rhs.as_ref().map(|rhs| (rhs.file_id.id, rhs.value.start(), rhs.value.end())),
                        binding.deferred,
                        binding.conditional,
                    )
                })
            })
            .collect::<Vec<_>>();
        descriptors.sort();
        descriptors
    }

    fn owner_definitions(ws: &VirtualWorkspace) -> Vec<String> {
        let db = ws.analysis.compilation.get_db();
        let owner = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(_, record)| record.bindings.iter())
            .find(|binding| binding.field_name == "ViewPos")
            .map(|binding| binding.owner.clone());
        let Some(owner) = owner else {
            return Vec::new();
        };
        let mut entries = vec![format!(
            "wildcard={}",
            db.get_dynamic_field_index()
                .has_wildcard_definitions(&owner)
        )];
        for field in [
            "ViewPos",
            "ViewAngles",
            "SetViewPos",
            "GetViewPos",
            "ViewFOV",
        ] {
            let defs = db
                .get_dynamic_field_index()
                .field_definitions(&owner, field)
                .iter()
                .map(|definition| {
                    format!(
                        "{}:{:?}",
                        definition.file_id.id,
                        (definition.value.start(), definition.value.end())
                    )
                })
                .collect::<Vec<_>>();
            entries.push(format!("{field}={defs:?}"));
        }
        entries
    }

    const PAC3_READERS: &[&str] = &[
        "registered_entity",
        "registered_pos",
        "registered_angles",
        "registered_fov",
        "registered_get_pos",
        "registered_get_angles",
        "registered_get_fov",
        "registered_get_pos_value",
        "registered_get_angles_value",
        "registered_get_fov_value",
        "registered_set_pos",
        "registered_set_angles",
        "registered_set_pos_call",
        "registered_set_angles_call",
        "update_read_pos",
        "update_read_angles",
        "update_rewritten_pos",
        "update_rewritten_angles",
        "after_update_pos",
        "after_update_angles",
        "after_setter_pos",
    ];

    fn assert_pac3_matches_cold(
        ws: &VirtualWorkspace,
        view_id: FileId,
        parts_id: FileId,
        source: &str,
    ) {
        let (cold, cold_view, cold_parts) = build_pac3(source);
        assert_eq!(
            ws.semantic_digest(),
            cold.semantic_digest(),
            "warm semantic outputs should match a cold build\nsource:\n{source}"
        );
        for name in PAC3_READERS {
            assert_eq!(
                format!("{:?}", ws.local_ty(view_id, name)),
                format!("{:?}", cold.local_ty(cold_view, name)),
                "warm and cold reader type differ for {name}\nsource:\n{source}"
            );
        }
        for name in ["parts_pos", "parts_ang"] {
            assert_eq!(
                format!("{:?}", ws.local_ty(parts_id, name)),
                format!("{:?}", cold.local_ty(cold_parts, name)),
                "warm and cold parts reader type differ for {name}\nsource:\n{source}"
            );
        }
        assert_eq!(
            installed_binding_descriptors(ws),
            installed_binding_descriptors(&cold),
            "warm and cold installed bindings differ\nsource:\n{source}"
        );
        assert_eq!(
            owner_definitions(ws),
            owner_definitions(&cold),
            "warm and cold owner definitions differ\nsource:\n{source}"
        );
        for (anchor, nth) in [
            ("local registered_pos = pace.ViewPos", 0),
            ("local update_read_pos = pace.ViewPos", 0),
            ("local after_update_pos = pace.ViewPos", 0),
        ] {
            assert_eq!(
                format!(
                    "{:?}",
                    hover_type(ws, view_id, source, anchor, nth, "ViewPos", 0)
                ),
                format!(
                    "{:?}",
                    hover_type(&cold, cold_view, source, anchor, nth, "ViewPos", 0)
                ),
                "warm and cold hover differ at {anchor}\nsource:\n{source}"
            );
            assert_eq!(
                completion_entries(ws, view_id, source, anchor, nth),
                completion_entries(&cold, cold_view, source, anchor, nth),
                "warm and cold completion differ at {anchor}\nsource:\n{source}"
            );
        }
    }

    #[test]
    fn chunk_installer_presence_preserves_condition_jump_and_nil_negatives() {
        let mut ws = workspace();
        let file = ws.def_file(
            "lua/autorun/sh_init_presence.lua",
            r#"
            local settings = {}
            local function put(key, value)
                settings[key] = value
            end
            put("Definite", 3)
            put("ExplicitNil", nil)
            if RuntimeSetting then put("Conditional", 4) end
            function ReadSettings()
                local definite = settings.Definite
                local nil_value = settings.ExplicitNil
                local conditional = settings.Conditional
            end
        "#,
        );
        assert!(type_contains_integer_literal(
            &ws.local_ty(file, "definite"),
            3
        ));
        assert!(!ws.local_ty(file, "definite").is_nullable());
        assert!(ws.local_ty(file, "nil_value").is_nullable());
        assert!(ws.local_ty(file, "conditional").is_nullable());

        let position_install = r#"acsfnc("Pos", Vector(5,5,5))"#;
        let with_jump = PAC3_VIEW.replacen(
            position_install,
            &format!(
                "if RuntimeSetting then goto after_pos end\n{position_install}\n::after_pos::"
            ),
            1,
        );
        assert_ne!(with_jump, PAC3_VIEW);
        let (original, original_file, _) = build_pac3(PAC3_VIEW);
        let direct = original.local_ty(original_file, "update_read_pos");
        assert!(
            mentions_type(&direct, "Vector") && !direct.is_nullable(),
            "an earlier direct chunk installer must make the read nonnil: {direct:?}"
        );
        let (jumped, jumped_file, _) = build_pac3(&with_jump);
        let tree = jumped
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_syntax_tree(&jumped_file)
            .unwrap();
        assert!(tree.get_errors().is_empty(), "{:?}", tree.get_errors());
        let skipped = jumped.local_ty(jumped_file, "update_read_pos");
        assert!(
            !mentions_type(&skipped, "Vector") || skipped.is_nullable(),
            "a jump can bypass the same direct chunk installer: {skipped:?}"
        );
    }

    #[test]
    fn pac3_generated_accessors_projection_updates_parts_and_editor_outputs() {
        let mut ws = workspace();
        ws.def_file("lua/autorun/pac3_stubs.lua", PAC3_STUBS);
        let view_id = ws.def_file("lua/pac3/editor/client/view.lua", PAC3_VIEW);
        let parts_id = ws.def_file("lua/pac3/editor/client/parts.lua", PAC3_PARTS_READER);

        let entity = ws.local_ty(view_id, "registered_entity");
        assert!(
            type_is_nil_only(&entity),
            "Entity's NULL default should remain a known nil: {entity:?}"
        );
        let pos = ws.local_ty(view_id, "registered_pos");
        assert!(
            mentions_type(&pos, "Vector") && !mentions_type(&pos, "Angle"),
            "Pos should receive the supplied Vector and not Angles: {pos:?}"
        );
        let angles = ws.local_ty(view_id, "registered_angles");
        assert!(
            mentions_type(&angles, "Angle") && !mentions_type(&angles, "Vector"),
            "Angles should receive the supplied Angle and not Pos: {angles:?}"
        );
        let fov = ws.local_ty(view_id, "registered_fov");
        assert!(
            type_contains_integer_literal(&fov, 75),
            "FOV should receive 75: {fov:?}"
        );
        for name in [
            "registered_get_pos_value",
            "registered_get_angles_value",
            "registered_get_fov_value",
            "registered_set_pos",
            "registered_set_angles",
        ] {
            let ty = ws.local_ty(view_id, name);
            assert!(
                has_signature(&ty),
                "{name} should be a callable closure: {ty:?}"
            );
        }
        for name in ["registered_set_pos_call", "registered_set_angles_call"] {
            let ty = ws.local_ty(view_id, name);
            assert!(
                type_is_nil_only(&ty),
                "{name} should return nil without inventing setter flow: {ty:?}"
            );
        }
        let get_pos = ws.local_ty(view_id, "registered_get_pos");
        let get_angles = ws.local_ty(view_id, "registered_get_angles");
        assert!(
            !mentions_type(&get_pos, "Angle"),
            "the Pos getter must not inherit the Angles default: {get_pos:?}"
        );
        assert!(
            !mentions_type(&get_angles, "Vector"),
            "the Angles getter must not inherit the Pos default: {get_angles:?}"
        );

        let db = ws.analysis.compilation.get_db();
        let bindings = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(site, record)| {
                record
                    .bindings
                    .iter()
                    .map(move |binding| (site.value.start(), binding.clone()))
            })
            .collect::<Vec<_>>();
        let write_range = occurrence_range(PAC3_VIEW, "pace[\"View\" .. key]", 0);
        let nested_write_range = occurrence_range(PAC3_VIEW, "pace[\"View\" .. key]", 1);
        let set_lhs = occurrence_range(PAC3_VIEW, "pace[\"SetView\" .. key]", 0);
        let get_lhs = occurrence_range(PAC3_VIEW, "pace[\"GetView\" .. key]", 0);
        let pos_arg = occurrence_range(PAC3_VIEW, "Vector(5,5,5)", 0);
        let pos_bindings = bindings
            .iter()
            .filter(|(site_start, _)| {
                *site_start
                    == occurrence_range(PAC3_VIEW, "acsfnc(\"Pos\", Vector(5,5,5))", 0).start()
            })
            .map(|(_, binding)| binding)
            .collect::<Vec<_>>();
        let view_pos_direct = pos_bindings
            .iter()
            .find(|binding| binding.field_name == "ViewPos" && !binding.deferred)
            .expect("ViewPos direct binding");
        assert_eq!(view_pos_direct.definition.value, write_range);
        assert_eq!(
            view_pos_direct.rhs.as_ref().map(|rhs| rhs.value),
            Some(pos_arg)
        );
        assert!(
            pos_bindings
                .iter()
                .any(|binding| binding.field_name == "SetViewPos"
                    && binding.definition.value == set_lhs
                    && binding.rhs.is_some()),
            "SetViewPos should point at its real closure definition"
        );
        assert!(
            pos_bindings
                .iter()
                .any(|binding| binding.field_name == "GetViewPos"
                    && binding.definition.value == get_lhs
                    && binding.rhs.is_some()),
            "GetViewPos should point at its real closure definition"
        );
        assert!(
            pos_bindings
                .iter()
                .any(|binding| binding.field_name == "ViewPos"
                    && binding.deferred
                    && binding.definition.value == nested_write_range
                    && binding.rhs.is_none()),
            "the nested setter write should project the captured key to ViewPos as a deferred shape definition"
        );

        let owner = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(_, record)| record.bindings.iter())
            .find(|binding| binding.field_name == "ViewPos")
            .expect("ViewPos owner")
            .owner
            .clone();
        assert!(
            !db.get_dynamic_field_index()
                .has_wildcard_definitions(&owner),
            "the nested setter must not leak an unrestricted wildcard writer"
        );
        let definitions = db
            .get_dynamic_field_index()
            .field_definitions(&owner, "ViewPos");
        assert!(
            definitions
                .iter()
                .any(|definition| definition.value == write_range)
                && definitions
                    .iter()
                    .any(|definition| definition.value == nested_write_range),
            "ViewPos definitions should include the real write and the projected nested setter: {definitions:?}"
        );

        for name in [
            "update_read_pos",
            "update_rewritten_pos",
            "after_update_pos",
            "after_setter_pos",
        ] {
            let ty = ws.local_ty(view_id, name);
            assert!(
                mentions_type(&ty, "Vector") && !mentions_type(&ty, "Angle"),
                "{name} should resolve to the Pos backing type: {ty:?}"
            );
        }
        for name in [
            "update_read_angles",
            "update_rewritten_angles",
            "after_update_angles",
        ] {
            let ty = ws.local_ty(view_id, name);
            assert!(
                mentions_type(&ty, "Angle") && !mentions_type(&ty, "Vector"),
                "{name} should resolve to the Angles backing type: {ty:?}"
            );
        }
        for name in ["update_rewritten_pos", "update_rewritten_angles"] {
            let ty = ws.local_ty(view_id, name);
            assert!(
                !ty.is_nullable(),
                "a concrete same-flow rewrite must not recover synthetic absent-key nil: {name} {ty:?}"
            );
        }
        assert!(
            !ws.local_ty(view_id, "update_read_pos").is_nullable(),
            "the direct chunk registration happened before the update closure can exist"
        );

        let parts_pos = ws.local_ty(parts_id, "parts_pos");
        let parts_ang = ws.local_ty(parts_id, "parts_ang");
        assert!(
            mentions_type(&parts_pos, "Vector") && !mentions_type(&parts_pos, "Angle"),
            "real parts.lua reader should see ViewPos as Vector: {parts_pos:?}"
        );
        assert!(
            mentions_type(&parts_ang, "Angle") && !mentions_type(&parts_ang, "Vector"),
            "real parts.lua reader should see ViewAngles as Angle: {parts_ang:?}"
        );

        let registered_hover = hover_type(
            &ws,
            view_id,
            PAC3_VIEW,
            "local registered_pos = pace.ViewPos",
            0,
            "ViewPos",
            0,
        );
        assert!(
            mentions_type(&registered_hover, "Vector")
                && !mentions_type(&registered_hover, "Angle"),
            "hover at registration should show ViewPos's Vector: {registered_hover:?}"
        );
        let update_hover = hover_type(
            &ws,
            view_id,
            PAC3_VIEW,
            "local update_read_pos = pace.ViewPos",
            0,
            "ViewPos",
            0,
        );
        assert!(
            mentions_type(&update_hover, "Vector") && !update_hover.is_nullable(),
            "hover inside a later update should retain the definite initialized Vector: {update_hover:?}"
        );
        for anchor in [
            "local registered_pos = pace.ViewPos",
            "local update_read_pos = pace.ViewPos",
        ] {
            let entries = completion_entries(&ws, view_id, PAC3_VIEW, anchor, 0);
            for field in [
                "ViewPos",
                "SetViewPos",
                "GetViewPos",
                "ViewAngles",
                "ViewFOV",
            ] {
                assert!(
                    entries.contains_key(field),
                    "completion should list generated field {field} at {anchor}: {:?}",
                    entries.keys().collect::<Vec<_>>()
                );
            }
            assert!(
                entries["ViewPos"]
                    .iter()
                    .any(|typ| mentions_type_string(typ, "Vector")),
                "completion for ViewPos should carry the Vector type: {:?}",
                entries["ViewPos"]
            );
            assert!(
                entries["SetViewPos"].iter().any(|typ| typ.contains("fun")),
                "completion for SetViewPos should be callable: {:?}",
                entries["SetViewPos"]
            );
            assert!(
                entries["GetViewPos"].iter().any(|typ| typ.contains("fun")),
                "completion for GetViewPos should be callable: {:?}",
                entries["GetViewPos"]
            );
        }

        let edited_value = PAC3_VIEW.replace(
            "acsfnc(\"Pos\", Vector(5,5,5))",
            "acsfnc(\"Pos\", Angle(5,5,5))",
        );
        ws.def_file("lua/pac3/editor/client/view.lua", &edited_value);
        assert!(
            mentions_type(&ws.local_ty(view_id, "registered_pos"), "Angle"),
            "value edit should update the registered Pos reader: {:?}",
            ws.local_ty(view_id, "registered_pos")
        );
        assert_pac3_matches_cold(&ws, view_id, parts_id, &edited_value);

        let renamed_key = edited_value.replace(
            "acsfnc(\"Pos\", Angle(5,5,5))",
            "acsfnc(\"Bob\", Angle(5,5,5))",
        );
        ws.def_file("lua/pac3/editor/client/view.lua", &renamed_key);
        let entries = completion_entries(
            &ws,
            view_id,
            &renamed_key,
            "local registered_pos = pace.ViewPos",
            0,
        );
        for field in ["ViewBob", "SetViewBob", "GetViewBob"] {
            assert!(
                entries.contains_key(field),
                "renamed key edit should expose {field}: {:?}",
                entries.keys().collect::<Vec<_>>()
            );
        }
        let descriptors = installed_binding_descriptors(&ws);
        assert!(
            descriptors
                .iter()
                .any(|entry| entry.contains("field=ViewBob")),
            "renamed binding should be published for ViewBob"
        );
        assert!(
            !descriptors
                .iter()
                .any(|entry| entry.contains("field=ViewPos ")),
            "renamed binding should withdraw ViewPos"
        );
        assert_pac3_matches_cold(&ws, view_id, parts_id, &renamed_key);
    }

    fn mentions_type_string(rendered: &str, name: &str) -> bool {
        rendered.contains(name)
    }

    const VL_FIXTURE: &str = r#"
Photon2 = { Library = { Repository = {} }, Index = {} }
SERVER = false
CLIENT = true
file = { CreateDir = function(path) end }
local dataPath = "data"
local luaPath = "photon-v2/library/"

local meta = exmeta.New()
meta.OnServer = true
meta.OnClient = true
function meta.New(properties)
	local result = setmetatable(properties, { __index = meta })
	result.Loaded = false
	result.LuaPath = luaPath .. result.Folder .. "/"
	result.GlobalName = "PHOTON_LIBRARY_" .. string.upper(result.Singular)
	result.RefreshQueue = {}
	if (Photon2.Index and Photon2.Index[result.Name]) then result.Loaded = true end
	result.IsValidRealm = (result.OnServer == SERVER) or (result.OnClient == CLIENT)
	Photon2["Register" .. result.Singular] = function(entry)
		if (not result.IsValidRealm) then return nil end
		return result:Register(entry)
	end
	Photon2["Library" .. result.Singular] = function()
		_G[result.GlobalName] = { SourceType = "Lua" }
		return _G[result.GlobalName]
	end
	Photon2["Reload" .. result.Singular .. "File"] = function()
		result.IncludingDedicatedFile = true
		return result:ReloadDedicatedLuaFile()
	end
	if (not result.IsValidRealm) then return end
	file.CreateDir(dataPath .. result.Folder)
	Photon2.Library.Repository[result.Name] = Photon2.Library.Repository[result.Name] or {}
	Photon2.Library.Types = result
	Photon2.Library[result.Name] = result
	result.Repository = Photon2.Library.Repository[result.Name]
	Photon2.Index = Photon2.Index or {}
	Photon2.Index[result.Name] = Photon2.Index[result.Name] or {}
	result.Index = Photon2.Index[result.Name]
	Photon2["Get" .. tostring(result.Singular)] = function(name)
		return result:GetFromIndex(name)
	end
	return result
end
function meta:Register(entry) end
function meta:GetFromIndex(name) end
PhotonLibraryType = meta

local commands = {
	Name = "Commands",
	Folder = "commands",
	Singular = "Command",
	OnServer = false,
	OnClient = true,
}
local inputConfigurations = {
	Name = "InputConfigurations",
	Folder = "input_configurations",
	Singular = "InputConfiguration",
	OnServer = false,
	OnClient = true,
}
local commandsResult = PhotonLibraryType.New(commands)
local inputResult = PhotonLibraryType.New(inputConfigurations)
local cmd_name = commands.Name
local cmd_folder = commands.Folder
local cmd_singular = commands.Singular
local cmd_inherited = commandsResult.Register
local reg_cmd = Photon2.RegisterCommand
local lib_cmd = Photon2.LibraryCommand
local reload_cmd = Photon2.ReloadCommandFile
local get_cmd = Photon2.GetCommand
local reg_input = Photon2.RegisterInputConfiguration
local lib_type = Photon2.Library.Commands
local repo_cmd = Photon2.Library.Repository.Commands
local input_repo = Photon2.Library.Repository.InputConfigurations
local result_repo = commandsResult.Repository
local result_index = commandsResult.Index
"#;

    #[test]
    fn vehicle_lights_library_type_computed_accessors_and_guards() {
        let mut ws = workspace();
        ws.def_file(
            "lua/exmeta.lua",
            "exmeta = {}\nfunction exmeta.New() return {} end\n",
        );
        let vl_id = ws.def_file("lua/photon-v2/meta/library_type.lua", VL_FIXTURE);
        let name = ws.local_ty(vl_id, "cmd_name");
        let folder = ws.local_ty(vl_id, "cmd_folder");
        let singular = ws.local_ty(vl_id, "cmd_singular");
        assert!(
            is_string_literal(&name, "Commands"),
            "Name should resolve: {name:?}"
        );
        assert!(
            is_string_literal(&folder, "commands"),
            "Folder should resolve: {folder:?}"
        );
        assert!(
            is_string_literal(&singular, "Command"),
            "Singular should resolve: {singular:?}"
        );
        assert!(
            has_signature(&ws.local_ty(vl_id, "cmd_inherited")),
            "inherited metatable method should stay callable: {:?}",
            ws.local_ty(vl_id, "cmd_inherited")
        );
        for reader in ["reg_cmd", "lib_cmd", "reload_cmd", "reg_input"] {
            let ty = ws.local_ty(vl_id, reader);
            assert!(
                has_signature(&ty) && !ty.is_nullable(),
                "unguarded computed accessor {reader} should be callable: {ty:?}"
            );
        }
        let get_cmd = ws.local_ty(vl_id, "get_cmd");
        assert!(
            has_signature(&get_cmd) && get_cmd.is_nullable(),
            "the guarded Get accessor should remain a possible callable: {get_cmd:?}"
        );
        let lib_type = ws.local_ty(vl_id, "lib_type");
        assert!(
            !type_is_nil_only(&lib_type) && lib_type.is_nullable(),
            "the guarded Library entry should stay a possible table: {lib_type:?}"
        );
        for reader in ["repo_cmd", "input_repo"] {
            let ty = ws.local_ty(vl_id, reader);
            assert!(
                !type_is_nil_only(&ty) && ty.is_nullable(),
                "the guarded Repository entry {reader} should stay a possible table: {ty:?}"
            );
        }
        let repo_line = "Photon2.Library.Repository[result.Name] = Photon2.Library.Repository[result.Name] or {}";
        let repo_line_range = super::test::occurrence_range(VL_FIXTURE, repo_line, 0);
        let repo_const_range = TextRange::new(
            repo_line_range.start() + TextSize::from((repo_line.len() - 2) as u32),
            repo_line_range.end(),
        );
        let index_line = "Photon2.Index[result.Name] = Photon2.Index[result.Name] or {}";
        let index_line_range = super::test::occurrence_range(VL_FIXTURE, index_line, 0);
        let index_const_range = TextRange::new(
            index_line_range.start() + TextSize::from((index_line.len() - 2) as u32),
            index_line_range.end(),
        );
        for (reader, expected) in [
            ("result_repo", repo_const_range),
            ("result_index", index_const_range),
        ] {
            let ty = ws.local_ty(vl_id, reader);
            assert_eq!(
                ty,
                LuaType::TableConst(crate::InFiled::new(vl_id, expected)),
                "parameter receiver assignment should populate {reader} from its computed default"
            );
        }

        let db = ws.analysis.compilation.get_db();
        let bindings = db
            .get_dynamic_field_index()
            .iter_installed_sites()
            .flat_map(|(_, record)| record.bindings.iter())
            .collect::<Vec<_>>();
        let find_field = |name: &str, owner_part: &str| {
            bindings.iter().any(|binding| {
                binding.field_name == name && format!("{:?}", binding.owner).contains(owner_part)
            })
        };
        assert!(find_field("RegisterCommand", "Photon2"));
        assert!(find_field("LibraryCommand", "Photon2"));
        assert!(find_field("ReloadCommandFile", "Photon2"));
        assert!(find_field("GetCommand", "Photon2"));
        assert!(find_field("Commands", "Photon2.Library"));
        assert!(!find_field("Commands", "Photon2.Library.Commands"));
        assert!(find_field("Commands", "Photon2.Library.Repository"));
        assert!(find_field(
            "InputConfigurations",
            "Photon2.Library.Repository"
        ));
        assert!(find_field("Commands", "Photon2.Index"));
        assert!(
            bindings
                .iter()
                .any(|binding| binding.field_name == "GetCommand"
                    && binding.conditional
                    && !binding.deferred),
            "GetCommand follows the early-return guard and should be conditional"
        );
        assert!(
            bindings
                .iter()
                .any(|binding| binding.field_name == "RegisterCommand"
                    && !binding.conditional
                    && !binding.deferred),
            "RegisterCommand precedes the early-return guard"
        );
        assert!(
            bindings
                .iter()
                .any(|binding| binding.field_name == "Commands"
                    && binding.conditional
                    && format!("{:?}", binding.owner).contains("Photon2.Library\"")),
            "Library.Commands follows the early-return guard and should be conditional"
        );
        let edited = VL_FIXTURE
            .replace(
                "Photon2.Library.Repository[result.Name] = Photon2.Library.Repository[result.Name] or {}",
                "Photon2.Library.Repository[result.Name] = Photon2.Library.Repository[result.Name] or { RepositoryTag = \"repo\" }",
            )
            .replace(
                "Photon2.Index[result.Name] = Photon2.Index[result.Name] or {}",
                "Photon2.Index[result.Name] = Photon2.Index[result.Name] or { IndexTag = \"index\" }",
            )
            + "local repo_tag = commandsResult.Repository.RepositoryTag\nlocal index_tag = commandsResult.Index.IndexTag\n";
        let edited_id = ws.def_file("lua/photon-v2/meta/library_type.lua", &edited);
        assert_eq!(edited_id, vl_id);
        assert!(
            is_string_literal(&ws.local_ty(edited_id, "repo_tag"), "repo"),
            "edited repository default should reach the result field: {:?}",
            ws.local_ty(edited_id, "repo_tag")
        );
        assert!(
            is_string_literal(&ws.local_ty(edited_id, "index_tag"), "index"),
            "edited index default should reach the result field: {:?}",
            ws.local_ty(edited_id, "index_tag")
        );
        let mut cold = workspace();
        cold.def_file(
            "lua/exmeta.lua",
            "exmeta = {}\nfunction exmeta.New() return {} end\n",
        );
        let cold_id = cold.def_file("lua/photon-v2/meta/library_type.lua", &edited);
        for reader in [
            "result_repo",
            "result_index",
            "repo_tag",
            "index_tag",
            "reg_cmd",
            "lib_cmd",
            "repo_cmd",
            "lib_type",
        ] {
            assert_eq!(
                ws.local_ty(edited_id, reader),
                cold.local_ty(cold_id, reader),
                "edited VL fixture {reader} should match cold analysis"
            );
        }
        ws.def_file("lua/photon-v2/meta/library_type.lua", VL_FIXTURE);
        for (reader, expected) in [
            ("result_repo", repo_const_range),
            ("result_index", index_const_range),
        ] {
            assert_eq!(
                ws.local_ty(vl_id, reader),
                LuaType::TableConst(crate::InFiled::new(vl_id, expected)),
                "reverted VL fixture should restore {reader}"
            );
        }
    }

    #[test]
    fn parameter_key_registry_iteration_does_not_guess_string_keys_from_usage() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = crate::Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.gmod.dynamic_fields_global = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "annotations/styled_theme.lua",
            r#"
            ---@meta
            surface = {}
            ---@param fontName string
            ---@param fontData table
            function surface.CreateFont(fontName, fontData) end
            hook = {}
            function hook.Add(event, name, fn) end
            "#,
        );
        let source = r#"
            StyledTheme = StyledTheme or {}
            StyledTheme.fonts = StyledTheme.fonts or {}
            function StyledTheme.RegisterFont(name, screenSize, data)
                data = data or {}
                data.screenSize = screenSize
                StyledTheme.fonts[name] = data
            end
            StyledTheme.RegisterFont("StyledTheme_Small", 0.018, { weight = 500 })
            StyledTheme.RegisterFont("StyledTheme_Medium", 0.022, { weight = 500 })
            hook.Add("StyledTheme_OnResolutionChange", "StyledTheme.UpdateFonts", function(_, screenH)
                for name, data in pairs(StyledTheme.fonts) do
                    data.size = math.floor(screenH * data.screenSize)
                    surface.CreateFont(name, data)
                end
            end)
        "#;
        let file_id = ws.def_file("lua/autorun/sh_font_registry.lua", source);
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::InferUnknown);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, tokio_util::sync::CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.is_empty(),
            "registered parameter keys should give pairs a string key type: {diagnostics:?}"
        );
    }
}

#[cfg(test)]
mod test_legacy_presence_witness {
    use super::test::{is_integer_literal, workspace};
    use crate::LuaType;

    fn type_contains_integer(typ: &LuaType) -> bool {
        match typ {
            LuaType::Integer | LuaType::IntegerConst(_) | LuaType::DocIntegerConst(_) => true,
            LuaType::Union(union) => union.types().any(type_contains_integer),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(inner, _)| type_contains_integer(inner)),
            _ => false,
        }
    }

    fn type_contains_string(typ: &LuaType, value: &str) -> bool {
        match typ {
            LuaType::StringConst(actual) | LuaType::DocStringConst(actual) => {
                actual.as_str() == value
            }
            LuaType::Union(union) => union
                .types()
                .any(|inner| type_contains_string(inner, value)),
            LuaType::MultiLineUnion(union) => union
                .get_unions()
                .iter()
                .any(|(inner, _)| type_contains_string(inner, value)),
            _ => false,
        }
    }

    #[test]
    fn fixed_field_keeps_nonnullable_when_legacy_write_is_guaranteed() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_fixed_present.lua",
            r#"
                local T = {}
                local function Put(v)
                    T.Value = v
                end
                T.Value = 1
                if flag then Put(2) end
                local value = T.Value
            "#,
        );
        let value = ws.local_ty(file_id, "value");
        assert!(
            !value.is_nullable(),
            "unconditional legacy writer guarantees presence: {value:?}"
        );
        assert!(
            type_contains_integer(&value),
            "legacy and installed values should both contribute: {value:?}"
        );
    }

    #[test]
    fn fixed_field_keeps_nil_for_conditional_legacy_write() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_fixed_conditional_legacy.lua",
            r#"
                local T = {}
                local function Put(v)
                    T.Cond = v
                end
                if flag then T.Cond = 1 end
                if flag then Put(2) end
                local cond = T.Cond
            "#,
        );
        let cond = ws.local_ty(file_id, "cond");
        assert!(
            cond.is_nullable(),
            "conditional legacy evidence must not erase conditional installed nil: {cond:?}"
        );
        assert!(
            type_contains_integer(&cond),
            "conditional legacy and installed values should both contribute: {cond:?}"
        );
    }

    #[test]
    fn fixed_field_keeps_nil_for_shape_only_legacy_write() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_fixed_shape_legacy.lua",
            r#"
                local T = {}
                local function WriteLegacy()
                    T.Shape = 1
                end
                local function Put(v)
                    T.Shape = v
                end
                if flag then Put(2) end
                local shape = T.Shape
            "#,
        );
        let shape = ws.local_ty(file_id, "shape");
        assert!(
            shape.is_nullable(),
            "legacy writer in another function is not guaranteed at this read: {shape:?}"
        );
        assert!(
            type_contains_integer(&shape),
            "conditional installed value should still contribute: {shape:?}"
        );
    }

    #[test]
    fn fixed_field_keeps_nil_for_nullable_legacy_value() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_fixed_nullable_legacy.lua",
            r#"
                local T = {}
                local function Put(v)
                    T.Maybe = v
                end
                T.Maybe = flag and 1 or nil
                if flag then Put(2) end
                local maybe = T.Maybe
            "#,
        );
        let maybe = ws.local_ty(file_id, "maybe");
        assert!(
            maybe.is_nullable(),
            "nullable legacy value must not lose nil beside a conditional installer: {maybe:?}"
        );
        assert!(
            type_contains_integer(&maybe),
            "conditional installed value should still contribute: {maybe:?}"
        );
    }

    #[test]
    fn fixed_field_keeps_nil_after_explicit_nil_clear() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_fixed_nil_clear.lua",
            r#"
                local T = {}
                local function Put(v)
                    T.Gone = v
                end
                T.Gone = 1
                T.Gone = nil
                if flag then Put(2) end
                local gone = T.Gone
            "#,
        );
        let gone = ws.local_ty(file_id, "gone");
        assert!(
            gone.is_nullable(),
            "explicit nil clear must keep nil beside a conditional installer: {gone:?}"
        );
    }

    #[test]
    fn synthetic_integer_key_keeps_nonnullable_when_legacy_write_is_guaranteed() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_synthetic_present.lua",
            r#"
                local T = {}
                local function Replace(i, v)
                    if cond then
                        T[i] = v
                    end
                end
                T[1] = { Name = "legacy" }
                if flag then
                    Replace(1, { Name = "installed" })
                end
                local entry = T[1]
            "#,
        );
        let entry = ws.local_ty(file_id, "entry");
        assert!(
            !entry.is_nullable(),
            "unconditional legacy integer-key write guarantees presence: {entry:?}"
        );
    }

    #[test]
    fn synthetic_integer_key_keeps_nil_for_conditional_legacy_write() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_synthetic_conditional_legacy.lua",
            r#"
                local T = {}
                local function Replace(i, v)
                    if cond then
                        T[i] = v
                    end
                end
                if flag then T[1] = { Name = "legacy" } end
                if flag then
                    Replace(1, { Name = "installed" })
                end
                local entry = T[1]
            "#,
        );
        let entry = ws.local_ty(file_id, "entry");
        assert!(
            entry.is_nullable(),
            "conditional legacy integer-key write must not erase nil: {entry:?}"
        );
    }

    #[test]
    fn synthetic_integer_key_keeps_nil_for_shape_only_legacy_write() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_synthetic_shape_legacy.lua",
            r#"
                local T = {}
                local function WriteLegacy()
                    T[1] = { Name = "legacy" }
                end
                local function Replace(i, v)
                    if cond then
                        T[i] = v
                    end
                end
                if flag then
                    Replace(1, { Name = "installed" })
                end
                local entry = T[1]
            "#,
        );
        let entry = ws.local_ty(file_id, "entry");
        assert!(
            entry.is_nullable(),
            "legacy integer-key write in another function is not guaranteed at this read: {entry:?}"
        );
    }

    #[test]
    fn synthetic_integer_key_keeps_nil_after_explicit_nil_clear() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_synthetic_nil_clear.lua",
            r#"
                local T = {}
                local function Replace(i, v)
                    if cond then
                        T[i] = v
                    end
                end
                T[1] = { Name = "legacy" }
                T[1] = nil
                if flag then
                    Replace(1, { Name = "installed" })
                end
                local entry = T[1]
            "#,
        );
        let entry = ws.local_ty(file_id, "entry");
        assert!(
            entry.is_nullable(),
            "explicit nil clear of an integer key must keep nil beside a conditional installer: {entry:?}"
        );
    }

    #[test]
    fn synthetic_integer_key_keeps_nil_for_nullable_legacy_value() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_synthetic_nullable_legacy.lua",
            r#"
                local T = {}
                local function Replace(i, v)
                    if cond then
                        T[i] = v
                    end
                end
                T[1] = flag and { Name = "legacy" } or nil
                if flag then
                    Replace(1, { Name = "installed" })
                end
                local entry = T[1]
            "#,
        );
        let entry = ws.local_ty(file_id, "entry");
        assert!(
            entry.is_nullable(),
            "nullable legacy integer-key value must keep nil beside a conditional installer: {entry:?}"
        );
    }

    #[test]
    fn conditional_installed_fixed_field_value_is_literal_after_guaranteed_legacy_write() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_fixed_string_present.lua",
            r#"
                local T = {}
                local function Put(v)
                    T.Label = v
                end
                T.Label = "legacy"
                if flag then Put("installed") end
                local label = T.Label
            "#,
        );
        let label = ws.local_ty(file_id, "label");
        assert!(
            !label.is_nullable() && type_contains_string(&label, "installed"),
            "guaranteed legacy write keeps conditional installed value nonnullable: {label:?}"
        );
    }

    #[test]
    fn synthetic_integer_key_keeps_nil_for_loop_only_legacy_write() {
        let mut ws = workspace();
        let file_id = ws.def_file(
            "lua/autorun/sh_synthetic_loop_legacy.lua",
            r#"
                local T = {}
                local function Replace(i, v)
                    if flag then
                        T[i] = v
                    end
                end
                while cond do
                    T[1] = { Name = "legacy" }
                end
                if flag then
                    Replace(1, { Name = "installed" })
                end
                local entry = T[1]
            "#,
        );
        let entry = ws.local_ty(file_id, "entry");
        assert!(
            entry.is_nullable(),
            "loop-only legacy write does not prove presence for a conditional installer: {entry:?}"
        );
    }

    #[test]
    fn foreign_rhs_memo_stays_context_safe_across_realm_readers() {
        fn build() -> (crate::VirtualWorkspace, crate::FileId, crate::FileId) {
            let mut ws = workspace();
            ws.def_file(
                "lua/autorun/sh_foreign_rhs_lib.lua",
                r#"
                    M = M or {}
                    local Registry = {}
                    local function Register(data)
                        Registry[data.Name] = data.Value
                    end
                    function M.Register(data)
                        Register(data)
                    end
                    M.Register({ Name = "Entry", Value = 42 })
                    M.Registry = Registry
                "#,
            );
            let client_id = ws.def_file(
                "lua/autorun/client/cl_foreign_rhs_reader.lua",
                r#"
                    local client_value = M.Registry.Entry
                "#,
            );
            let server_id = ws.def_file(
                "lua/autorun/server/sv_foreign_rhs_reader.lua",
                r#"
                    local server_value = M.Registry.Entry
                "#,
            );
            (ws, client_id, server_id)
        }

        let (ws, client_id, server_id) = build();
        let client_value = ws.local_ty(client_id, "client_value");
        let server_value = ws.local_ty(server_id, "server_value");
        assert!(
            is_integer_literal(&client_value, 42),
            "client reader keeps the shared writer value after foreign cache absorb: {client_value:?}"
        );
        assert!(
            is_integer_literal(&server_value, 42),
            "server reader keeps the shared writer value after foreign cache absorb: {server_value:?}"
        );

        let (ws, client_id, server_id) = build();
        let server_value = ws.local_ty(server_id, "server_value");
        let client_value = ws.local_ty(client_id, "client_value");
        assert!(
            is_integer_literal(&server_value, 42),
            "reversed warm order keeps the server reader value: {server_value:?}"
        );
        assert!(
            is_integer_literal(&client_value, 42),
            "reversed warm order keeps the client reader value: {client_value:?}"
        );
    }
}
