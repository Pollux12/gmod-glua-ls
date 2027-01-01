#[cfg(test)]
mod nominal_false_edge_tests {
    use crate::{DiagnosticCode, FileId, VirtualWorkspace};
    use glua_parser::{LuaAstNode, LuaCallExpr};
    use tokio_util::sync::CancellationToken;

    const PREDICATE_PATH: &str = "lua/includes/predicates.lua";
    const PREDICATE: &str =
        "local classify = type\nfunction isvector(value) return classify(value) == 'Vector' end\n";
    const SOURCE: &str = r#"
---@param box ResidualVectorBox
local function inspect(box)
    local col = box.value
    if isvector(box.value) then col = box.value:ToColor() end
    need_color(col)
    if not isvector(box.value) then need_color(box.value) end
    need_color(box.value)
end
"#;

    fn workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "annotations/residual_geometry.lua",
            r#"
---@meta
---@class Vector
local VECTOR = {}
---@class Color
local COLOR = {}
---@return Color
function VECTOR:ToColor() end
---@class ResidualVectorBox
---@field value Color|Vector
local HOLDER = {}
---@param value Color
function need_color(value) end
"#,
        );
        ws
    }

    fn diagnostics(ws: &mut VirtualWorkspace, file: FileId) -> Vec<(lsp_types::Range, String)> {
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::ParamTypeMismatch);
        let mut diagnostics = ws
            .analysis
            .diagnose_file(file, CancellationToken::new())
            .unwrap()
            .into_iter()
            .map(|diagnostic| (diagnostic.range, diagnostic.message))
            .collect::<Vec<_>>();
        diagnostics.sort_by_key(|(range, _)| (range.start.line, range.start.character));
        diagnostics
    }

    fn expected(
        ws: &VirtualWorkspace,
        file: FileId,
        guarded: bool,
    ) -> Vec<(lsp_types::Range, String)> {
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let calls = model
            .get_root()
            .descendants::<LuaCallExpr>()
            .filter(|call| {
                call.get_prefix_expr()
                    .is_some_and(|prefix| prefix.syntax().text() == "need_color")
            })
            .collect::<Vec<_>>();
        calls
            .iter()
            .enumerate()
            .filter(|(index, _)| !guarded || *index == 2)
            .map(|(_, call)| {
                (
                    model
                        .get_document()
                        .to_lsp_range(
                            call.get_args_list()
                                .unwrap()
                                .get_args()
                                .next()
                                .unwrap()
                                .get_range(),
                        )
                        .unwrap(),
                    "expected `Color` but found `(Color|Vector)`. ".to_string(),
                )
            })
            .collect()
    }

    #[test]
    fn test_variadic_arg_narrowed_inside_loop_is_not_nil() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param ... number
            local function smallest(...) end

            local function scan()
                local best
                for i = 1, 3 do
                    if not best then
                        best = i
                    else
                        smallest(best, i)
                    end
                end
            end
            "#,
        ));
    }

    #[test]
    fn nominal_false_edge_narrows_a_field_and_its_prebranch_alias() {
        let mut ws = workspace();
        ws.def_file(PREDICATE_PATH, PREDICATE);
        let file = ws.def_file("lua/vgui/prop_vectorcolor.lua", SOURCE);
        let expected = expected(&ws, file, true);
        assert_eq!(diagnostics(&mut ws, file), expected);
    }

    #[test]
    fn nominal_false_edge_predicate_edits_delete_reopen_and_revert_match_cold() {
        let mut warm = workspace();
        let predicate = warm.def_file(PREDICATE_PATH, PREDICATE);
        let uri = warm.analysis.get_uri(predicate).unwrap();
        let path = "lua/vgui/prop_vectorcolor.lua";
        let file = warm.def_file(path, SOURCE);
        for text in [
            Some(PREDICATE),
            Some("function isvector(value) return true end"),
            None,
            Some(PREDICATE),
        ] {
            if let Some(text) = text {
                warm.analysis
                    .update_file_by_uri(&uri, Some(text.to_string()));
            } else {
                warm.analysis.remove_file_by_uri(&uri).0.unwrap();
            }
            let mut cold = workspace();
            if let Some(text) = text {
                cold.def_file(PREDICATE_PATH, text);
            }
            let cold_file = cold.def_file(path, SOURCE);
            let expected = expected(&cold, cold_file, text == Some(PREDICATE));
            assert_eq!(diagnostics(&mut cold, cold_file), expected, "cold {text:?}");
            assert_eq!(diagnostics(&mut warm, file), expected, "warm {text:?}");
        }
    }

    const EXACT_NAME_CLASSES: &str = r#"
---@class F1Parent
local PARENT = {}
function PARENT:ParentOnly() end
---@class F1Other
local OTHER = {}
function OTHER:OtherOnly() end
"#;
    const EXACT_NAME_CHILD: &str =
        "---@class F1Child: F1Parent\nlocal CHILD = {}\nfunction CHILD:ChildOnly() end\n";

    fn exact_name_workspace(child: bool) -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file("lua/includes/nominal_classes.lua", EXACT_NAME_CLASSES);
        if child {
            ws.def_file("lua/includes/nominal_child.lua", EXACT_NAME_CHILD);
        }
        ws
    }

    fn exact_name_diagnostics(
        ws: &mut VirtualWorkspace,
        file: FileId,
    ) -> Vec<(Option<lsp_types::NumberOrString>, lsp_types::Range, String)> {
        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::InferUnguardedChild);
        let mut diagnostics = ws
            .analysis
            .diagnose_file(file, CancellationToken::new())
            .unwrap()
            .into_iter()
            .map(|diagnostic| (diagnostic.code, diagnostic.range, diagnostic.message))
            .collect::<Vec<_>>();
        diagnostics.sort_by_key(|(_, range, _)| (range.start.line, range.start.character));
        diagnostics
    }

    fn exact_name_expected(
        ws: &VirtualWorkspace,
        file: FileId,
        receiver: &str,
    ) -> Vec<(Option<lsp_types::NumberOrString>, lsp_types::Range, String)> {
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let union = if receiver == "F1Parent" {
            "F1Other|F1Parent"
        } else {
            "F1Child|F1Other"
        };
        model.get_root().descendants::<LuaCallExpr>()
            .filter_map(|call| call.get_prefix_expr())
            .filter(|prefix| prefix.syntax().text() == "value:OtherOnly")
            .map(|prefix| (
                Some(lsp_types::NumberOrString::String("infer-unguarded-child".to_string())),
                model.get_document().to_lsp_range(prefix.get_range()).unwrap(),
                format!("`OtherOnly` is only defined on `F1Other`, but the value is `({union})`. Add a guard that narrows it to `F1Other`."),
            )).collect()
    }

    #[test]
    fn negative_exact_nominal_names_keep_declared_parent_and_child_arms() {
        for predicate in [
            "local classify = type\n---@param value F1Parent|F1Other\nlocal function notparent(value) return classify(value) ~= 'F1Parent' end",
            "---@param value F1Parent|F1Other\nlocal function notparent(value) if type(value) == 'F1Parent' then return false end return true end",
            "local function isparent(value) return type(value) == 'F1Parent' end\nlocal function notparent(value) return not isparent(value) end",
        ] {
            let mut ws = exact_name_workspace(true);
            let source = format!(
                "{predicate}\n---@param value F1Child|F1Other\nlocal function inspect(value) if notparent(value) then value:OtherOnly() end end\n"
            );
            let file = ws.def_file("lua/autorun/server/sv_nominal_negative.lua", &source);
            let expected = exact_name_expected(&ws, file, "F1Child");
            assert_eq!(
                exact_name_diagnostics(&mut ws, file),
                expected,
                "{predicate}"
            );
        }
        for condition in ["type(value) ~= 'F1Parent'", "classify(value) ~= 'F1Parent'"] {
            let mut ws = exact_name_workspace(true);
            let source = format!(
                "local classify = type\n---@param value F1Parent|F1Other\nlocal function inspect(value) if {condition} then value:OtherOnly() end end\n"
            );
            let file = ws.def_file("lua/autorun/server/sv_nominal_direct.lua", &source);
            let expected = exact_name_expected(&ws, file, "F1Parent");
            assert_eq!(
                exact_name_diagnostics(&mut ws, file),
                expected,
                "{condition}"
            );
        }
    }

    #[test]
    fn exact_nominal_name_leaf_false_and_parent_true_edges_still_narrow() {
        let mut ws = exact_name_workspace(false);
        let file = ws.def_file(
            "lua/autorun/server/sv_nominal_controls.lua",
            r#"
---@param value F1Parent|F1Other
local function notparent(value) return type(value) ~= 'F1Parent' end
---@param value F1Parent|F1Other
local function inspect(value)
    if type(value) ~= 'F1Parent' then value:OtherOnly() end
    if notparent(value) then value:OtherOnly() end
    if type(value) == 'F1Parent' then value:ParentOnly() end
end
"#,
        );
        assert_eq!(exact_name_diagnostics(&mut ws, file), Vec::new());
        ws.def_file("lua/includes/nominal_child.lua", EXACT_NAME_CHILD);
        let file = ws.def_file(
            "lua/autorun/server/sv_nominal_positive.lua",
            r#"
---@param value F1Parent|F1Other
local function inspect(value)
    if type(value) == 'F1Parent' then value:ParentOnly() end
end
"#,
        );
        assert_eq!(exact_name_diagnostics(&mut ws, file), Vec::new());
        let file = ws.def_file(
            "lua/autorun/server/sv_nominal_typeguard.lua",
            r#"
---@param value F1Parent|F1Other
---@return TypeGuard<F1Parent>
local function isparent(value) end
---@param value F1Child|F1Other
local function inspect(value)
    if not isparent(value) then value:OtherOnly() end
end
"#,
        );
        let expected = exact_name_expected(&ws, file, "F1Child");
        assert_eq!(exact_name_diagnostics(&mut ws, file), expected);
    }

    const TYPE_TEST_CLASSES: &str = r#"
---@meta
---@class Entity
local ENTITY = {}
---@class Player: Entity
local PLAYER = {}
---@class NULL: Entity
local NULL_ENTITY = {}
---@class Color
local COLOR = {}
---@class DerivedColor: Color
local DERIVED_COLOR = {}
---@param value string
function need_string(value) end
"#;
    const ENTITY_TYPE_TEST: &str = "---@meta\n---@param value any\n---@return TypeGuard<Entity>\n---@[exhaustive_type_guard]\nfunction isentity(value) end\n";
    const TYPE_TEST_PATH: &str = "annotations/entity_guard.lua";

    fn type_test_workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file("annotations/type_test_classes.lua", TYPE_TEST_CLASSES);
        ws
    }

    fn string_call_expected(
        ws: &VirtualWorkspace,
        file: FileId,
        mismatches: &[(usize, &str)],
    ) -> Vec<(lsp_types::Range, String)> {
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let calls = model
            .get_root()
            .descendants::<LuaCallExpr>()
            .filter(|call| {
                call.get_prefix_expr()
                    .is_some_and(|prefix| prefix.syntax().text() == "need_string")
            })
            .collect::<Vec<_>>();
        mismatches
            .iter()
            .map(|(index, found)| {
                (
                    model
                        .get_document()
                        .to_lsp_range(
                            calls[*index]
                                .get_args_list()
                                .unwrap()
                                .get_args()
                                .next()
                                .unwrap()
                                .get_range(),
                        )
                        .unwrap(),
                    format!("expected `string` but found `{found}`. "),
                )
            })
            .collect()
    }

    fn type_test_source(typ: &str, predicate: &str) -> String {
        format!(
            "---@param value {typ}\nlocal function inspect(value)\n    if not {predicate}(value) then need_string(value) end\n    need_string(value)\nend\n"
        )
    }

    #[test]
    fn exhaustive_type_guard_false_edge_removes_player_and_null() {
        for typ in ["Player|string", "NULL|string"] {
            let mut ws = type_test_workspace();
            ws.def_file(TYPE_TEST_PATH, ENTITY_TYPE_TEST);
            let file = ws.def_file(
                "lua/autorun/server/sv_entity_guard.lua",
                &type_test_source(typ, "isentity"),
            );
            let found = format!("({typ})");
            let expected = string_call_expected(&ws, file, &[(1, &found)]);
            assert_eq!(diagnostics(&mut ws, file), expected, "{typ}");
        }
    }

    #[test]
    fn nonexhaustive_type_guard_false_edge_keeps_player_and_null() {
        for typ in ["Player|string", "NULL|string"] {
            let mut ws = type_test_workspace();
            ws.def_file(
                TYPE_TEST_PATH,
                &ENTITY_TYPE_TEST.replace("---@[exhaustive_type_guard]\n", ""),
            );
            let file = ws.def_file(
                "lua/autorun/server/sv_entity_subset.lua",
                &type_test_source(typ, "isentity"),
            );
            let found = format!("({typ})");
            let expected = string_call_expected(&ws, file, &[(0, &found), (1, &found)]);
            assert_eq!(diagnostics(&mut ws, file), expected, "{typ}");
        }
    }

    #[test]
    fn exact_metatable_type_guard_false_edge_keeps_color_subclasses() {
        let mut ws = type_test_workspace();
        ws.def_file(
            "annotations/color_guard.lua",
            r#"
---@meta
---@param var any
---@return TypeGuard<Color> isColor
function IsColor(var) end
"#,
        );
        let file = ws.def_file(
            "lua/autorun/client/cl_color_guard.lua",
            &type_test_source("DerivedColor|string", "IsColor"),
        );
        let expected = string_call_expected(
            &ws,
            file,
            &[(0, "(DerivedColor|string)"), (1, "(DerivedColor|string)")],
        );
        assert_eq!(diagnostics(&mut ws, file), expected);
    }

    #[test]
    fn validity_type_guard_false_edge_keeps_null() {
        let mut ws = type_test_workspace();
        ws.def_file(
            "annotations/validity_guard.lua",
            r#"
---@meta
---@param value any
---@return TypeGuard<any>
---@return_cast value -NULL
---@[valid_guard]
function IsValid(value) end
---@param value any
---@return TypeGuard<Entity>
---@[valid_guard]
function live_entity(value) return IsValid(value) and isentity(value) end
"#,
        );
        ws.def_file(TYPE_TEST_PATH, ENTITY_TYPE_TEST);
        for predicate in ["IsValid", "live_entity"] {
            let file = ws.def_file(
                "lua/autorun/server/sv_validity_guard.lua",
                &type_test_source("NULL|string", predicate),
            );
            let expected =
                string_call_expected(&ws, file, &[(0, "(NULL|string)"), (1, "(NULL|string)")]);
            assert_eq!(diagnostics(&mut ws, file), expected, "{predicate}");
        }
    }

    #[test]
    fn exhaustive_type_guard_is_ingested_on_the_signature() {
        let attached = ENTITY_TYPE_TEST.replace(
            "---@return TypeGuard<Entity>
---@[exhaustive_type_guard]",
            "---@[exhaustive_type_guard]
---@return TypeGuard<Entity>",
        );
        for text in [ENTITY_TYPE_TEST, attached.as_str()] {
            let mut ws = type_test_workspace();
            ws.def_file(TYPE_TEST_PATH, text);
            let db = ws.analysis.compilation.get_db();
            let marked = db
                .get_signature_index()
                .iter()
                .filter(|(id, _)| crate::signature_is_exhaustive_type_guard(db, **id))
                .map(|(id, _)| *id)
                .collect::<Vec<_>>();
            assert_eq!(marked.len(), 1);
            let uses = crate::signature_attribute_uses(db, marked[0]).unwrap();
            assert_eq!(
                uses.iter()
                    .map(|attribute| attribute.id.get_name())
                    .collect::<Vec<_>>(),
                vec![crate::GMOD_ATTR_EXHAUSTIVE_TYPE_GUARD]
            );
        }
    }

    #[test]
    fn exhaustive_type_guard_attribute_edit_remove_and_revert_match_cold() {
        let mut warm = type_test_workspace();
        let predicate = warm.def_file(TYPE_TEST_PATH, ENTITY_TYPE_TEST);
        let uri = warm.analysis.get_uri(predicate).unwrap();
        let source = type_test_source("Player|string", "isentity");
        let path = "lua/autorun/server/sv_type_test_lifecycle.lua";
        let file = warm.def_file(path, &source);
        let unmarked = ENTITY_TYPE_TEST.replace("---@[exhaustive_type_guard]\n", "");
        for text in [
            Some(ENTITY_TYPE_TEST),
            Some(unmarked.as_str()),
            Some(ENTITY_TYPE_TEST),
            None,
            Some(ENTITY_TYPE_TEST),
        ] {
            if let Some(text) = text {
                warm.analysis
                    .update_file_by_uri(&uri, Some(text.to_string()));
            } else {
                warm.analysis.remove_file_by_uri(&uri).0.unwrap();
            }
            let mut cold = type_test_workspace();
            if let Some(text) = text {
                cold.def_file(TYPE_TEST_PATH, text);
            }
            let cold_file = cold.def_file(path, &source);
            let mismatches = if text == Some(ENTITY_TYPE_TEST) {
                vec![(1, "(Player|string)")]
            } else {
                vec![(0, "(Player|string)"), (1, "(Player|string)")]
            };
            let expected = string_call_expected(&cold, cold_file, &mismatches);
            assert_eq!(diagnostics(&mut cold, cold_file), expected, "cold {text:?}");
            assert_eq!(diagnostics(&mut warm, file), expected, "warm {text:?}");
        }
    }

    #[test]
    fn negative_exact_nominal_names_track_subclass_add_delete_and_reopen() {
        let source = r#"
---@param value F1Parent|F1Other
local function notparent(value) return type(value) ~= 'F1Parent' end
---@param value F1Parent|F1Other
local function multireturn(value)
    if type(value) == 'F1Parent' then return false end
    return true
end
---@param value F1Parent|F1Other
local function direct(value) if type(value) ~= 'F1Parent' then value:OtherOnly() end end
---@param value F1Parent|F1Other
local function helper(value) if notparent(value) then value:OtherOnly() end end
---@param value F1Parent|F1Other
local function multi(value) if multireturn(value) then value:OtherOnly() end end
"#;
        let path = "lua/autorun/server/sv_nominal_lifecycle.lua";
        let mut warm = exact_name_workspace(false);
        let file = warm.def_file(path, source);
        let mut subclass_uri = None;
        for present in [false, true, false, true] {
            if present {
                let child = warm.def_file("lua/includes/nominal_child.lua", EXACT_NAME_CHILD);
                subclass_uri = Some(warm.analysis.get_uri(child).unwrap());
            } else if let Some(uri) = &subclass_uri {
                warm.analysis.remove_file_by_uri(uri).0.unwrap();
            }
            let mut cold = exact_name_workspace(present);
            let cold_file = cold.def_file(path, source);
            let expected = if present {
                exact_name_expected(&cold, cold_file, "F1Parent")
            } else {
                Vec::new()
            };
            assert_eq!(
                exact_name_diagnostics(&mut cold, cold_file),
                expected,
                "cold {present}"
            );
            assert_eq!(
                exact_name_diagnostics(&mut warm, file),
                expected,
                "warm {present}"
            );
        }
    }

    #[test]
    fn nominal_false_edge_retracts_when_a_subclass_with_another_runtime_name_is_added() {
        let mut warm = workspace();
        warm.def_file(PREDICATE_PATH, PREDICATE);
        let path = "lua/vgui/prop_vectorcolor.lua";
        let file = warm.def_file(path, SOURCE);
        let subclass_path = "lua/includes/custom_vector.lua";
        let subclass = "---@class CustomVector: Vector\n";
        let mut subclass_uri = None;
        for present in [false, true, false, true] {
            if present {
                let subclass_file = warm.def_file(subclass_path, subclass);
                subclass_uri = Some(warm.analysis.get_uri(subclass_file).unwrap());
            } else if let Some(uri) = &subclass_uri {
                warm.analysis.remove_file_by_uri(uri).0.unwrap();
            }
            let mut cold = workspace();
            cold.def_file(PREDICATE_PATH, PREDICATE);
            if present {
                cold.def_file(subclass_path, subclass);
            }
            let cold_file = cold.def_file(path, SOURCE);
            let expected = expected(&cold, cold_file, !present);
            assert_eq!(
                diagnostics(&mut cold, cold_file),
                expected,
                "cold {present}"
            );
            assert_eq!(diagnostics(&mut warm, file), expected, "warm {present}");
        }
    }
}

#[cfg(test)]
mod test {
    use std::{ops::Deref, sync::Arc};

    use glua_parser::{LuaAstNode, LuaTableField};
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    use crate::{DiagnosticCode, Emmyrc, LuaMemberId, LuaType, LuaTypeCache, VirtualWorkspace};

    /// Calling a module whose `__call` metamethod takes the module first
    /// passes the arguments after it: the module is not the first argument.
    #[test]
    fn a_table_given_a_callable_metatable_passes_as_a_function() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local reader = { read = function(text) return text end }
            local meta = { __call = function(self, text) return text end }
            codec = { deserialize = setmetatable(reader, meta) }
            pcall(codec.deserialize, "x")
            "#,
        ));
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local reader = { read = function(text) return text end }
            codec = { deserialize = setmetatable(reader, { __mode = "k" }) }
            pcall(codec.deserialize, "x")
            "#,
        ));
    }

    #[test]
    fn a_field_filled_from_a_param_guessed_by_name_is_not_a_mismatch() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = crate::Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def("---@meta\n---@class CUserCmd\n---@class Entity\n");
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local Command = {}
            function Command:setOpposite(cmd) self.opposite = cmd end
            function Command:run() return string.lower(self.opposite or "") end
            "#,
        ));
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local Command = {}
            ---@param cmd CUserCmd
            function Command:setOpposite(cmd) self.opposite = cmd end
            function Command:run() return string.lower(self.opposite or "") end
            "#,
        ));
    }

    #[test]
    fn a_realm_test_that_never_holds_picks_the_fallback() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = crate::Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def(
            "---@meta\n---@type integer\nFLAG_A = 1\n---@type integer\nFLAG_B = 2\n---@param flags integer[]\nfunction takes_flags(flags) end\n",
        );
        for (path, condition) in [
            ("lua/autorun/client/flags.lua", "SERVER"),
            ("lua/autorun/server/flags.lua", "CLIENT"),
        ] {
            assert!(ws.check_file_for(
                DiagnosticCode::ParamTypeMismatch,
                path,
                &format!("takes_flags({condition} and {{FLAG_A}} or {{FLAG_A, FLAG_B}})"),
            ));
            assert!(!ws.check_file_for(
                DiagnosticCode::ParamTypeMismatch,
                path,
                &format!("takes_flags({condition} and {{FLAG_A}} or {{\"a\"}})"),
            ));
        }
    }

    #[test]
    fn a_callable_module_checks_its_arguments_against_the_call_operator() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Buffer

            ---@class BufferModule
            ---@operator call(string|table): Buffer
            local BufferModule = {}
            setmetatable(BufferModule, {
                __call = function(_, data, little_endian) return {} end,
            })

            ---@type boolean?
            local little_endian
            local buffer = BufferModule("data", little_endian)
        "#
        ));
    }

    /// `---@operator call: T` lists no parameters: the call's arguments are
    /// unconstrained, not absent.
    #[test]
    fn a_call_operator_without_a_parameter_list_accepts_any_arguments() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::RedundantParameter,
            r#"
            ---@class Delta

            ---@class DeltaModule
            ---@operator call: Delta
            local DeltaModule = {}

            local delta = DeltaModule(5)
        "#
        ));
    }

    /// `icon` reaches the call either truthy or through the `anywayicon` arm,
    /// where it is still the whole unknown parameter: never a proven `nil`.
    #[test]
    fn a_compound_condition_on_an_unknown_argument_leaves_it_unknown() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class IMaterial
            ---@class ConVar
            ---@return integer
            function ConVar:GetInt() end

            ---@param name string
            ---@return ConVar
            function GetConVar(name) end

            ---@param name string
            ---@return IMaterial
            function Material(name) end

            local M = {}
            function M.DrawBar(icon, anywayicon)
                if (icon and GetConVar("cl_icons"):GetInt() == 1 or anywayicon == true) then
                    local material = Material(icon)
                end
            end
        "#
        ));
    }

    /// Each fallback assigns an `any` value, so past the `if` `amount` is that
    /// value or the truthy original: never the `nil|false` the branch began with.
    #[test]
    fn a_fallback_assigned_from_an_any_value_is_not_nil_or_false() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param value number
            ---@param decimals? number
            ---@return number
            function math.Round(value, decimals) end

            ---@param x any
            local function T1(x, amount)
                if not amount then
                    amount = x
                end
                return math.Round(amount)
            end

            ---@param x any
            local function T2(x, amount)
                if not amount then
                    amount = x or 1
                end
                return math.Round(amount)
            end

            ---@param x any
            local function T3(x, amount)
                if not amount then
                    amount = x and x or 1
                end
                return math.Round(amount)
            end
        "#
        ));
    }

    #[test]
    fn test_union_containing_any_is_not_a_param_mismatch() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param armor number
            local function SetArmor(armor) end

            ---@type any|boolean|table
            local stored
            SetArmor(stored)
        "#
        ));
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param armor number
            local function SetArmor(armor) end

            ---@type boolean|table
            local stored
            SetArmor(stored)
        "#
        ));
    }

    #[test]
    fn test_issue_216() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@alias F1 fun(x: integer):integer
            do
                ---@type F1
                local test = function(x) return x + 1 end

                test("wrong type")
            end
        "#
        ));
    }

    #[test]
    fn issue_40_callback_return_type_mismatch_is_reported() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string
            local function accepts_string_callback(callback) end

            ---@return number
            local function returns_number()
                return 1
            end

            accepts_string_callback(returns_number)
            "#
        ));
    }

    #[test]
    fn callback_multi_return_type_mismatch_is_reported() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string, number
            local function accepts_string_number_callback(callback) end

            ---@return string
            ---@return boolean
            local function returns_string_boolean()
                return "value", true
            end

            accepts_string_number_callback(returns_string_boolean)
            "#
        ));
    }

    #[test]
    fn issue_47_multi_return_expansion_uses_positional_types() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param ok boolean
            ---@param msg string
            local function take(ok, msg) return ok, msg end

            ---@return boolean, string
            local function producer() return true, "x" end

            local direct = take(producer())
            local protected = take(pcall(producer))
            local ok, msg = producer()
            local positional = take(ok, msg)
            local truncated = take((producer()), "x")

            ---@param prefix integer
            ---@param ok boolean
            ---@param msg string
            local function take_three(prefix, ok, msg) return prefix, ok, msg end

            local prefixed = take_three(1, producer())

            ---@class Vector
            ---@class Angle

            ---@return Vector, Angle
            local function local_to_world() end

            ---@param value Vector
            local function take_vector(value) return value end

            local vector = take_vector(local_to_world())
            "#,
        ));
    }

    #[test]
    fn issue_47_multi_return_expansion_reports_first_slot_mismatch() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param ok boolean
            ---@param msg string
            local function take(ok, msg) end

            ---@return number, string
            local function producer() return 1, "x" end

            take(producer())
            "#,
        ));
    }

    #[test]
    fn issue_47_multi_return_expansion_reports_later_slot_mismatch() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param ok boolean
            ---@param msg string
            local function take(ok, msg) end

            ---@return boolean, table
            local function producer() return true, {} end

            take(producer())
            "#,
        ));
    }

    #[test]
    fn callback_with_fewer_params_and_compatible_return_is_accepted() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(value: string): string
            local function accepts_string_callback(callback) end

            ---@return string
            local function returns_string()
                return "value"
            end

            accepts_string_callback(returns_string)
            "#
        ));
    }

    #[test]
    fn callback_expected_variadic_return_accepts_no_results() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string...
            local function accepts_string_results(callback) end

            local function returns_nothing() end

            accepts_string_results(returns_nothing)
            "#
        ));
    }

    #[test]
    fn callback_actual_variadic_return_does_not_satisfy_required_result() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string
            local function accepts_required_string(callback) end

            ---@return string ...
            local function maybe_returns_strings() end

            accepts_required_string(maybe_returns_strings)
            "#
        ));
    }

    #[test]
    fn callback_never_return_is_accepted_for_required_result() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string
            local function accepts_string_callback(callback) end

            ---@return never
            local function never_returns() end

            accepts_string_callback(never_returns)
            "#
        ));
    }

    #[test]
    fn callback_missing_required_return_is_reported() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string
            local function accepts_string_callback(callback) end

            local function returns_nothing() end

            accepts_string_callback(returns_nothing)
            "#
        ));
    }

    #[test]
    fn callback_extra_finite_return_is_accepted() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string
            local function accepts_string_callback(callback) end

            ---@return string
            ---@return number
            local function returns_string_number()
                return "value", 1
            end

            accepts_string_callback(returns_string_number)
            "#
        ));
    }

    #[test]
    fn callback_void_return_contracts_are_compatible() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun()
            local function accepts_void_callback(callback) end

            local function returns_nothing() end

            accepts_void_callback(returns_nothing)
            "#
        ));
    }

    #[test]
    fn callback_void_contract_ignores_actual_results() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun()
            local function accepts_void_callback(callback) end

            ---@return string
            local function returns_string()
                return "value"
            end

            accepts_void_callback(returns_string)
            "#
        ));
    }

    #[test]
    fn callback_return_uses_matching_actual_overload() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): string
            local function accepts_string_callback(callback) end

            ---@overload fun(): string
            ---@return number
            local function returns_by_overload()
                return 1
            end

            accepts_string_callback(returns_by_overload)
            "#
        ));
    }

    #[test]
    fn test_mutual_alias_type_check_does_not_overflow() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@alias AliasA AliasB
            ---@alias AliasB AliasA

            ---@param value string
            local function takesString(value) end

            ---@type AliasA
            local value

            takesString(value)
        "#
        ));
    }

    #[test]
    fn test_correlated_overload_params_narrow_after_body_normalization() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param value number
            local function takesNumber(value) end

            ---@return number
            local function findIndex() end

            ---@param value any
            ---@return TypeGuard<string>
            function isstring(value) end

            ---@overload fun(slot: string)
            ---@overload fun(slot: nil, name: string)
            ---@param slot number
            ---@param name string
            local function wrapper(slot, name)
                if isstring(slot) and not name then
                    name = slot
                    slot = findIndex()
                elseif not slot and isstring(name) then
                    slot = findIndex()
                end

                takesNumber(slot)
            end

            wrapper(1, "Age")
            wrapper("Age")
            wrapper(nil, "Age")
            "#
        ));
    }

    #[test]
    fn test_overload_param_string_slot_without_normalization_still_reports() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param value number
            local function takesNumber(value) end

            ---@overload fun(slot: string)
            ---@param slot number
            local function wrapper(slot)
                takesNumber(slot)
            end

            wrapper(1)
            wrapper("Name")
            "#
        ));
    }

    #[test]
    fn test_dtvar_string_slot_with_name_still_reports() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@overload fun(type: string, name: string)
            ---@overload fun(type: string, slot: nil, name: string)
            ---@param type string
            ---@param slot number
            ---@param name string
            local function DTVar(type, slot, name) end

            DTVar("Float", "bad", "Name")
            "#
        ));
    }

    #[test]
    fn test_correlated_overload_params_forward_to_colon_method_dot_call() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Entity
            local Entity = {}

            ---@overload fun(type: string, name: string)
            ---@overload fun(type: string, slot: nil, name: string)
            ---@param type string
            ---@param slot number
            ---@param name string
            function Entity:DTVar(type, slot, name) end

            ---@return number
            local function findIndex() end

            ---@param value any
            ---@return TypeGuard<string>
            function isstring(value) end

            ---@overload fun(type: string, name: string, extended?: table)
            ---@param type string
            ---@param slot number
            ---@param name string
            ---@param extended? table
            function Entity:NetworkVar(type, slot, name, extended)
                if isstring(slot) and (istable(name) or not name) then
                    extended = name
                    name = slot
                    slot = findIndex()
                elseif not slot and isstring(name) then
                    slot = findIndex()
                end

                self.DTVar(self, type, slot, name)
            end

            Entity:NetworkVar("Float", 1, "Age")
            Entity:NetworkVar("Float", "Age")
            "#
        ));
    }

    #[test]
    fn test_correlated_overload_params_forward_from_member_assigned_closure() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Entity
            local Entity = {}

            ---@overload fun(type: string, name: string)
            ---@overload fun(type: string, slot: nil, name: string)
            ---@param type string
            ---@param slot number
            ---@param name string
            function Entity:DTVar(type, slot, name) end

            ---@return number
            local function FindUnusedIndex() end

            ---@param value any
            ---@return TypeGuard<string>
            function isstring(value) end

            ---@param value any
            ---@return TypeGuard<table>
            function istable(value) end

            ---@overload fun(type: string, name: string, extended?: table)
            ---@param ent Entity
            ---@param typename string
            ---@param index number
            ---@param name string
            ---@param other_data? table
            Entity.NetworkVar = function(ent, typename, index, name, other_data)
                if isstring(index) and (istable(name) or not name) then
                    other_data = name
                    name = index
                    index = FindUnusedIndex()
                elseif not index and isstring(name) then
                    index = FindUnusedIndex()
                end

                ent.DTVar(ent, typename, index, name)
            end
            "#
        ));
    }

    #[test]
    fn test_correlated_overload_truthiness_prunes_doc_true_false_branch() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param value true
            local function takesTrue(value) end

            ---@overload fun(flag: true)
            ---@param flag false
            local function wrapper(flag)
                if not flag then
                    return
                end

                takesTrue(flag)
            end

            wrapper(true)
            wrapper(false)
            "#
        ));
    }

    #[test]
    fn test_correlated_overload_truthiness_keeps_boolean_union_flowing() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param value boolean
            local function takesBoolean(value) end

            ---@return any|boolean
            local function getFlag() end

            ---@overload fun(flag: boolean)
            ---@param flag nil
            local function wrapper(flag)
                if not flag then
                    return
                end

                takesBoolean(flag)
            end

            wrapper(getFlag())
            "#
        ));
    }

    #[test]
    fn test_issue_82() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@generic F: function
            ---@param _a F|integer
            ---@param _b? F
            ---@return F
            function foo(_a, _b)
                return _a
            end
            foo(function() end)
        "#
        ));
    }

    #[test]
    fn test_issue_75() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local a, b = pcall(string.rep, "a", "w")
        "#
        ));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local a, b = pcall(string.rep, "a", 10000)
        "#
        ));
    }

    #[test]
    fn test_numeric_alias_union_is_compatible_with_number_param() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@alias BUTTON_CODE number

            ---@param code number
            local function isDown(code) end

            ---@type BUTTON_CODE|number
            local key

            isDown(key)
            "#
        ));
    }

    #[test]
    fn test_pcall_variadic_generic_accepts_class_arg_from_unresolved_callable() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Entity

            ---@type table[]
            local indicators = {}

            ---@param vehicle Entity
            local function ResetHUDForVehicle(vehicle)
                for _, indicator in ipairs(indicators) do
                    if indicator.getValue then
                        pcall(indicator.getValue, vehicle)
                    end
                end
            end
        "#
        ));
    }

    #[test]
    fn test_required_table_field_assigned_from_reused_unresolved_local_is_not_nil() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Vector

            ---@class HullTrace
            ---@field start Vector
            ---@field endpos Vector

            ---@param trace HullTrace
            function TraceHull(trace) end

            local pos
            local traceData = {}

            local function Fire(params)
                pos = params.pos
                traceData.start = pos
                traceData.endpos = pos
                TraceHull(traceData)
            end
        "#
        ));
    }

    #[test]
    fn test_required_table_field_assigned_explicit_nil_still_mismatches() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Vector

            ---@class HullTrace
            ---@field start Vector
            ---@field endpos Vector

            ---@param trace HullTrace
            function TraceHull(trace) end

            local traceData = {}
            traceData.start = nil
            traceData.endpos = nil
            TraceHull(traceData)
        "#
        ));
    }

    #[test]
    fn test_required_table_field_assigned_known_wrong_type_still_mismatches() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Vector

            ---@class HullTrace
            ---@field start Vector
            ---@field endpos Vector

            ---@param trace HullTrace
            function TraceHull(trace) end

            local traceData = {}
            traceData.start = "wrong"
            traceData.endpos = "wrong"
            TraceHull(traceData)
        "#
        ));
    }

    #[test]
    fn an_optional_param_after_an_expanded_pack_leaves_the_pack_required() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.strict.allow_nullable_as_non_nullable = false;
        ws.update_emmyrc(emmyrc);
        for (call, accepted) in [
            ("wrapped(1, 2)", true),
            ("wrapped(1, 2, nil)", true),
            ("wrapped(1, nil, 'x')", false),
        ] {
            let code = format!(
                r#"
                ---@generic T
                ---@param cb fun(...: T...)
                ---@return fun(...: T..., tail?: string)
                local function wrap(cb) end
                ---@param a integer
                ---@param b integer
                local function two(a, b) end
                local wrapped = wrap(two)
                {call}
                "#
            );
            assert_eq!(
                ws.check_code_for(DiagnosticCode::ParamTypeMismatch, &code),
                accepted,
                "{call}"
            );
        }
    }

    #[test]
    fn a_defaulted_param_accepts_nil_and_still_checks_other_values() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.strict.allow_nullable_as_non_nullable = false;
        ws.update_emmyrc(emmyrc);
        let calls = |call: &str| {
            format!(
                r#"
                ---@class Popup
                local Popup = {{}}
                ---@param title string = "Message"
                ---@param count number
                function Popup:Show(title, count) end
                ---@generic T
                ---@param title string = "Message"
                ---@param value T
                ---@return T
                function Popup.Ask(title, value) end
                ---@param title string?
                ---@param count number?
                ---@param rows table?
                local function show(title, count, rows) {call} end
                "#
            )
        };
        for (call, accepted) in [
            ("Popup.Ask(nil, 1)", true),
            ("Popup.Ask({}, 1)", false),
            ("Popup:Show(title, 1)", true),
            ("Popup:Show(rows, 1)", false),
            ("Popup:Show(title, count)", false),
            ("Popup:Show(nil, 1)", true),
            ("Popup.Show(Popup, nil, 1)", true),
            ("Popup:Show({}, 1)", false),
            ("Popup:Show(nil, nil)", false),
        ] {
            assert_eq!(
                ws.check_code_for(DiagnosticCode::ParamTypeMismatch, &calls(call)),
                accepted,
                "{call}"
            );
        }
    }

    #[test]
    fn a_default_edited_in_another_file_changes_whether_nil_is_accepted() {
        let mut ws = VirtualWorkspace::new();
        let declaration = "---@param title string = \"Message\"\nfunction Popup(title) end\n";
        ws.def_file("popup.lua", declaration);
        let caller = ws.def_file("caller.lua", "Popup(nil)\n");
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let mut mismatches = |text: &str| {
            ws.def_file("popup.lua", text);
            let code = Some(NumberOrString::String(
                DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
            ));
            ws.analysis
                .diagnose_file(caller, CancellationToken::new())
                .unwrap_or_default()
                .into_iter()
                .filter(|diagnostic| diagnostic.code == code)
                .count()
        };
        assert_eq!(mismatches(declaration), 0);
        assert_eq!(mismatches(&declaration.replace(" = \"Message\"", "")), 1);
        assert_eq!(mismatches(declaration), 0);
    }

    #[test]
    fn issue_54_default_after_type_is_checked_when_present() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::AssignTypeMismatch,
            r#"
            ---@class DefaultAfterType
            ---@field force number=1000
            ---@field other string

            ---@param value DefaultAfterType
            local function takes_default(value) end

            takes_default({ force = "wrong", other = "ok" })
            "#
        ));
    }

    #[test]
    fn issue_54_default_before_type_is_checked_when_present() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::AssignTypeMismatch,
            r#"
            ---@class DefaultBeforeType
            ---@field force=1000 number
            ---@field other string

            ---@param value DefaultBeforeType
            local function takes_default(value) end

            takes_default({ force = "wrong", other = "ok" })
            "#
        ));
    }

    #[test]
    fn stable_table_field_expression_overrides_stale_aggregate_member_cache() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class Vector

            ---@return Vector
            local function make_vector() end

            ---@class HullTrace
            ---@field start Vector

            ---@param trace HullTrace
            local function TraceHull(trace) end

            local spos = make_vector()
            TraceHull({ start = spos })
            "#,
        );

        let (start_member_id, live_spos_type) = {
            let semantic_model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("expected semantic model");
            let start_field = semantic_model
                .get_root()
                .descendants::<LuaTableField>()
                .find(|field| field.syntax().text().to_string().contains("start = spos"))
                .expect("expected start table field");
            let value_expr = start_field
                .get_value_expr()
                .expect("expected start field value");
            let live_spos_type = semantic_model
                .infer_expr(value_expr)
                .expect("expected stable spos inference");

            (
                LuaMemberId::new(start_field.get_syntax_id(), file_id),
                live_spos_type,
            )
        };

        assert_eq!(ws.humanize_type(live_spos_type), "Vector");
        ws.get_db_mut().get_type_index_mut().force_bind_type(
            start_member_id.into(),
            LuaTypeCache::InferType(LuaType::Nil),
        );

        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::ParamTypeMismatch);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let mismatches = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
                    ))
            })
            .collect::<Vec<_>>();

        assert!(
            mismatches.is_empty(),
            "live Vector field value should override stale nil aggregate: {mismatches:?}"
        );
    }

    #[test]
    fn contextual_inferred_table_field_type_matches_hover_fact() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Vector

            ---@class Entity

            ---@class HullTrace
            ---@field start Vector

            ---@param trace HullTrace
            local function TraceHull(trace) end

            ---@type Entity
            local owner
            local spos = owner:GetShootPos()
            TraceHull({ start = spos })
            "#
        ));
    }

    #[test]
    fn nested_live_table_field_expression_overrides_stale_aggregate_member_cache() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class Vector

            ---@return Vector
            local function make_vector() end

            ---@class NestedTrace
            ---@field position Vector

            ---@class HullTrace
            ---@field nested NestedTrace

            ---@param trace HullTrace
            local function TraceHull(trace) end

            local spos = make_vector()
            TraceHull({ nested = { position = spos } })
            "#,
        );

        let position_member_id = {
            let semantic_model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("expected semantic model");
            let position_field = semantic_model
                .get_root()
                .descendants::<LuaTableField>()
                .find(|field| {
                    field
                        .syntax()
                        .text()
                        .to_string()
                        .contains("position = spos")
                })
                .expect("expected nested position field");
            LuaMemberId::new(position_field.get_syntax_id(), file_id)
        };

        ws.get_db_mut().get_type_index_mut().force_bind_type(
            position_member_id.into(),
            LuaTypeCache::InferType(LuaType::Nil),
        );

        ws.analysis
            .diagnostic
            .enable_only(DiagnosticCode::ParamTypeMismatch);
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let mismatches = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
                    ))
            })
            .collect::<Vec<_>>();

        assert!(
            mismatches.is_empty(),
            "nested live Vector should override stale nil aggregate: {mismatches:?}"
        );
    }

    #[test]
    fn test_inferred_dynamic_table_field_before_assignment_is_lenient_by_default() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r##"
            util = {}

            ---@return table?
            function util.JSONToTable(s) end

            ---@return table
            local function read_table()
                return util.JSONToTable("") or {}
            end

            ---@param value string
            ---@return string
            local function first_char(value)
                return value
            end

            ---@param value string
            ---@return string
            local function translate(value)
                return value
            end

            local data = read_table()

            if first_char(data.text) == "#" then
                data.text = translate(data.text)
            end
        "##,
        ));
    }

    #[test]
    fn test_issue_85() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        ---@param a table | nil
        local function foo(a)
            a = a or {}
            _ = a.b
        end

        ---@param a table?
        local function _bar(a)
            a = a or {}
            _ = a.b
        end
        "#
        ));
    }

    #[test]
    fn test_issue_84() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        ---@param _a string[]
        local function bar(_a) end

        ---@param a? string[]?
        local function _foo(a)
            if not a then
                a = {}
            end

            bar(a)

            if not a then
                a = {}
            end

            bar(a)
        end
        "#
        ));
    }

    #[test]
    fn test_vararg_packed_table_matches_array_param() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param values string[]
            local function takes_array(values) end

            local function forward(...)
                local args = { ... }
                takes_array(args)
            end

            forward("a", "b")
            "#,
        ));
    }

    #[test]
    fn test_issue_83() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        ---@param _t table<any, string>
        local function foo(_t) end

        foo({})
        foo({'a'})
        foo({'a', 'b'})

        local a ---@type string[]
        foo(a)
        "#
        ));
    }

    #[test]
    fn test_issue_113() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@enum Baz
            local asd = {
                Foo = 0,
                Bar = 1,
                Baz = 2,
            }

            ---@param bob {a: Baz}
            function Foo(bob)
                return Bar(bob)
            end

            ---@param bob {a: Baz}
            function Bar(bob)
            end
        "#
        ));
    }

    #[test]
    fn test_issue_111() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        local Table = {}

        ---@param target table
        ---@param ... table
        ---@return table
        function Table.mergeInto(target, ...)
            -- Stuff
        end

        ---@param ... table
        ---@return table
        function Table.merge(...)
            return Table.mergeInto({}, ...)
        end
        "#
        ));
    }

    #[test]
    fn test_var_param_check() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
        ---@param target table
        ---@param ... table
        ---@return table
        function mergeInto(target, ...)
            -- Stuff
        end
        "#,
        );

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        mergeInto({}, 1)
        "#
        ));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        mergeInto({}, {}, {})
        "#
        ));
    }

    #[test]
    fn test_issue_102() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        ---@param _kind '' | 'Nr' | 'Ln' | 'Cul'
        function foo(_kind) end

        for _, kind in ipairs({ '', 'Nr', 'Ln', 'Cul' }) do
            foo(kind)
        end
        "#
        ));
    }

    #[test]
    fn test_issue_95() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        local range ---@type { [1]: integer, [2]: integer }

        table.sort(range)
        "#
        ));
    }

    #[test]
    fn test_method_members_do_not_cause_param_type_mismatch_for_table_literals() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "libraries/sh_cami.lua",
            r#"
            CAMI = {}

            ---@class CAMI_PRIVILEGE
            ---@field Name string
            ---@field MinAccess "'user'" | "'admin'" | "'superadmin'"
            ---@field Description string?
            local CAMI_PRIVILEGE = {}

            function CAMI_PRIVILEGE:HasAccess(actor, target)
                return true
            end

            ---@param privilege CAMI_PRIVILEGE
            function CAMI.RegisterPrivilege(privilege)
            end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            CAMI.RegisterPrivilege{
                Name = "DarkRP_SetLicense",
                MinAccess = "superadmin",
            }
            "#
        ));
    }

    #[test]
    fn test_method_members_are_not_type_checked_when_present_in_table_literals() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "libraries/sh_cami_present.lua",
            r#"
            CAMI_PRESENT = {}

            ---@class CAMI_PRESENT_PRIVILEGE
            ---@field Name string
            local CAMI_PRESENT_PRIVILEGE = {}

            function CAMI_PRESENT_PRIVILEGE:HasAccess(actor, target)
                return true
            end

            ---@param privilege CAMI_PRESENT_PRIVILEGE
            function CAMI_PRESENT.RegisterPrivilege(privilege)
            end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::AssignTypeMismatch,
            r#"
            CAMI_PRESENT.RegisterPrivilege{
                Name = "DarkRP_SetLicense",
                HasAccess = function(actor, target) return false end,
            }
            "#
        ));
    }

    #[test]
    fn test_subclass_documented_default_overrides_parent_required_field() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class ProbeDParent
            ---@field force number
            ---@field other string

            ---@class ProbeDChild : ProbeDParent
            ---@field force number=1000

            ---@param d ProbeDChild
            local function takes_child(d) end

            takes_child({ other = "ok" })
            "#
        ));
    }

    #[test]
    fn test_function_fields_still_cause_param_type_mismatch_when_missing() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class CAMI_PRIVILEGE
            ---@field Name string
            ---@field HasAccess fun(): boolean

            ---@param privilege CAMI_PRIVILEGE
            local function register_privilege(privilege)
            end

            register_privilege({
                Name = "DarkRP_SetLicense",
            })
            "#
        ));
    }

    #[test]
    fn inline_callback_return_type_mismatch_is_reported() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(): boolean
            local function register(callback) end

            register(function()
                return "not a boolean"
            end)
            "#
        ));
    }

    #[test]
    fn compatible_inline_callback_return_type_is_accepted() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(value: string): string
            local function register(callback) end

            register(function(value)
                return value
            end)
            "#
        ));
    }

    #[test]
    fn overloaded_inline_callback_uses_matching_overload() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param callback fun(value: number): boolean
            local function register(callback) end

            register(
                ---@overload fun(value: number): boolean
                ---@param value string
                ---@return string
                function(value)
                    return value
                end
            )
            "#,
        ));
    }

    #[test]
    fn test_function_field_return_type_is_checked_when_present() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class HandlerContract
            ---@field handler fun(): boolean

            ---@param contract HandlerContract
            local function register(contract)
            end

            register({
                handler = function()
                    return "not a boolean"
                end,
            })
            "#,
        ));
    }

    #[test]
    fn overloaded_function_field_uses_matching_overload() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class HandlerContract
            ---@field handler fun(value: number): boolean

            ---@param contract HandlerContract
            local function register(contract) end

            register({
                handler =
                    ---@overload fun(value: number): boolean
                    ---@param value string
                    ---@return string
                    function(value)
                        return value
                    end,
            })
            "#,
        ));
    }

    #[test]
    fn intersection_function_field_return_type_is_checked_when_present() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class HasHandler
            ---@field handler fun(): boolean

            ---@class Tagged
            ---@field tag string

            ---@param contract HasHandler & Tagged
            local function register(contract)
            end

            register({
                handler = function()
                    return "not a boolean"
                end,
                tag = "test",
            })
            "#,
        ));
    }

    #[test]
    fn test_compatible_function_field_return_type_is_accepted() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class HandlerContract
            ---@field handler fun(): boolean

            ---@param contract HandlerContract
            local function register(contract)
            end

            register({
                handler = function()
                    return true
                end,
            })
            "#,
        ));
    }

    #[test]
    fn test_issue_135() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        ---@alias A
        ---| "number" # A number

        ---@param a A
        local function f(a)
        end

        f("number")
        "#
        ));
    }

    #[test]
    fn test_colon_call_and_not_colon_define() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Test
            local Test = {}

            ---@param a string
            function Test.name(a)
            end

            Test:name()
        "#
        ));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Test
            local Test = {}

            ---@param ... any
            function Test.dots(...)
            end

            Test:dots("a", "b", "c")
        "#
        ));
    }

    #[test]
    fn test_issue_148() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local a = (''):format()
        "#
        ));
    }

    #[test]
    fn test_generic_dots_param() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local d = select(1, 1, 2, 3)
        "#
        ));
    }

    #[test]
    fn test_bool_as_type() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        --- @param _x string|true
        function foo(_x) end

        foo(true)
        "#
        ));
    }

    #[test]
    fn test_function() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param sorter function
            ---@return string[]
            local function getTableKeys(sorter)
                local keys = {}
                table.sort(keys, sorter)
                return keys
            end
        "#
        ));
    }

    #[test]
    fn test_table_array() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@generic K, V
                ---@param t table<K, V>
                ---@return table<V, K>
                local function revertMap(t)
                end

                ---@param arr any[]
                local function sortCallbackOfIndex(arr)
                    ---@type table<any, integer>
                    local indexMap = revertMap(arr)
                end
        "#
        ));
    }

    #[test]
    fn test_table_class() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@param t table
                local function bar(t)
                end

                ---@class D11.A

                ---@type D11.A|any
                local a

                bar(a)
        "#
        ));
    }

    #[test]
    fn test_table_1() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@param t table[]
                local function bar(t)
                end

                ---@type table|any
                local a

                bar(a)
        "#
        ));
    }

    #[test]
    fn test_pairs() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@diagnostic disable: missing-return
                ---@generic K, V
                ---@param t table<K, V> | V[] | {[K]: V}
                ---@return fun(tbl: any):K, std.NotNull<V>
                local function _pairs(t) end

                ---@class D10.A

                ---@type {[string]: D10.A, _id: D10.A}
                local a

                for k, v in _pairs(a) do
                end
        "#
        ));
    }

    #[test]
    fn test_issue_278() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        local a --- @type type|'callable'
        error(a)  -- expected `string` but found `(type|"callable")`
        "#
        ))
    }

    #[test]
    fn test_issue_696() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        local ty --- @type type|fun(x:any): boolean

        --- @param _ty fun(v:any):boolean
        local function validate(_ty) end

        if type(ty) == 'function' then
          validate(ty)
        end
        "#
        ));
    }

    #[test]
    fn test_4() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class D13.Meta
            ---@field __defineGet fun(self: self, key: string, f: fun(self: self): any)

            ---@class D13.Impl: D13.Meta
            local impl = {}

            impl:__defineGet("value", function(self)
                return 1
            end)

            "#
        ));
    }

    #[test]
    fn test_issue_286() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                local a --- @type boolean
                local b --- @type integer?
                local c = a and b or nil
                -- type of c is (nil|true), should be (integer|nil)
                local d = a and b
                -- type of d is (boolean|nil), should be (false|integer|nil)

                ---@param p integer?
                local function f1(p)
                end
                f1(c)

                ---@param p false|integer|nil
                local function f2(p)
                end
                f2(d)
        "#
        ));
    }

    #[test]
    fn test_issue_287() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@param a table
                local function f(a)
                end

                ---@type table?
                local a
                a = a or {}

                f(a)
        "#
        ));
    }

    #[test]
    fn test_issue_336() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            --- @param b string
            --- @param c? boolean
            --- @param d? string
            --- @overload fun(b: string, d: string)
            function foo(b, c, d) end

            foo('number', true)
        "#
        ));
    }

    #[test]
    fn test_issue_348() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                local a --- @type type|'a'
                string.len(a)
        "#
        ));
    }

    #[test]
    fn test_super() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class py.ETypeMeta

                ---@class py.Vector3: py.ETypeMeta
                ---@class py.FVector3: py.ETypeMeta

                ---@alias Point.HandleType py.FVector3

                ---@class py.Point: py.Vector3

                ---@param point py.Point
                local function test(point)
                end

                ---@type Point.HandleType
                local handle

                test(handle)
        "#
        ));
    }

    #[test]
    fn test_union_type() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class py.Area
            ---@class py.RecArea: py.Area
            ---@class py.CirArea: py.Area

            ---@param a py.Area
            local function test(a)
            end

            ---@type py.RecArea | py.CirArea
            local a

            test(a)
        "#
        ));
    }

    #[test]
    fn test_super_1() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class py.SlotType: integer

                ---@param a py.SlotType
                local function test(a)
                end

                ---@type 0|1
                local a

                test(a)
        "#
        ));
    }

    #[test]
    fn test_alias_union_enum() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@alias EventType
                ---| GlobalEventType
                ---| UIEventType

                ---@enum UIEventType
                local UIEventType = {
                    ['UI_CREATE'] = "ET_UI_PREFAB_CREATE_EVENT",
                    ['UI_DELETE'] = "ET_UI_PREFAB_DEL_EVENT",
                }

                ---@enum GlobalEventType
                local GlobalEventType = {
                    ['GAME_INIT'] = "ET_GAME_INIT",
                    ['GAME_PAUSE'] = "ET_GAME_PAUSE",
                }

                ---@param event_name string
                local function get_py_event_name(event_name)
                end

                ---@param a EventType
                local function test(a)
                    get_py_event_name(a)
                end

        "#
        ));
    }

    #[test]
    fn test_alias_union_enum_2() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@alias EventType
                ---| GlobalEventType
                ---| UIEventType

                ---@enum UIEventType
                local UIEventType = {
                    ['UI_CREATE'] = "ET_UI_PREFAB_CREATE_EVENT",
                    ['UI_DELETE'] = "ET_UI_PREFAB_DEL_EVENT",
                }

                ---@enum GlobalEventType
                local GlobalEventType = {
                    ['GAME_INIT'] = 1,
                    ['GAME_PAUSE'] = "ET_GAME_PAUSE",
                }

                ---@param event_name string
                local function get_py_event_name(event_name)
                end

                ---@param a EventType
                local function test(a)
                    get_py_event_name(a)
                end

        "#
        ));
    }

    #[test]
    fn test_empty_class() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class D4.A: table<integer, string>

                ---@param lua_conf D4.A
                local function enable_global_lua_trigger(lua_conf) end

                ---@return { on_event: fun(trigger: table,  actor, data), [integer]: string }
                function new_global_trigger() end

                local a = new_global_trigger()

                enable_global_lua_trigger(a)
        "#
        ));
    }

    #[test]
    fn test_super_and_enum_1() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@enum AbilityType
                local AbilityType = {
                    HIDE   = 0,
                    NORMAL = 1,
                    COMMON = 2,
                    HERO   = 3,
                }
                ---@class py.AbilityType: integer

                ---@param ability_type py.AbilityType
                local function a(ability_type) end

                ---@param type AbilityType
                local function get(type)
                    local py_list = a(type)
                end
        "#
        ));
    }

    #[test]
    fn test_super_and_enum_2() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@enum AbilityType
                local AbilityType = {
                    HIDE   = "a",
                    NORMAL = 1,
                    COMMON = 2,
                    HERO   = 3,
                }
                ---@class py.AbilityType: integer

                ---@param ability_type py.AbilityType
                local function a(ability_type) end

                ---@param type AbilityType
                local function get(type)
                    local py_list = a(type)
                end
        "#
        ));
    }

    #[test]
    fn test_generic_array() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class LocalTimer

            ---@generic V
            ---@param list V[]
            ---@return integer
            local function sort(list) end

            ---@type { need_sort: true?, [integer]: LocalTimer }
            local queue = {}
            sort(queue)
        "#
        ));
    }

    #[test]
    fn test_function_union() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class (partial) D21.A
                local M

                ---@alias EventType
                ---| GlobalEventType
                ---| UIEventType

                ---@enum UIEventType
                local UIEventType = {
                    ['UI_CREATE'] = "ET_UI_PREFAB_CREATE_EVENT",
                }
                ---@enum GlobalEventType
                local GlobalEventType = {
                    ['GAME_INIT'] = "ET_GAME_INIT",
                }

                ---@param event_type EventType
                function M:event(event_type)
                end

                ---@class (partial) D21.A
                ---@field event fun(self: self, event: "游戏-初始化")

                ---@param p string
                local function test(p)
                    M:event(p)
                end
        "#
        ));
    }

    #[test]
    fn test_function_union_2() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class (partial) D21.A
                local M

                ---@alias EventType
                ---| GlobalEventType
                ---| UIEventType

                ---@enum UIEventType
                local UIEventType = {
                    ['UI_CREATE'] = "ET_UI_PREFAB_CREATE_EVENT",
                }
                ---@enum GlobalEventType
                local GlobalEventType = {
                    ['GAME_INIT'] = "ET_GAME_INIT",
                }

                ---@param event_type EventType
                function M:event(event_type)
                end

                ---@class (partial) D21.A
                ---@field event fun(self: self, event: "游戏-初始化")

                ---@param p EventType
                local function test(p)
                    M:event(p)
                end
        "#
        ));
    }

    #[test]
    fn partial_class_optional_field_refinement_is_optional_in_structural_check() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@class (partial) Request
            ---@field url string
            ---@field headers table

            ---@meta
            ---@class (partial) Request
            ---@field headers? table
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param request Request
            local function send(request) end

            send({ url = "https://example.invalid" })
            "#
        ));
    }

    #[test]
    fn partial_class_required_duplicate_field_remains_required() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@class (partial) Request
            ---@field url string
            ---@field headers table

            ---@meta
            ---@class (partial) Request
            ---@field headers table
            "#,
        );

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param request Request
            local function send(request) end

            send({ url = "https://example.invalid" })
            "#
        ));
    }

    #[test]
    fn partial_class_optional_field_refinement_still_checks_present_value_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@meta
            ---@class (partial) Request
            ---@field url string
            ---@field headers table

            ---@meta
            ---@class (partial) Request
            ---@field headers? table
            "#,
        );

        assert!(!ws.check_code_for(
            DiagnosticCode::AssignTypeMismatch,
            r#"
            ---@param request Request
            local function send(request) end

            send({ url = "https://example.invalid", headers = 1 })
            "#
        ));
    }

    #[test]
    fn test_function_union_meta() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.analysis.emmyrc.as_ref().clone();
        emmyrc.strict.meta_override_file_define = false;
        ws.analysis.update_config(Arc::new(emmyrc));

        ws.def(
            r#"
                ---@meta
                ---@class (partial) D21.A
                ---@field event fun(self: self, event: "游戏-初始化")
            "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class (partial) D21.A
                local M

                ---@alias EventType
                ---| GlobalEventType
                ---| UIEventType

                ---@enum UIEventType
                local UIEventType = {
                    ['UI_CREATE'] = "ET_UI_PREFAB_CREATE_EVENT",
                }
                ---@enum GlobalEventType
                local GlobalEventType = {
                    ['GAME_INIT'] = "ET_GAME_INIT",
                }

                ---@param event_type EventType
                function M:event(event_type)
                end

                ---@param p EventType
                local function test(p)
                    M:event(p)
                end
        "#
        ));
    }

    #[test]
    fn test_function_self() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class D23.A

                ---@generic Extends: string
                ---@param init? fun(self: self, super: Extends)
                local function extends(init)
                end

                ---@generic Super: string
                ---@param super? `Super`
                ---@param superInit? fun(self: D23.A, super: Super, ...)
                local function declare(super, superInit)
                    extends(superInit)
                end
        "#
        ));
    }

    #[test]
    fn test_self_1() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "1.lua",
            r#"
                ---@class D31.A
                local A = {}

                ---@param ... any
                ---@return any, any, any, any
                function A:execute(...)
                end

                return A
            "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local A = require("1")

            ---@class D31.B
            local B = {}

            function B:__init()
                self.originalExecute = A.execute
                A.execute = function(trg, ...)
                    self.originalExecute(trg, ...)
                end
            end
        "#
        ));
    }

    #[test]
    fn test_flow_alias() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.analysis.get_emmyrc().deref().clone();
        emmyrc.strict.array_index = false;
        ws.analysis.update_config(Arc::new(emmyrc));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class Trigger
                ---@alias Trigger.CallBack fun(trg: Trigger, ...): any, any, any, any

                ---@param callback Trigger.CallBack
                local function event(callback)
                end

                local function core_subscribe(...)
                    ---@type Trigger.CallBack
                    local callback
                    local nargs = select('#', ...)
                    if nargs == 1 then
                        callback = ...
                    elseif nargs > 1 then
                        extra_args = { ... }
                        callback = extra_args[nargs]
                    end

                    local b = event(callback)
                end
        "#
        ));
    }

    #[test]
    fn test_issue_487() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param start string
            ---@return boolean
            function string:startswith(start)
                return self:sub(1, #start) == start
            end
        "#
        ));
    }

    #[test]
    fn test_int() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param count integer
            local function loop_count(count)
            end

            loop_count(45 / 3)
        "#
        ));
    }

    #[test]
    fn test_int_to_alias() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.analysis.get_emmyrc().deref().clone();
        emmyrc.strict.doc_base_const_match_base_type = true;
        ws.analysis.update_config(Arc::new(emmyrc));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@alias IdAlias
                ---| 311000001
                ---| 311000002

                ---@param id IdAlias
                local function f(id)
                end

                ---@type integer
                local a
                f(a)
        "#
        ));
    }

    #[test]
    fn test_enum_value_matching() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.analysis.get_emmyrc().deref().clone();
        emmyrc.strict.doc_base_const_match_base_type = true;
        ws.analysis.update_config(Arc::new(emmyrc));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@enum SlotType
                local SlotType = {
                    bag = 0,
                    item = 1,
                }

                ---@enum ConstSlotType
                local ConstSlotType = {
                    ['NOT_IN_BAG'] = -1,
                    ['PKG'] = 0,
                    ['BAR'] = 1,
                }

                ---@param type ConstSlotType
                local function get_item_by_slot(type)
                end

                ---@param field SlotType
                local function bind_unit_slot(field)
                    get_item_by_slot(field)
                end"#
        ));
    }

    #[test]
    fn test_enum_value_matching_2() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@enum DamageType
                local DamageType = {
                    ['物理'] = "物理",
                }
                for _, damageType in pairs(DamageType) do end
            "#
        ));
    }

    #[test]
    fn test_super_type_match() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class UnitKey: integer

                ---@alias IdAlias
                ---| 10101

                ---@param key IdAlias
                local function get(key)
                end

                ---@type UnitKey
                local key

                get(key)
            "#
        ));
    }

    #[test]
    fn test_self() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class test
                local A

                function A:stop()
                end

                local stop = A.stop
                stop(A)
            "#
        ));
    }

    #[test]
    fn test_generic_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                ---@class ObserverParams<T>
                ---@field next fun(value: T)
                ---@field errorResume? fun(error: any)


                ---@class Observer<T>
                local Observer = {}

                ---@param observer ObserverParams<T>
                function Observer:subscribe(observer)
                end
        "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@type Observer<number>
            local observer

            observer:subscribe({
                next = function(value)
                    print(value)
                end
            })
            "#
        ));
    }

    #[test]
    fn test_issue_573() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                --- @class A
                --- @field [integer] string
                --- @field data any

                --- @param a string[]
                function takesArray(a) end
            "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                takesArray({} --[[@as A]])
            "#
        ));
    }

    #[test]
    fn test_issue_574() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                --- @param x { y: integer } & { z: string }
                function foo(x) end
            "#,
        );
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
               foo({y = "", z = ""})
            "#
        ));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
               foo({y = 1, z = ""})
            "#
        ));
    }

    #[test]
    fn test_meta_pairs() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
                ---@class RingBufferSpan<T>
                local RingBufferSpan

                ---@return fun(): integer, T
                function RingBufferSpan:__pairs()
                end
            "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local pairs = pairs

            ---@type RingBufferSpan
            local span

            for k, v in pairs(span) do
            end
            "#
        ));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@type RingBufferSpan<number>
            local span

            for k, v in pairs(span) do
                A = v
            end
            "#
        ));
        let a_ty = ws.expr_ty("A");
        let expected = ws.ty("number");
        assert_eq!(a_ty, expected);
    }

    #[test]
    fn test_generic_union_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                ---@class Params<T>
                ---@field next fun(value: T)
                ---@field error? fun(error: any)

                ---@generic T
                ---@param params fun(value: T) | Params<T>
                function test(params)
                end

            "#,
        );
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                test({})
            "#
        ));
    }

    #[test]
    fn test_alias_branch_label_flow() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "test.lua",
            r#"
            ---@alias EditorAttrTypeAlias
            ---| 'ATTR_BASE'
            ---| 'ATTR_BASE_RATIO'
            ---| 'ATTR_ALL_RATIO'

            ---@param attr_element string
            function test(attr_element) end
        "#,
        );

        assert!(ws.check_code_for_namespace(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param attr_type EditorAttrTypeAlias
            function add_attr(attr_type)
                if attr_type ~= 'ATTR_BASE' then
                end
                test(attr_type)
            end
        "#
        ));
    }

    #[test]
    fn test_self_contain_tpl() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "test.lua",
            r#"
                ---@class Observable<T>
                Observable = {}

                ---@param ... Observable<any>
                function zip(...)
                end

        "#,
        );

        assert!(ws.check_code_for_namespace(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            function Observable:test()
                zip(self)
            end
        "#
        ));
    }

    #[test]
    fn test_issue_841() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
        --- @class B
        --- @field cmd string

        --- @class A: B
        --- @field cmd? string

        --- @param x A
        local function foo(x)
        end

        foo({})
        "#,
        ));
    }

    #[test]
    fn test_fix_issue_844() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
        ---@alias Tester fun(customTesters: Tester[]): boolean?

        ---@generic V
        ---@param t V[]
        ---@return fun(tbl: any):int, V
        function ipairs(t) end
        "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param newTesters Tester[]
            local function addMatchers(newTesters)
                for _, tester in ipairs(newTesters) do
                end
            end
        "#
        ));
    }

    #[test]
    fn test_pairs_1() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
        ---@param value string
        function aaaa(value)
        end

        ---@generic K, V
        ---@param t {[K]: V} | V[]
        ---@return fun(tbl: any):K, V
        function pairs(t) end
        "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@type {[string]: number}
            local matchers = {}
            for _, matcher in pairs(matchers) do
                aaaa(matcher)
            end
        "#
        ));
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@alias MatchersObject {[string]: number}
            ---@type MatchersObject
            local matchers = {}
            for _, matcher in pairs(matchers) do
                aaaa(matcher)
            end
        "#
        ));
    }

    #[test]
    fn test_keyof() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class SuiteHooks
            ---@field beforeAll string
            ---@field afterAll string

            ---@param name keyof SuiteHooks
            function test(name)
            end
        "#,
        );
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            test("a")
        "#,
        ));
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            test("beforeAll")
        "#,
        ));
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@type keyof SuiteHooks
            local name
            test(name)
        "#,
        ));
    }

    #[test]
    fn test_origin_self() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Runner
            ---@field onCollectStart? fun(self:self)

            ---@type Runner
            runner = {}

        "#,
        );
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local originOnCollectStart = runner.onCollectStart
            runner.onCollectStart = function(self)
                originOnCollectStart(self)
            end
        "#,
        ));
    }

    #[test]
    fn test_issue_896() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.strict.array_index = false;
        ws.update_emmyrc(emmyrc);

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@alias MyFnA fun(): number
            ---@alias MyFnB<T> fun(): T
            ---@alias MyFnC<T> fun(): number

            local aaa ---@type MyFnA[]
            ---@param aaa MyFnA[]
            local function AAA(aaa) return aaa end
            local _ = AAA(aaa)

            local bbb1 ---@type (MyFnB<number>)[]
            local bbb2 = { function() return 1 end } ---@type (MyFnB<number>)[]
            ---@param bbb (MyFnB<number>)[]
            local function BBB(bbb) return bbb end
            local _ = BBB(bbb1)
            local _ = BBB(bbb2)

            local ccc1 ---@type (MyFnC<number>)[]
            local ccc2 = { function() return 1 end } ---@type (MyFnC<number>)[]
            ---@param ccc (MyFnC<number>)[]
            local function CCC(ccc) return ccc end
            local _ = CCC(ccc1)
            local _ = CCC(ccc2)
        "#,
        ));
    }

    /// Regression test: calling a base-class method stored in a local variable with a
    /// subclass `self` should NOT produce a `param-type-mismatch` diagnostic.
    ///
    /// Pattern:
    ///   local GetNWEntity = EntityMeta.GetNWEntity
    ///   function PlayerMeta:Test()
    ///     return GetNWEntity(self, "key", nil)  -- self is Player, method expects Entity
    ///   end
    ///
    /// Player extends Entity, so this is valid. When the method is defined in a separate
    /// file (e.g. API annotations), `get_call_source_type` used to infer the prefix
    /// expression cross-file, which failed and fell back to `SelfInfer`. The resulting
    /// `type_check(SelfInfer, Player)` always failed, producing a spurious diagnostic.
    #[test]
    fn test_no_false_positive_subclass_self_via_local_var() {
        let mut ws = VirtualWorkspace::new();

        // Set up Entity and Player in a separate file to simulate cross-file member lookup.
        ws.def(
            r#"
            ---@class Entity
            local EntityMeta = {}

            ---@param key string
            ---@param fallback any
            ---@return any
            function EntityMeta:GetNWEntity(key, fallback) end

            ---@param key string
            ---@param fallback integer
            ---@return integer
            function EntityMeta:GetNWInt(key, fallback) end

            ---@class Player: Entity
            "#,
        );

        // Player (subclass of Entity) self via local method variable — no diagnostic expected.
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local EntityMeta = {} ---@type Entity
            local PlayerMeta = {} ---@type Player

            local GetNWEntity = EntityMeta.GetNWEntity

            do
                local GetNWInt = EntityMeta.GetNWInt

                function PlayerMeta:GlideGetVehicle()
                    return GetNWEntity(self, "GlideVehicle", nil)
                end

                function PlayerMeta:GlideGetSeatIndex()
                    return GetNWInt(self, "GlideSeatIndex", 0)
                end
            end
            "#,
        ));
    }

    #[test]
    fn explicit_dot_call_to_colon_method_rejects_incompatible_receiver() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class receiver_base
            local BASE = {}
            function BASE:Run() end

            ---@class unrelated_receiver
            local OTHER = {}
            function OTHER:Dispatch()
                BASE.Run(self)
            end
            "#,
        ));
    }

    #[test]
    fn explicit_dot_call_to_colon_method_names_receiver_class_in_message() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let file_id = ws.def(
            r#"
            ---@class receiver_base
            local BASE = {}
            function BASE:Run() end

            ---@class unrelated_receiver
            local OTHER = {}
            function OTHER:Dispatch()
                BASE.Run(self)
            end
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let messages: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == code)
            .map(|diag| diag.message.clone())
            .collect();

        assert_eq!(messages.len(), 1, "{}", messages.join(" || "));
        assert!(
            messages[0].contains("expected `receiver_base`"),
            "{}",
            messages[0]
        );
    }

    #[test]
    fn test_vgui_instance_close_override_does_not_poison_sibling_dframe_close() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        emmyrc.gmod.dynamic_fields_global = true;
        ws.update_emmyrc(emmyrc);
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);

        ws.def(
            r#"
            ---@class DFrame
            local DFrame = {}

            function DFrame:Close()
            end

            vgui = {}

            ---@generic T: DFrame
            ---@param className `T`
            ---@return T
            function vgui.Create(className)
            end

            function vgui.Register(name, tbl, base)
            end
            "#,
        );

        ws.def_file(
            "lua/vgui/editor.lua",
            r#"
            local PANEL = {}

            function PANEL:Init()
                self.Close = function(s)
                end
            end

            vgui.Register("EditorFrame", PANEL, "DFrame")
            "#,
        );

        let file_id = ws.def_file(
            "lua/vgui/browser.lua",
            r#"
            local PANEL = {}

            vgui.Register("BrowserFrame", PANEL, "DFrame")

            local frame = vgui.Create("BrowserFrame")
            frame:Close()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics.iter().all(|diag| diag.code != param_type_code),
            "unexpected param-type-mismatch diagnostics: {diagnostics:?}"
        );
    }

    #[test]
    fn test_array_slots_reassigned_from_struct_literals_use_reassigned_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Panel
            ---@field Remove fun(self: Panel)

            ---@class DPanel: Panel

            ---@class DLabel: Panel

            vgui = {}

            ---@generic T: Panel
            ---@param classname `T`
            ---@param parent Panel?
            ---@return T
            function vgui.Create(classname, parent)
            end
            "#,
        );

        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let file_id = ws.def(
            r#"
                ---@type Panel
                local parent = {}
                parent.Tabs = {
                    { Title = "Tab 1", Tip = "Tip 1" },
                    { Title = "Tab 2", Tip = "Tip 2" },
                }

                for i = 1, #parent.Tabs do
                    parent.Tabs[i] = vgui.Create("DPanel", parent)
                end

                parent.Tabs[1].Label = vgui.Create("DLabel", parent.Tabs[1])
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics.iter().all(|diag| diag.code != param_type_code),
            "unexpected param-type-mismatch diagnostics: {diagnostics:?}"
        );
    }

    #[test]
    fn test_array_slot_overwrite_after_reassignment_still_errors() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Panel

            ---@class DPanel: Panel

            ---@class DLabel: Panel

            vgui = {}

            ---@generic T: Panel
            ---@param classname `T`
            ---@param parent Panel?
            ---@return T
            function vgui.Create(classname, parent)
            end
            "#,
        );

        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@type Panel
                local parent = {}
                parent.Tabs = {
                    { Title = "Tab 1", Tip = "Tip 1" },
                    { Title = "Tab 2", Tip = "Tip 2" },
                }

                for i = 1, #parent.Tabs do
                    parent.Tabs[i] = vgui.Create("DPanel", parent)
                end

                parent.Tabs[1] = "not a panel"
                parent.Tabs[1].Label = vgui.Create("DLabel", parent.Tabs[1])
            "#,
        ));
    }

    #[test]
    fn test_other_array_slot_assignment_does_not_hide_reassigned_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Panel

            ---@class DPanel: Panel

            ---@class DLabel: Panel

            vgui = {}

            ---@generic T: Panel
            ---@param classname `T`
            ---@param parent Panel?
            ---@return T
            function vgui.Create(classname, parent)
            end
            "#,
        );

        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let file_id = ws.def(
            r#"
                ---@type Panel
                local parent = {}
                parent.Tabs = {
                    { Title = "Tab 1", Tip = "Tip 1" },
                    { Title = "Tab 2", Tip = "Tip 2" },
                }

                for i = 1, #parent.Tabs do
                    parent.Tabs[i] = vgui.Create("DPanel", parent)
                end

                parent.Tabs[2] = "not this slot"
                parent.Tabs[1].Label = vgui.Create("DLabel", parent.Tabs[1])
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics.iter().all(|diag| diag.code != param_type_code),
            "unexpected param-type-mismatch diagnostics: {diagnostics:?}"
        );
    }

    /// Complementary test: passing a completely unrelated type should still raise the
    /// diagnostic.
    #[test]
    fn test_wrong_type_for_self_still_errors() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class Entity
            local EntityMeta = {}

            ---@param key string
            ---@param fallback any
            ---@return any
            function EntityMeta:GetNWEntity(key, fallback) end
            "#,
        );

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local EntityMeta = {} ---@type Entity
            local GetNWEntity = EntityMeta.GetNWEntity

            GetNWEntity("not_an_entity", "GlideVehicle", nil)
            "#,
        ));
    }

    #[test]
    fn test_no_false_positive_realm_specific_member_overload() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lua/glide/client/network.lua",
            r#"
            Glide = Glide or {}

            ---@param commandId number
            ---@param handler fun(len: number)
            function Glide.AddCommandHandler(commandId, handler)
            end
            "#,
        );
        ws.def_file(
            "lua/glide/server/network.lua",
            r#"
            Glide = Glide or {}
            Glide.Repair = Glide.Repair or {}

            ---@class Player

            ---@param ply Player
            function Glide.Repair.StartSession(ply)
            end

            ---@param commandId number
            ---@param handler fun(ply: Player)
            function Glide.AddCommandHandler(commandId, handler)
            end
            "#,
        );

        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let file_id = ws.def_file(
            "lua/glide/server/repair_network.lua",
            r#"
            Glide.AddCommandHandler(1, function(ply)
                Glide.Repair.StartSession(ply)
            end)
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        assert!(!diagnostics.iter().any(|diag| diag.code == code));
    }

    #[test]
    fn test_never_param_no_mismatch() {
        let mut ws = VirtualWorkspace::new();
        // Passing a `never` typed argument should not produce param-type-mismatch.
        // `never` arises from type inference limitations, not real code errors.
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@param x integer
                local function foo(x) end

                ---@type never
                local val
                foo(val)
            "#
        ));
    }

    #[test]
    fn test_inferred_dynamic_index_arg_is_lenient_by_default() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class InputGroups
                ---@field keyboard table

                ---@param tbl table
                local function SortedPairs(tbl) end

                ---@type InputGroups
                local inputGroups = { keyboard = {} }

                local groupId = ...
                local actions = inputGroups[groupId]
                SortedPairs(actions)
            "#
        ));
    }

    #[test]
    fn test_inferred_dynamic_index_arg_strict_flag_restores_warning() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.strict.inferred_type_mismatch = true;
        ws.update_emmyrc(emmyrc);

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@class InputGroups
                ---@field keyboard table

                ---@param tbl table
                local function SortedPairs(tbl) end

                ---@type InputGroups
                local inputGroups = { keyboard = {} }

                local groupId = ...
                local actions = inputGroups[groupId]
                SortedPairs(actions)
            "#
        ));
    }

    #[test]
    fn a_table_whose_metatable_indexes_through_a_function_fills_a_class_field() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class SkinColours
            ---@field Label table

            ---@class Skin
            ---@field Colours SkinColours?

            ---@param skin Skin
            local function DefineSkin(skin) end

            local function makeProxy(o)
                return setmetatable({}, {
                    __index = function(t, key)
                        local v = o[key]
                        rawset(t, key, v)
                        return v
                    end,
                })
            end

            local SKIN = {}
            SKIN.Colours = makeProxy({})
            DefineSkin(SKIN)
            "#
        ));
    }

    /// A class with a required `foo: string`, a consumer of it, and `setup`,
    /// which builds the value passed to it.
    fn metatable_backed_value(setup: &str) -> String {
        format!(
            r#"
            ---@class MetaRequired
            ---@field foo string

            ---@param value MetaRequired
            local function consume(value) end

            {setup}
            "#
        )
    }

    /// Whether passing the value each setup builds reports a mismatch.
    fn reports_param_mismatch(setups: &[&str]) -> Vec<bool> {
        setups
            .iter()
            .map(|setup| {
                let mut ws = VirtualWorkspace::new_with_init_std_lib();
                !ws.check_code_for(
                    DiagnosticCode::ParamTypeMismatch,
                    &metatable_backed_value(setup),
                )
            })
            .collect()
    }

    /// A field the table lacks is read through its metatable's `__index`
    /// table: it fills the class field when its type fits, and is wrong or
    /// missing otherwise, set up inline or apart, returned or not.
    #[test]
    fn a_field_read_through_an_index_table_is_checked_against_the_class() {
        let setups = [
            r#"
            local function factory()
                local value = {}
                setmetatable(value, { __index = { foo = "yes" } })
                return value
            end
            consume(factory())
            "#,
            r#"
            local function factory()
                local value = {}
                setmetatable(value, { __index = { foo = 123 } })
                return value
            end
            consume(factory())
            "#,
            r#"
            local function factory()
                local value = {}
                setmetatable(value, { __index = { bar = "yes" } })
                return value
            end
            consume(factory())
            "#,
            r#"
            local value = {}
            setmetatable(value, { __index = { foo = 123 } })
            consume(value)
            "#,
            r#"
            local value = setmetatable({}, { __index = { foo = 123 } })
            consume(value)
            "#,
            r#"
            local value = {}
            setmetatable(value, { __index = false })
            consume(value)
            "#,
        ];

        assert_eq!(
            reports_param_mismatch(&setups),
            [false, true, true, true, true, true]
        );
    }

    /// An `__index` function answers every key its key parameter takes, with
    /// what it returns.
    #[test]
    fn a_field_read_through_an_index_function_is_checked_against_its_result() {
        let setups = [
            r#"
            local value = {}
            setmetatable(value, {
                ---@return string
                __index = function(t, key) return "yes" end,
            })
            consume(value)
            "#,
            r#"
            local value = {}
            setmetatable(value, {
                ---@return integer
                __index = function(t, key) return 1 end,
            })
            consume(value)
            "#,
        ];

        assert_eq!(reports_param_mismatch(&setups), [false, true]);
    }

    /// An index table answers every key its index signature admits, with the
    /// value type the signature gives.
    #[test]
    fn a_field_read_through_an_index_signature_is_checked_against_the_class() {
        let setups = [
            r#"
            ---@type table<string, string>
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@type { [string]: string }
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@type table<string, integer>
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@type table<integer, string>
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@type table<string, string>
            local fallback = {}
            local value = setmetatable({}, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@type table<string, integer>
            local fallback = {}
            local value = setmetatable({}, { __index = fallback })
            consume(value)
            "#,
        ];

        assert_eq!(
            reports_param_mismatch(&setups),
            [false, false, true, true, false, true]
        );
    }

    /// An `__index` value read as a read through it resolves: every
    /// alternative of a union or alias answers, a generic instantiated to a
    /// constant key answers that key, and a table backed by a function
    /// without a declared result says nothing of one key.
    #[test]
    fn a_field_read_through_an_index_value_answers_as_a_read_would() {
        let setups = [
            r#"
            ---@alias IndexEither table<string, string>|table<string, integer>
            ---@type IndexEither
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@alias IndexSame table<string, string>|{ foo: string }
            ---@type IndexSame
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@generic K
            ---@param key std.ConstTpl<K>
            ---@return table<K, string>
            local function make_fallback(key)
                return {}
            end
            local value = {}
            setmetatable(value, { __index = make_fallback("foo") })
            consume(value)
            "#,
            r#"
            local fallback = {}
            setmetatable(fallback, {
                __index = function(t, key)
                    if key == "foo" then return "yes" end
                    return 123
                end
            })
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
        ];

        assert_eq!(reports_param_mismatch(&setups), [true, false, false, false]);
    }

    /// A table given a metatable answers with its own fields, then its
    /// `__index`; a class answers through its index signatures; and an alias
    /// that names itself says nothing rather than recursing forever.
    #[test]
    fn a_field_read_through_an_instance_class_or_recursive_alias() {
        let setups = [
            r#"
            local fallback = setmetatable({ bar = true }, { __index = { foo = 123 } })
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            local fallback = setmetatable({ bar = true }, { __index = { foo = "yes" } })
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@class LookupStrings
            ---@field [string] string
            ---@type LookupStrings
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@class LookupIntegers
            ---@field [string] integer
            ---@type LookupIntegers
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            ---@alias RecursiveIndex RecursiveIndex|table<string, string>
            ---@type RecursiveIndex
            local fallback = {}
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
        ];

        assert_eq!(
            reports_param_mismatch(&setups),
            [true, false, false, true, false]
        );
    }

    /// Branches of a union that share an index table each find the field
    /// through it: a table reached twice is not a cycle.
    #[test]
    fn a_shared_index_table_answers_every_branch_that_reaches_it() {
        let setup = metatable_backed_value(
            r#"
            local shared = {}
            setmetatable(shared, { __index = { foo = "yes" } })
            local left, right = {}, {}
            setmetatable(left, { __index = shared })
            setmetatable(right, { __index = shared })
            local fallback = math.random() > 0.5 and left or right
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
        );
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.strict.allow_nullable_as_non_nullable = false;
        ws.update_emmyrc(emmyrc);

        assert!(ws.check_code_for(DiagnosticCode::ParamTypeMismatch, &setup));
    }

    /// Index tables shared level after level are each looked through once:
    /// a lookup that went down every branch again would take 2^24 steps here.
    #[test]
    fn layered_shared_index_tables_are_each_looked_through_once() {
        let mut setup = String::from(
            "local fallback0 = {}\nsetmetatable(fallback0, { __index = { foo = \"yes\" } })\n",
        );
        for level in 1..=24 {
            let previous = level - 1;
            setup.push_str(&format!(
                "local left{level}, right{level} = {{}}, {{}}\n\
                 setmetatable(left{level}, {{ __index = fallback{previous} }})\n\
                 setmetatable(right{level}, {{ __index = fallback{previous} }})\n\
                 local fallback{level} = math.random() > 0.5 and left{level} or right{level}\n"
            ));
        }
        setup.push_str(
            "local value = {}\nsetmetatable(value, { __index = fallback24 })\nconsume(value)\n",
        );

        assert_eq!(reports_param_mismatch(&[setup.as_str()]), [false]);
    }

    /// A lookup through layered shared index tables that loop back to the top,
    /// or through layered shared aliases, also looks through each one once.
    #[test]
    fn cyclic_layers_and_alias_layers_are_each_looked_through_once() {
        let mut cyclic = String::from("local fallback0 = {}\n");
        let mut aliases = String::from("---@alias Layer0 table<string, string>\n");
        for level in 1..=24 {
            let previous = level - 1;
            cyclic.push_str(&format!(
                "local left{level}, right{level} = {{}}, {{}}\n\
                 setmetatable(left{level}, {{ __index = fallback{previous} }})\n\
                 setmetatable(right{level}, {{ __index = fallback{previous} }})\n\
                 local fallback{level} = math.random() > 0.5 and left{level} or right{level}\n"
            ));
            aliases.push_str(&format!(
                "---@alias Left{level} Layer{previous}\n\
                 ---@alias Right{level} Layer{previous}\n\
                 ---@alias Layer{level} Left{level}|Right{level}\n"
            ));
        }
        cyclic.push_str(
            "setmetatable(fallback0, { __index = fallback24 })\n\
             local value = {}\nsetmetatable(value, { __index = fallback24 })\nconsume(value)\n",
        );
        aliases.push_str(
            "---@type Layer24\nlocal fallback = {}\n\
             local value = {}\nsetmetatable(value, { __index = fallback })\nconsume(value)\n",
        );

        assert_eq!(
            reports_param_mismatch(&[cyclic.as_str(), aliases.as_str()]),
            [true, false]
        );
    }

    /// A table made by `setmetatable` answers with its own fields first, then
    /// through its metatable, an `__index` function answering with its
    /// declared result.
    #[test]
    fn a_field_read_through_an_instance_follows_its_metatable() {
        let setups = [
            r#"
            ---@return integer
            local function index(t, key) return 123 end
            local fallback = setmetatable({ bar = true }, { __index = index })
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
            r#"
            local fallback = setmetatable({ foo = "yes" }, { __index = { foo = 123 } })
            local value = {}
            setmetatable(value, { __index = fallback })
            consume(value)
            "#,
        ];

        assert_eq!(reports_param_mismatch(&setups), [true, false]);
    }

    /// An `__index` that may be nil may leave the field nil, which only a
    /// nullable-tolerant check accepts in a non-nullable field.
    #[test]
    fn a_field_read_through_a_nullable_index_value_may_be_nil() {
        let setup = metatable_backed_value(
            r#"
            ---@return table<string, string>?
            local function make_fallback() end
            local value = {}
            setmetatable(value, { __index = make_fallback() })
            consume(value)
            "#,
        );
        let reports = [true, false].map(|allow_nullable| {
            let mut ws = VirtualWorkspace::new_with_init_std_lib();
            let mut emmyrc = ws.get_emmyrc();
            emmyrc.strict.allow_nullable_as_non_nullable = allow_nullable;
            ws.update_emmyrc(emmyrc);
            !ws.check_code_for(DiagnosticCode::ParamTypeMismatch, &setup)
        });

        assert_eq!(reports, [false, true]);
    }

    /// A generic table meets a class field by field: a field whose key its
    /// key type admits holds its value type, and any other must be optional.
    #[test]
    fn a_generic_table_meets_a_class_field_by_field() {
        let setups = [
            "---@type table<string, string>\nlocal t = {}\nconsume(t)\n",
            "---@type table<string, integer>\nlocal t = {}\nconsume(t)\n",
            "---@type table<integer, string>\nlocal t = {}\nconsume(t)\n",
            "---@type table<any, any>\nlocal t = {}\nconsume(t)\n",
            "---@type table<string, any>\nlocal t = {}\nconsume(t)\n",
        ];

        assert_eq!(
            reports_param_mismatch(&setups),
            [false, true, true, false, false]
        );
    }

    /// A field the index table lacks is read through that table's own
    /// metatable in turn, as a class inheriting from a base reads it.
    #[test]
    fn a_field_read_through_a_chain_of_index_tables_is_checked_against_the_class() {
        let chained = |base_foo: &str| {
            format!(
                r#"
            local Base = {{ foo = {base_foo} }}
            local Class = setmetatable({{}}, {{ __index = Base }})
            local function new()
                local value = {{}}
                setmetatable(value, {{ __index = Class }})
                return value
            end
            consume(new())
            "#
            )
        };
        let good = chained(r#""yes""#);
        let wrong = chained("123");

        assert_eq!(reports_param_mismatch(&[&good, &wrong]), [false, true]);
    }

    /// An `__index` function without a declared result returns one inferred
    /// type for every key, which says nothing of one field: a recursive
    /// copy-on-write proxy, inferred to return the proxy itself, fills the
    /// class.
    #[test]
    fn an_index_function_without_a_declared_result_fills_a_class_field() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class ProxyState
            ---@field Normal string

            ---@class ProxyColours
            ---@field Button ProxyState

            ---@class ProxySkin
            ---@field Colours ProxyColours?

            ---@param skin ProxySkin
            local function DefineSkin(skin) end

            local function makeRecursiveCOW(o)
                return setmetatable({}, {
                    __index = function(t, key)
                        local v = o[key]
                        if type(v) == "table" then
                            v = makeRecursiveCOW(v)
                        end
                        rawset(t, key, v)
                        return v
                    end,
                })
            end

            local SKIN = {}
            SKIN.Colours = makeRecursiveCOW({})
            DefineSkin(SKIN)
            "#
        ));
    }

    #[test]
    fn pcall_accepts_functions_returning_different_numbers_of_values() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local ops = {}

            ---@param a number
            ---@return boolean?, boolean, boolean
            function ops.button(a) return nil, true, true end

            ---@param a number
            function ops.rect(a) end

            ---@param op string
            local function run(op)
                local fn = ops[op]
                if not fn then return end
                local r, e = pcall(fn, 1)
            end
            "#
        ));
    }

    #[test]
    fn a_table_or_unknown_argument_takes_the_table_signature_over_a_nil_overload() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@generic T : table
            ---@overload fun(originalTable: nil): nil
            ---@param originalTable T?
            ---@param lookupTable? table<any, any>
            ---@return T?
            local function copy(originalTable, lookupTable) end

            local function adjust(fresh, u)
                local data = fresh and {} or u
                local copied = copy(data)
            end
            "#
        ));
    }

    #[test]
    fn pcall_accepts_a_union_of_functions() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class MyPlug
            local Plug = {}

            ---@param cache table<MyPlug, (fun(self: MyPlug, value: any, global: boolean?))|(fun(self: MyPlug): string)|(fun(self: MyPlug): integer)>
            local function SafeRun(cache, ...)
                for k, v in pairs(cache) do
                    local ok = pcall(v, k, ...)
                end
            end
            "#
        ));
    }

    #[test]
    fn test_closure_param_from_function_call() {
        let mut ws = VirtualWorkspace::new();

        // Closure param should be inferred from the function's param type
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Player
            local Player = {}
            function Player:Nick() return "" end

            ---@param handler fun(ply: Player)
            function RegisterHandler(handler) end

            RegisterHandler(function(ply)
                local name = ply:Nick()
            end)
        "#
        ));
    }

    #[test]
    fn test_closure_param_cross_file() {
        let mut ws = VirtualWorkspace::new();

        // Define the function with handler param in one file
        ws.def_file(
            "network.lua",
            r#"
            ---@class Player
            local Player = {}
            function Player:Nick() return "" end

            Glide = Glide or {}

            ---@param commandId number
            ---@param handler fun(ply: Player)
            function Glide.AddCommandHandler(commandId, handler) end
        "#,
        );

        // Use the closure in another file (mimicking addon pattern)
        // Note: Glide = Glide or {} in BOTH files, just like the addon
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            Glide = Glide or {}

            ---@param ply Player
            local function Validate(ply) end

            Glide.AddCommandHandler(1, function(ply)
                Validate(ply)
            end)
        "#
        ));
    }

    #[test]
    fn test_dot_call_self_infer_local_var() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Player
            local PlayerMeta = {}

            ---@param vehicle Entity
            function PlayerMeta:EnterVehicle(vehicle)
            end

            ---@class GlideNS
            Glide = Glide or {}

            Glide._OriginalEnterVehicle = Glide._OriginalEnterVehicle or PlayerMeta.EnterVehicle
            local EnterVehicle = Glide._OriginalEnterVehicle

            function PlayerMeta:TestMethod(vehicle)
                local seat = vehicle

                return EnterVehicle(self, seat)
            end
        "#
        ));
    }

    #[test]
    fn test_and_or_chain_false_suppression() {
        let mut ws = VirtualWorkspace::new();
        // Idiomatic Lua pattern: require(a and "x" or b and "y")
        // The `and` operator produces `false | "literal"` when left operand may be falsy.
        // The `false` is an inference artifact that should be stripped for diagnostic purposes.
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                local moo = true
                local tmsql = true
                local preferred = "mysqloo"

                ---@param name string
                local function require_module(name)
                end

                require_module(
                    moo and tmsql and preferred or
                    moo and "mysqloo" or
                    tmsql and "tmysql4"
                )
        "#
        ));
    }

    #[test]
    fn test_and_or_chain_false_suppression_real_mismatch() {
        let mut ws = VirtualWorkspace::new();
        // When remaining types after stripping false DON'T match, diagnostic should still fire.
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                local cond = true

                ---@param n integer
                local function f(n)
                end

                f(cond and "not_an_integer")
        "#
        ));
    }

    #[test]
    fn test_and_or_chain_false_suppression_annotated_not_stripped() {
        let mut ws = VirtualWorkspace::new();
        // `cond and "valid"` has type `boolean | "valid"`. Both are tostring-coercible primitives,
        // so the param-type-mismatch diagnostic is suppressed for the `string` param.
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@type boolean
                local cond = true

                ---@param s string
                local function f(s)
                end

                f(cond and "valid")
        "#
        ));
    }

    #[test]
    fn test_and_or_simple_false_suppression() {
        let mut ws = VirtualWorkspace::new();
        // Simple case: `x and "literal"` should not warn when x is unannotated.
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                local has_module = true

                ---@param name string
                local function require_module(name)
                end

                require_module(has_module and "mymodule")
        "#
        ));
    }

    #[test]
    fn test_and_or_nil_and_false_combined() {
        let mut ws = VirtualWorkspace::new();
        // Both nil and false should be stripped together.
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                local a = nil
                local b = true

                ---@param s string
                local function f(s)
                end

                f(a and "first" or b and "second")
        "#
        ));
    }

    #[test]
    fn test_nullable_number_literal_union_accepted_as_number() {
        let mut ws = VirtualWorkspace::new();
        // Test 1: direct indexing works
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param delay number
            local function takesNumber(delay) end

            local delays = { 0.5, 1, 2, 3, 5 }
            local delay = delays[1]
            takesNumber(delay)
            "#
        ));
        // Test 2: nullable number literal union via annotation
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param delay number
            local function takesNumber(delay) end

            ---@type (0.5|1|2|3|5)?
            local delay
            takesNumber(delay)
            "#
        ));
    }

    #[test]
    fn test_localized_vector_mul_method_call_from_find_meta_table() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class VMatrix

            ---@class Vector
            local Vector = {}

            ---@overload fun(multiplier: Vector)
            ---@overload fun(matrix: VMatrix)
            ---@param multiplier number
            function Vector:Mul(multiplier) end

            ---@generic T: table
            ---@param metaName `T`
            ---@return T
            function FindMetaTable(metaName) end
            "#,
        );

        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let file_id = ws.def(
            r#"
            local VectorMul = FindMetaTable("Vector").Mul
            local velUDt = 0
            local scratchVec2 = {} ---@type Vector
            VectorMul(scratchVec2, velUDt)
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let messages: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == code)
            .map(|diag| diag.message.clone())
            .collect();

        assert!(messages.is_empty(), "{}", messages.join(" || "));
    }

    #[test]
    fn test_localized_vector_mul_method_call_direct_table_member() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class VMatrix

            ---@class Vector
            local Vector = {}

            ---@overload fun(multiplier: Vector)
            ---@overload fun(matrix: VMatrix)
            ---@param multiplier number
            function Vector:Mul(multiplier) end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local VectorMul = Vector.Mul
            local velUDt = 0
            local scratchVec2 = {} ---@type Vector
            VectorMul(scratchVec2, velUDt)
            "#,
        ));
    }

    #[test]
    fn test_localized_vector_mul_method_call_from_find_meta_table_direct_return() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class VMatrix

            ---@class Vector
            local Vector = {}

            ---@overload fun(multiplier: Vector)
            ---@overload fun(matrix: VMatrix)
            ---@param multiplier number
            function Vector:Mul(multiplier) end

            ---@param metaName string
            ---@return (definition) Vector|nil
            function FindMetaTable(metaName) end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local VectorMul = FindMetaTable("Vector").Mul
            local velUDt = 0
            local scratchVec2 = {} ---@type Vector
            VectorMul(scratchVec2, velUDt)
            "#,
        ));
    }

    #[test]
    fn test_localized_vector_mul_method_call_from_definition_receiver() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class VMatrix

            ---@class Vector
            local Vector = {}

            ---@overload fun(multiplier: Vector)
            ---@overload fun(matrix: VMatrix)
            ---@param multiplier number
            function Vector:Mul(multiplier) end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@type (definition) Vector
            local VecMeta

            local VectorMul = VecMeta.Mul
            local velUDt = 0
            local scratchVec2 = {} ---@type Vector
            VectorMul(scratchVec2, velUDt)
            "#,
        ));
    }

    #[test]
    fn test_localized_vector_mul_method_call_from_definition_receiver_no_overload() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Vector
            local Vector = {}

            ---@param multiplier number
            function Vector:Mul(multiplier) end
            "#,
        );

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@type (definition) Vector
            local VecMeta

            local VectorMul = VecMeta.Mul
            local velUDt = 0
            local scratchVec2 = {} ---@type Vector
            VectorMul(scratchVec2, velUDt)
            "#,
        ));
    }

    #[test]
    fn test_vector_arithmetic_from_normalizing_helper_preserves_vector_result() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class Vector
            ---@operator add(Vector): Vector
            ---@operator sub(Vector): Vector
            ---@operator mul(number|Vector): Vector
            ---@operator unm: Vector
            local Vector = {}

            ---@return number
            function Vector:Length() end

            ---@return Vector
            function Vector:Cross(other) end

            function Vector:Normalize() end

            ---@return Vector
            function Vector(x, y, z) end

            render = {}

            ---@param a Vector
            ---@param b Vector
            ---@param c Vector
            ---@param d Vector
            function render.DrawQuad(a, b, c, d) end

            ---@return string
            function type(value) end
            "#,
        );

        ws.enable_check(DiagnosticCode::ParamTypeMismatch);
        let file_id = ws.def(
            r#"
            local function toVector(v)
                if not v then return Vector(0, 0, 0) end
                if type(v) == "Vector" then return v end
                return Vector(0, 0, 0)
            end

            local function drawTraceBox(contactPos, contactNormal, fw, rt, radius)
                radius = radius or 8

                local halfWidth = radius * 1.1
                local halfLen = radius * 1.75

                local c1 = contactPos + -fw * (-halfLen) + rt * (-halfWidth)
                local c2 = contactPos + -fw * (-halfLen) + rt * (halfWidth)
                local c3 = contactPos + -fw * (halfLen) + rt * (halfWidth)
                local c4 = contactPos + -fw * (halfLen) + rt * (-halfWidth)

                local cn = toVector(contactNormal)
                if cn:Length() < 1e-4 then cn = Vector(0, 0, 1) end
                if cn.z < 0 then cn = -cn end
                cn:Normalize()

                local offset = cn * (radius * 0.2)

                local o1 = c1 + offset
                local o2 = c2 + offset
                local o3 = c3 + offset
                local o4 = c4 + offset
                render.DrawQuad(o1, o2, o3, o4)
            end
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let messages: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == code)
            .map(|diag| diag.message.clone())
            .collect();

        assert!(messages.is_empty(), "{}", messages.join(" || "));
    }

    #[test]
    fn test_unary_minus_definite_nil_still_mismatches_string_param() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param value table
            local function takes_table(value) end

            local value = nil
            takes_table(-value)
            "#,
        ));
    }

    #[test]
    fn test_type_guard_alias_assignment_or_chain_narrows_to_number() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param reason number|string|nil
            local function invalidate_session(reason)
                ---@param code number?
                local function end_session(code)
                end

                local reason_code = reason
                if type(reason) == "string" then
                    reason_code = 1
                end

                reason_code = reason_code or 1
                end_session(reason_code)
            end
            "#,
        ));
    }

    #[test]
    fn test_inherited_entity_array_in_union_param() {
        let mut ws = VirtualWorkspace::new();
        // Test that inherited Entity classes work correctly when passed in an array
        // to a function with Entity|Entity[] union parameter type
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Entity
            ---@field Activate function

            ---@class BaseEntity : Entity
            ---@field baseField number

            ---@class MyEntity : BaseEntity
            ---@field myField number

            ---@param filter Entity|Entity[]|function
            local function testFunc(filter) end

            local myInstance = {} ---@type MyEntity
            -- This should work - MyEntity inherits from Entity through BaseEntity
            testFunc({myInstance})
        "#
        ));
    }

    #[test]
    fn test_simple_type_mismatch() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param x number
            local function test(x) end

            test("string")
        "#
        ));
    }

    #[test]
    fn test_invalid_type_in_entity_array_still_reports_error() {
        let mut ws = VirtualWorkspace::new();
        // Test that passing invalid types in an array to Entity|Entity[] param
        // reports param-type-mismatch (not MissingFields, but actual type mismatch)
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Entity

            ---@param filter Entity|Entity[]|function
            local function testFunc(filter) end

            -- This should report an error - number is not compatible with Entity
            testFunc({123})
        "#
        ));
    }

    #[test]
    fn test_std_loadfile_mode_and_env_align_with_load_types() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local chunk, err = loadfile("autorun/server/sv_test.lua", "bt", _G)
        "#
        ));

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local chunk, err = loadfile("autorun/server/sv_test.lua", "x", _G)
        "#
        ));

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local chunk, err = loadfile("autorun/server/sv_test.lua", "bt", 1)
        "#
        ));
    }

    #[test]
    fn test_std_debug_setlocal_requires_integer_index() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local name = debug.setlocal(1, 1, 1)
        "#
        ));

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local name = debug.setlocal(1, "x", 1)
        "#
        ));
    }

    // --- GLua primitive coercion suppression tests ---

    /// `string` params should accept integer/float literals (tostring() is implicit in GLua).
    #[test]
    fn test_string_param_accepts_integer_literal() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string
            local function show(label) end
            show(42)
        "#
        ));
    }

    #[test]
    fn test_string_param_accepts_float_literal() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string
            local function show(label) end
            show(3.14)
        "#
        ));
    }

    /// `string` params should accept a bare `number` typed variable.
    #[test]
    fn test_string_param_accepts_number_type() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string
            local function show(label) end
            ---@type number
            local n
            show(n)
        "#
        ));
    }

    /// `string` params should accept a `boolean`.
    #[test]
    fn test_string_param_accepts_boolean() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string
            local function show(label) end
            show(true)
            show(false)
        "#
        ));
    }

    /// `string` params should accept a union of all-primitive types.
    #[test]
    fn test_string_param_accepts_primitive_union() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string
            local function show(label) end
            ---@type string|number|boolean
            local v
            show(v)
        "#
        ));
    }

    /// Mirrors the real-world false-positive from cl_test10.lua: a union of string
    /// literals, integer literals, and a boolean literal passed to a `string` param.
    #[test]
    fn test_string_param_accepts_mixed_literal_union() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string
            local function show(label) end
            ---@type ""| "some_string"| 1| 45| 750| false
            local entry
            show(entry)
        "#
        ));
    }

    /// `string` params must still reject tables.
    #[test]
    fn test_string_param_rejects_table() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string
            local function show(label) end
            show({})
        "#
        ));
    }

    /// `string` params must still reject named class instances.
    #[test]
    fn test_string_param_rejects_class_instance() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class MyObj
            ---@field value number

            ---@param label string
            local function show(label) end

            ---@type MyObj
            local obj
            show(obj)
        "#
        ));
    }

    /// A union that contains a non-primitive (class) must still produce a diagnostic.
    #[test]
    fn test_string_param_rejects_union_with_class() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class DateData
            ---@param label string
            local function show(label) end
            ---@type DateData|string
            local v
            show(v)
        "#
        ));
    }

    /// `number` params must reject string literals (even numeric-looking ones) in strict mode.
    /// In lenient mode (default), numeric string literals are accepted.
    #[test]
    fn test_number_param_rejects_string_literal() {
        let mut ws = VirtualWorkspace::new();
        // Non-numeric strings are always rejected.
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n number
            local function calc(n) end
            calc("abc")
        "#
        ));
        // Numeric string literals are rejected only in strict mode.
        let mut strict_emmyrc = Emmyrc::default();
        strict_emmyrc.strict.strict_type_coercion = true;
        ws.update_emmyrc(strict_emmyrc);
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n number
            local function calc(n) end
            calc("2")
        "#
        ));
    }

    /// LuaJIT's `tonumber` reads a `0b` prefix as binary digits, any fraction all zeros.
    #[test]
    fn a_number_param_accepts_a_binary_literal_tonumber_converts() {
        for (literal, converts) in [
            ("\"0b101\"", true),
            ("\"-0B11\"", true),
            ("\" 0b0 \"", true),
            ("\"0b1.\"", true),
            ("\"0b10.00\"", true),
            ("\"0b0.0\"", true),
            (format!("\"0b000{}\"", "1".repeat(64)).as_str(), true),
            (format!("\"0b{}\"", "1".repeat(65)).as_str(), false),
            ("\"0b\"", false),
            ("\"0b.\"", false),
            ("\"0b102\"", false),
            ("\"0b1.1\"", false),
        ] {
            let mut ws = VirtualWorkspace::new();
            assert_eq!(
                ws.check_code_for(
                    DiagnosticCode::ParamTypeMismatch,
                    &format!(
                        r#"
            ---@param n number
            local function calc(n) end
            calc({literal})
        "#
                    )
                ),
                converts,
                "{literal}"
            );
        }
    }

    /// A literal `tonumber` reads as a number passes, whitespace and hex included.
    #[test]
    fn a_number_param_accepts_a_literal_tonumber_converts() {
        for literal in [
            "\" 5 \"",
            "\"0x1F\"",
            "\"-2.5e3\"",
            "\"0x1.8p1\"",
            "\"-0x.8\"",
        ] {
            let mut ws = VirtualWorkspace::new();
            assert!(
                ws.check_code_for(
                    DiagnosticCode::ParamTypeMismatch,
                    &format!(
                        r#"
            ---@param n number
            local function calc(n) end
            calc({literal})
        "#
                    )
                ),
                "{literal}"
            );
        }
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n number
            local function calc(n) end
            calc("0x")
        "#
        ));
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n number
            local function calc(n) end
            calc("0x1p")
        "#
        ));
    }

    /// A bare `string` type must be rejected for `number` params.
    #[test]
    fn test_number_param_rejects_bare_string_type() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n number
            local function calc(n) end
            ---@type string
            local s
            calc(s)
        "#
        ));
    }

    /// `integer` params must reject string literals in strict mode;
    /// in lenient mode (default), numeric string literals are accepted.
    #[test]
    fn test_integer_param_rejects_string_literal() {
        let mut ws = VirtualWorkspace::new();
        // Non-numeric strings are always rejected.
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n integer
            local function calc(n) end
            calc("hello")
        "#
        ));
        // Numeric string literals are rejected only in strict mode.
        let mut strict_emmyrc = Emmyrc::default();
        strict_emmyrc.strict.strict_type_coercion = true;
        ws.update_emmyrc(strict_emmyrc);
        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n integer
            local function calc(n) end
            calc("2")
        "#
        ));
    }

    /// `string` params with optional (`?`) annotation should still accept primitives.
    #[test]
    fn test_optional_string_param_accepts_number() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param label string?
            local function show(label) end
            show(10)
        "#
        ));
    }

    // --- GMod NULL compatibility tests ---

    #[test]
    fn test_core_null_type_is_assignable_to_entity() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def(
            r#"
            ---@class Entity
            ---@class NULL : Entity
            "#,
        );

        let null_ty = ws.ty("NULL");
        let entity_ty = ws.ty("Entity");
        // In GMod, NULL is the "zero value" of Entity — an invalid/empty Entity.
        // NULL is assignable to Entity (and vice versa) because they are the same type family.
        assert!(ws.check_type(&null_ty, &entity_ty));
    }

    #[test]
    fn test_null_expr_type_is_assignable_to_entity() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def(
            r#"
            ---@class Entity
            ---@class NULL : Entity
            ---@type NULL
            NULL = nil
            "#,
        );

        let null_expr_ty = ws.expr_ty("NULL");
        let entity_ty = ws.ty("Entity");
        // In GMod, NULL is the "zero value" of Entity — assignable to Entity.
        assert!(ws.check_type(&null_expr_ty, &entity_ty));
    }

    #[test]
    fn test_null_param_accepts_entity_gmod() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def(
            r#"
            ---@class Entity
            ---@class NULL : Entity
            ---@type NULL
            NULL = nil
            "#,
        );

        let null_ty = ws.ty("NULL");
        let entity_ty = ws.ty("Entity");
        // In GMod, Entity is assignable to NULL (replacing a NULL placeholder with a real Entity).
        assert!(ws.check_type(&entity_ty, &null_ty));
    }

    /// NULL should be compatible with Entity subclasses like Player in GMod,
    /// since NULL is the "zero value" of the Entity type hierarchy.
    #[test]
    fn test_null_compatible_with_player() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def(
            r#"
            ---@class Entity
            ---@class Player : Entity
            ---@class NULL : Entity
            "#,
        );

        let null_ty = ws.ty("NULL");
        let player_ty = ws.ty("Player");
        // In GMod, NULL and Player are both in the Entity family, so they are compatible.
        assert!(ws.check_type(&null_ty, &player_ty));
    }

    // --- Union coercion suppression tests ---

    /// `(any|string)` passed to `string` param should not produce a mismatch.
    /// Both union arms are accepted by GLua string coercion checking.
    #[test]
    fn test_any_string_union_to_string_param() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param s string
            local function f(s) end

            ---@type any|string
            local val
            f(val)
        "#
        ));
    }

    /// `(0|any|number)` passed to `number` param should not produce a mismatch.
    /// Each union arm is accepted by number checking.
    #[test]
    fn test_any_number_union_to_number_param() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n number
            local function f(n) end

            ---@type 0|any|number
            local val
            f(val)
        "#
        ));
    }

    /// `any|string|nil` should satisfy `string?` through nullable string coercion.
    #[test]
    fn test_any_string_nil_to_string_nullable_passes() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param s string?
            local function f(s) end

            ---@type any|string|nil
            local val
            f(val)
        "#
        ));
    }

    /// `any|string|nil` may be `any`, so it satisfies `number?` as well.
    #[test]
    fn test_any_string_nil_to_number_nullable_passes() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param n number?
            local function f(n) end

            ---@type any|string|nil
            local val
            f(val)
        "#
        ));
    }

    #[test]
    fn test_any_unknown_union_to_table_param_does_not_mismatch() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param t table
            local function takes_table(t) end

            ---@type any|unknown
            local value
            takes_table(value)
        "#,
        ));
    }

    #[test]
    fn test_nullable_any_unknown_union_to_table_param_does_not_mismatch() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param t table
            local function takes_table(t) end

            ---@type any|unknown|nil
            local value
            takes_table(value)
        "#,
        ));
    }

    #[test]
    fn test_inferred_any_unknown_union_to_table_param_does_not_mismatch() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param t table
            local function takes_table(t) end

            local stored = {}

            local function get_value(key, default)
                local config = stored[key]

                if config then
                    if config.value ~= nil then
                        return config.value
                    elseif config.default ~= nil then
                        return config.default
                    end
                end

                return default
            end

            takes_table(get_value("color"))
        "#,
        ));
    }

    #[test]
    fn test_method_table_param_accepts_inferred_any_unknown_union() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Panel
            ---@field DrawTextEntryText fun(self: Panel, text_color: table, highlight_color: table, cursor_color: table)

            ---@type Panel
            local panel

            local color_white = {}
            local stored = {}

            local ix = { config = {} }
            function ix.config.Get(key, default)
                local config = stored[key]

                if config and config.type then
                    if config.value ~= nil then
                        return config.value
                    elseif config.default ~= nil then
                        return config.default
                    end
                end

                return default
            end

            panel:DrawTextEntryText(color_white, ix.config.Get("color"), color_white)
        "#,
        ));
    }

    #[test]
    fn test_nullable_any_to_table_param_does_not_report_type_mismatch_in_strict_nil_mode() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.strict.allow_nullable_as_non_nullable = false;
        ws.update_emmyrc(emmyrc);

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param t table
            local function takes_table(t) end

            ---@type any|nil
            local value
            takes_table(value)
        "#,
        ));
    }

    /// In GMod, Entity is used as a generic stand-in for many things (network vars,
    /// etc.), so passing Entity where a more specific subtype is expected should not
    /// produce false-positive param-type-mismatch diagnostics.
    #[test]
    fn test_entity_accepted_for_child_type_param() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Entity
            ---@class base_glide : Entity

            ---@param e base_glide?
            local function takes_base_glide(e)
            end

            ---@type Entity
            local ent = nil

            takes_base_glide(ent)
        "#
        ));
    }

    /// Entity should also be accepted for non-nullable child type params in GMod.
    #[test]
    fn test_entity_accepted_for_nonnullable_child_type_param() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Entity
            ---@class base_glide : Entity

            ---@param e base_glide
            local function takes_base_glide(e)
            end

            ---@type Entity
            local ent = nil

            takes_base_glide(ent)
        "#
        ));
    }

    #[test]
    fn test_colon_receiver_accepted_by_any_callee_arm() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        // Overload resolution never consults the implicit receiver, so it elects
        // the first arm — whose `self` is unrelated to the receiver. The second
        // arm accepts it, so the mismatch is an artifact of the election order.
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class RecvElect.Other

            ---@class RecvElect.Holder
            ---@field paint fun(self: RecvElect.Other, w: integer)|fun(self: RecvElect.Holder, w: integer)

            ---@type RecvElect.Holder
            local holder
            holder:paint(1)
            "#
        ));
    }

    #[test]
    fn test_inferred_dynamic_string_key_field_does_not_report_param_mismatch() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.gmod.infer_dynamic_fields = true;
        ws.update_emmyrc(emmyrc);
        ws.enable_check(DiagnosticCode::ParamTypeMismatch);

        let file_id = ws.def(
            r#"
                local function readValue()
                    if flag then
                        return Vector(1, 2, 3)
                    end

                    return "not a number"
                end

                local rec = { data = {} }
                local data = rec.data
                local key = net.ReadString()
                data[key] = readValue()

                local d = rec.data
                math.abs(d.forwardSlip or 0)
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let param_type_code = Some(NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        assert!(
            diagnostics.iter().all(|diag| diag.code != param_type_code),
            "inferred dynamic key field values should respect inferred mismatch diagnostics policy: {diagnostics:?}"
        );
    }

    /// The same runtime write also reached table compatibility, which reported
    /// the literal as missing a member the class never declared.
    #[test]
    fn undeclared_field_written_to_a_container_element_is_not_expected_of_a_literal() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@class Fires
            ---@field ID string

            ---@type table<string, Fires>
            local storeF = {}

            ---@param t Fires
            local function makeF(t) return t.ID end

            makeF({ ID = "a" })
            for _, v in pairs(storeF) do v.X = 5 end
            "#,
        ));
    }
    /// An unannotated recursive function reaches its return type through its
    /// base case, so `((1,2)|unknown)` must not leave the first value typed as
    /// the whole union when it spreads into an argument list.
    #[test]
    fn recursive_multi_return_spreads_into_an_argument_list() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param x number
            ---@param y number
            local function takesTwo(x, y) end

            local function r2(n)
                if n and n > 0 then return r2(n - 1) end
                return 1, 2
            end

            takesTwo(r2(5))
            "#,
        ));
    }

    /// `if a.x ~= nil` on an untyped container narrows the field to `never`,
    /// because the flow antecedent for a field it cannot resolve is `nil`. The
    /// branch is not actually unreachable, so nothing may be reported against a
    /// value inside it - and a runtime `TypeGuard` cannot recover one either,
    /// since `never & T` is `never`.
    #[test]
    fn neq_nil_on_an_untyped_container_field_reports_nothing() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            local function base(a)
                if a.x ~= nil then math.max(0, a.x) end
            end
            "#,
        ));
    }

    /// A `never` *member* is a declared shape contradicting itself
    /// (`integer & string`), which is a real defect and keeps reporting.
    #[test]
    fn contradictory_intersection_member_still_reports() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for_namespace(
            DiagnosticCode::AssignTypeMismatch,
            r#"
            ---@class NevA
            ---@field y integer

            ---@class NevB
            ---@field y string

            local c ---@type NevA & NevB

            ---@class NevC
            ---@field y integer

            ---@type NevC
            _ = c
            "#
        ));
    }
}

/// A scripted-class global alias (`Schema` -> `SCHEMA`) yields `Def(SCHEMA)`
/// while annotated params reference `Ref(SCHEMA)`. When no schema file exists
/// the class decl is dangling; `check_ref_type_compact` must still recognize
/// `Def(id)`/`Ref(id)` identity instead of erroring with "type SCHEMA not
/// found" on every call site. Regression: CityRP `sh_plugin.lua`'s
/// `pcall(Schema[name], Schema, ...)` flagged `expected SCHEMA but found
/// SCHEMA`.
#[test]
fn dangling_scoped_class_ref_matches_its_own_def() {
    let mut ws = crate::VirtualWorkspace::new_with_init_std_lib();
    ws.def_file(
        "gamemode/init.lua",
        r#"
            hook.Add("PlayerSpawn", "x", function(client) end)
        "#,
    );
    let file_id = ws.def_file(
        "gamemode/core/libraries/sh_plugin.lua",
        r#"
            local function SafeRun(name, gm, ...)
                if (Schema and Schema[name]) then
                    local bSuccess, a, b = pcall(Schema[name], Schema, ...)
                end
            end
            SafeRun("PlayerSpawn", nil, 1)
        "#,
    );
    let diags: Vec<_> = ws
        .analysis
        .diagnose_file(file_id, tokio_util::sync::CancellationToken::new())
        .unwrap_or_default()
        .into_iter()
        .filter(|d| {
            d.code
                == Some(lsp_types::NumberOrString::String(
                    crate::DiagnosticCode::ParamTypeMismatch
                        .get_name()
                        .to_string(),
                ))
        })
        .collect();
    assert!(
        diags.is_empty(),
        "a value of a dangling scripted-class ref must satisfy its own type: {diags:#?}"
    );
}

#[test]
fn a_table_no_overload_accepts_is_reported_against_its_closest_overload() {
    let mut ws = crate::VirtualWorkspace::new_with_init_std_lib();
    let file = ws.def(
        r#"
---@alias RequestMethodWithParameters "GET"|"POST"
---@alias RequestMethodWithoutParameters "PUT"|"DELETE"

---@class (partial) Request
---@field method string
---@field headers? table<string, string>

---@class (exact) RequestWithParameters : Request
---@field method RequestMethodWithParameters
---@field parameters? table<string, string>

---@class (exact) RequestWithoutParameters : Request
---@field method RequestMethodWithoutParameters
---@field parameters nil

---@overload fun(request: RequestWithParameters): boolean
---@overload fun(request: RequestWithoutParameters): boolean
---@param request Request
function Send(request) end

---@type (false|string)?
local secret

Send({
    method = "DELETE",
    headers = { ["X-Secret"] = secret },
})
"#,
    );

    let reports = [
        crate::DiagnosticCode::ParamTypeMismatch,
        crate::DiagnosticCode::AssignTypeMismatch,
    ]
    .into_iter()
    .flat_map(|code| {
        ws.analysis.diagnostic.enable_only(code);
        ws.analysis
            .diagnose_file(file, tokio_util::sync::CancellationToken::new())
            .unwrap_or_default()
    })
    .map(|diagnostic| diagnostic.message)
    .collect::<Vec<_>>();
    assert!(
        reports.len() == 1
            && reports[0].contains("expected `RequestWithoutParameters`")
            && reports[0].contains("member headers"),
        "{reports:#?}"
    );
}

#[test]
fn a_table_no_overload_accepts_is_not_reported_against_a_scalar_overload() {
    for call in ["f({ count = \"wrong\" })", "f({})"] {
        let mut ws = crate::VirtualWorkspace::new_with_init_std_lib();
        let file = ws.def(&format!(
            r#"
---@overload fun(name: string)
---@param opts {{ count: number }}
local function f(opts) end
{call}
"#
        ));
        let reports = [
            crate::DiagnosticCode::ParamTypeMismatch,
            crate::DiagnosticCode::AssignTypeMismatch,
            crate::DiagnosticCode::MissingFields,
        ]
        .into_iter()
        .flat_map(|code| {
            ws.analysis.diagnostic.enable_only(code);
            ws.analysis
                .diagnose_file(file, tokio_util::sync::CancellationToken::new())
                .unwrap_or_default()
        })
        .map(|diagnostic| diagnostic.message)
        .collect::<Vec<_>>();
        assert!(
            !reports.is_empty()
                && !reports
                    .iter()
                    .any(|report| report.contains("expected `string`")),
            "{call}: {reports:#?}"
        );
    }
}

#[test]
fn test_union_containing_unknown_still_checks_concrete_param_members() {
    let mut ws = crate::VirtualWorkspace::new();

    assert!(!ws.check_code_for(
        crate::DiagnosticCode::ParamTypeMismatch,
        r#"
            ---@param armor number
            local function SetArmor(armor) end

            local Holder = {}
            function Holder.Set(id)
                Holder.value = id
            end
            function Holder.Reset()
                Holder.value = true
            end

            SetArmor(Holder.value)
        "#
    ));
}

#[test]
fn test_union_with_unknown_checks_concrete_arms_and_preserves_leniency() {
    for (actual, expected, mismatch) in [
        ("string|boolean|unknown", "boolean", true),
        ("false|number|unknown", "number", true),
        ("string|unknown", "string", false),
        ("unknown", "boolean", false),
        ("string|any", "boolean", false),
    ] {
        let mut ws = crate::VirtualWorkspace::new();
        let code = format!(
            r#"
            ---@param value {expected}
            local function Check(value) end
            ---@type {actual}
            local value
            Check(value)
            "#
        );
        assert_eq!(
            ws.check_code_for(crate::DiagnosticCode::ParamTypeMismatch, &code),
            !mismatch,
            "actual {actual}, expected {expected}"
        );
    }
}

#[test]
fn test_guarded_or_fallback_takes_failed_guard() {
    let mut ws = crate::VirtualWorkspace::new();

    assert!(ws.check_code_for(
        crate::DiagnosticCode::ParamTypeMismatch,
        r#"
            ---@class ITexture
            ---@param tex ITexture
            local function useTex(tex) end

            ---@type (ITexture|boolean)?
            local cached
            ---@type ITexture
            local whiteTex

            local mat = cached ~= false and cached or whiteTex
            if mat and mat ~= true then
                useTex(mat)
            end
        "#
    ));
}

#[test]
fn test_table_accepts_intersection_of_tables() {
    let mut ws = crate::VirtualWorkspace::new();

    assert!(ws.check_code_for(
        crate::DiagnosticCode::ParamTypeMismatch,
        r#"
            ---@class A
            ---@class B
            ---@param t table
            local function takesTable(t) end

            ---@type A & B
            local ab
            takesTable(ab)
        "#
    ));
}

/// A parameter typed only by its name, as `mat` is `IMaterial` by default,
/// holds a guess: passing it on does not report a mismatch.
#[test]
fn a_parameter_typed_by_its_name_alone_does_not_mismatch() {
    let mut ws = crate::VirtualWorkspace::new();
    ws.def("---@class IMaterial");
    assert!(ws.check_code_for(
        crate::DiagnosticCode::ParamTypeMismatch,
        r#"
        ---@param path string
        local function set_material(path) end

        function OnMaterialChanged(mat)
            set_material(mat)
        end
        "#
    ));
}

#[test]
fn a_positional_table_may_leave_out_optional_fields() {
    let mut ws = crate::VirtualWorkspace::new();
    ws.def(
        r#"
        ---@class Place
        ---@field [1] string
        ---@field [2] number
        ---@field [3]? number
        ---@field Scale? number

        ---@class Places
        ---@field Front? Place

        ---@param places Places
        function Use(places) end

        ---@class Panel
        ---@field Title? string
        local Panel = {}
        function Panel:Show() end

        ---@param panel Panel
        function UsePanel(panel) end

        ---@class Sparse
        ---@field [3]? number

        ---@param sparse Sparse
        function UseSparse(sparse) end
        "#,
    );
    assert!(ws.check_code_for(crate::DiagnosticCode::ParamTypeMismatch, "UseSparse({ 1 })"));
    assert!(!ws.check_code_for(
        crate::DiagnosticCode::ParamTypeMismatch,
        r#"UsePanel({ "a", 1 })"#,
    ));
    for (table, accepted) in [
        (r#"{ "a", 1 }"#, true),
        (r#"{ "a", 1, 2 }"#, true),
        (r#"{ "a" }"#, false),
        (r#"{ 1, "a" }"#, false),
        (r#"{ "a", 1, "b" }"#, false),
    ] {
        assert_eq!(
            ws.check_code_for(
                crate::DiagnosticCode::ParamTypeMismatch,
                &format!("Use({{ Front = {table} }})"),
            ),
            accepted,
            "{table}"
        );
    }
}

#[test]
fn a_table_filled_at_computed_positions_is_a_list() {
    let mut ws = crate::VirtualWorkspace::new();
    ws.def(
        r#"
        ---@class Point
        ---@field radius number

        ---@param values number[]
        function UseNumbers(values) end

        ---@param points Point[]
        function UsePoints(points) end

        ---@type string
        Name = nil
        "#,
    );
    for (code, accepted) in [
        ("for i = 1, 3 do t[i] = i end UseNumbers(t)", true),
        ("for i = 1, 3 do t[#t + 1] = i / 2 end UseNumbers(t)", true),
        ("t[1] = 0 for i = 2, 3 do t[i] = i end UseNumbers(t)", true),
        ("t[1] = 0 t[#t + 1] = 5 t[3] = 6 UseNumbers(t)", true),
        (
            "for i = 1, 3 do t[i] = i end t[#t] = nil UseNumbers(t)",
            true,
        ),
        (
            "for i = 1, 3 do t[i] = { radius = i } end UsePoints(t)",
            true,
        ),
        ("for i = 1, 3 do t[i] = 'a' end UseNumbers(t)", false),
        ("for i = 1, 3 do t[i] = {} end UsePoints(t)", false),
        (
            "t[1] = 'a' for i = 2, 3 do t[i] = i end UseNumbers(t)",
            false,
        ),
        ("t[Name] = 1 UseNumbers(t)", false),
        (
            "t.count = 1 for i = 1, 3 do t[i] = i end UseNumbers(t)",
            false,
        ),
        ("t[1] = 0 t[3] = 0 UseNumbers(t)", false),
        ("t[(1.5)] = 1 UseNumbers(t)", false),
    ] {
        assert_eq!(
            ws.check_code_for(
                crate::DiagnosticCode::ParamTypeMismatch,
                &format!("local t = {{}} {code}"),
            ),
            accepted,
            "{code}"
        );
    }
}

#[test]
fn a_computed_key_written_to_a_class_does_not_constrain_a_table_passed_as_it() {
    let mut ws = crate::VirtualWorkspace::new();
    ws.def(
        r#"
        ---@type string
        Name = nil
        ---@class Detoured
        Detoured = {}
        Detoured[Name] = function(self, value) end
        ---@param value Detoured
        function UseDetoured(value) end
        "#,
    );
    assert!(ws.check_code_for(
        crate::DiagnosticCode::ParamTypeMismatch,
        "local part = {} part[Name] = 'x' UseDetoured(part)",
    ));
}

#[test]
fn backticked_alias_member_is_the_value_of_that_global() {
    use crate::{DiagnosticCode, VirtualWorkspace};

    let mut ws = VirtualWorkspace::new();
    ws.def_file(
        "sync.lua",
        r#"
        ---@alias SYNC
        ---|`SYNC_FULL` # Full sync
        ---|`SYNC_ITEMS` # Only items

        ---@alias FLAG
        ---|`FLAG_A`
        ---|`FLAG_B`

        ---@alias MISSING
        ---|`NOT_DEFINED`

        ---@param s SYNC
        function Sync(s) end

        ---@param f FLAG
        function Flag(f) end

        ---@param s MISSING
        function Missing(s) end
        "#,
    );
    let constants = "FLAG_A = 1\nFLAG_B = 2\nSYNC_ITEMS = 'items'\n";
    ws.def_file("constants.lua", &format!("{constants}SYNC_FULL = 'full'"));

    for (code, accepted) in [
        ("Sync(SYNC_FULL)", true),
        ("Sync('items')", true),
        ("Sync('all')", false),
        ("Sync(1)", false),
        ("Flag(FLAG_A)", true),
        ("---@type integer\nlocal flags\nFlag(flags)", true),
        ("Flag('full')", false),
        ("Missing(3)", true),
    ] {
        assert_eq!(
            ws.check_code_for(DiagnosticCode::ParamTypeMismatch, code),
            accepted,
            "{code}"
        );
    }

    ws.def_file("constants.lua", &format!("{constants}SYNC_FULL = 'all'"));
    assert!(ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "Sync('all')"));
}

#[test]
fn undeclared_expected_type_accepts_any_argument() {
    use crate::{DiagnosticCode, VirtualWorkspace};

    let mut ws = VirtualWorkspace::new();
    assert!(ws.check_code_for(
        DiagnosticCode::ParamTypeMismatch,
        r#"
        ---@param t missingtype
        local function add(t) end
        add(128)
        "#,
    ));
}

#[test]
fn class_built_on_number_accepts_integers_but_not_strings() {
    use crate::{DiagnosticCode, VirtualWorkspace};

    let mut ws = VirtualWorkspace::new();
    ws.def("---@class STAMP : number\n---@param s STAMP\nfunction Stamp(s) end");
    assert!(ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "Stamp(3)"));
    assert!(!ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "Stamp('a')"));
}

#[test]
fn single_integer_alias_is_exact_but_flags_allow_combinations() {
    use crate::{DiagnosticCode, VirtualWorkspace};

    let mut ws = VirtualWorkspace::new();
    ws.def_file(
        "flags.lua",
        r#"
        ---@alias Zero 0
        ---@alias Flags 1 | 2
        ---@param value Zero
        function CheckZero(value) end
        ---@param flags Flags
        function CheckFlags(flags) end
    "#,
    );
    assert!(ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "CheckZero(0)"));
    assert!(!ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "CheckZero(5)"));
    assert!(ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "CheckFlags(3)"));
}

#[test]
fn backticked_alias_uses_the_preferred_library() {
    use crate::{DiagnosticCode, VirtualWorkspace};

    let mut ws = VirtualWorkspace::new();
    for root in ["first", "second"] {
        ws.analysis
            .add_library_workspace(ws.virtual_url_generator.base.join(root));
    }
    ws.def_file("first/constants.lua", "MODE = 'preferred'");
    ws.def_file("second/other.lua", "MODE = 'shadowed'");
    ws.def_file(
        "api.lua",
        r#"
        ---@alias Mode
        ---| `MODE`
        ---| "other"
        ---@param value Mode
        function CheckMode(value) end
    "#,
    );
    assert!(ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "CheckMode('preferred')"));
    assert!(!ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "CheckMode('shadowed')"));
    ws.def_file("second/other.lua", "MODE = {}");
    assert!(!ws.check_code_for(DiagnosticCode::ParamTypeMismatch, "CheckMode('invalid')"));
}
