#[cfg(test)]
mod test {
    use crate::{
        Emmyrc, GmodHookKind, GmodRealm, LuaMemberKey, LuaType, LuaTypeDeclId, VirtualWorkspace,
        semantic::find_members_with_key_in_workspace_for_file,
    };
    use glua_parser::{LuaAstNode, LuaExpr, LuaIndexExpr, LuaNameExpr};

    fn index_expr_type(ws: &VirtualWorkspace, file_id: crate::FileId, text: &str) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let index_expr = semantic_model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .find(|expr| expr.syntax().text() == text)
            .expect("index expression");
        semantic_model
            .infer_expr(LuaExpr::IndexExpr(index_expr))
            .expect("index expression type")
    }

    /// The class a type names, through the instances `vgui.Create` sites wrap it in.
    fn created_class(typ: LuaType) -> LuaType {
        match typ {
            LuaType::Instance(instance) => created_class(instance.get_base().clone()),
            typ => typ,
        }
    }

    fn installed_panel_workspace() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "annotations/installed_panel_api.lua",
            r#"
            ---@class Panel
            ---@field Receive fun(value: number)
            Panel = {}
            ---@param width number
            ---@param height number
            function Panel:Paint(width, height) end
            ---@class DLabel: Panel
            DLabel = {}
            ---@class DPanel: Panel
            DPanel = {}
            ---@class DDragBase: Panel
            DDragBase = {}
            ---@param drop number
            ---@param pnl Panel
            function DDragBase:UpdateDropTarget(drop, pnl) end
            ---@class Color
            local Color = {}
            ---@param value number
            function need_number(value) end
            ---@param value string
            function need_string(value) end
            ---@param value Color
            function need_color(value) end
        "#,
        );
        ws
    }

    fn installed_param_source(
        ws: &VirtualWorkspace,
        file: crate::FileId,
        name: &str,
    ) -> crate::semantic::ParamInferenceSource {
        let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
        let read = model
            .get_root()
            .descendants::<LuaNameExpr>()
            .find(|read| read.syntax().text() == name)
            .unwrap();
        let decl = model
            .get_db()
            .get_decl_index()
            .get_decl_tree(&file)
            .unwrap()
            .find_local_decl(name, read.get_position())
            .unwrap();
        let source = crate::semantic::infer_param_source(
            model.get_db(),
            &mut model.get_cache().borrow_mut(),
            decl,
        )
        .unwrap();
        source
    }

    #[test]
    fn installed_panel_receivers_are_contextual_and_scalar_contracts_stay_concrete() {
        use crate::semantic::ParamInferenceSource;
        for (path, source, receiver) in [
            (
                "lua/vgui/dhorizontalscroller.lua",
                r#"
                local PANEL = {}
                function PANEL:Init()
                    self.pnlCanvas = vgui.Create("DDragBase", self)
                    self.pnlCanvas.UpdateDropTarget = function(Canvas, drop, pnl)
                        DDragBase.UpdateDropTarget(Canvas, drop, pnl)
                    end
                end
                vgui.Register("DHorizontalScroller", PANEL, "Panel")
            "#,
                "Canvas",
            ),
            (
                "lua/menu/openurl.lua",
                r#"
                local PANEL = {}
                function PANEL:Init()
                    self.CustomPanel = vgui.Create("DLabel", self)
                    ---@type Color
                    local color
                    self.CustomPanel.Color = color
                    self.CustomPanel.Paint = function(s, w, h)
                        need_number(w)
                        need_number(h)
                        need_color(s.Color)
                    end
                end
                vgui.Register("OpenURLProbe", PANEL, "Panel")
            "#,
                "s",
            ),
            (
                "lua/glide/client/vgui/vehicle_layout_editor_compact.lua",
                r#"
                local PANEL = {}
                function PANEL:Init()
                    self.resizeHandle = vgui.Create("DPanel", self)
                    self.resizeHandle.animHover = 0
                    self.resizeHandle.Paint = function(s, w, h)
                        s.animHover = s.animHover + 1
                        need_number(w)
                        need_number(h)
                        need_number(s.animHover)
                    end
                end
                vgui.Register("LayoutEditorProbe", PANEL, "Panel")
            "#,
                "s",
            ),
        ] {
            let mut ws = installed_panel_workspace();
            let file = ws.def_file(path, source);
            assert_eq!(
                installed_param_source(&ws, file, receiver),
                ParamInferenceSource::Contextual,
                "{path}"
            );
            let model = ws.analysis.compilation.get_semantic_model(file).unwrap();
            let read = model
                .get_root()
                .descendants::<LuaNameExpr>()
                .find(|read| read.syntax().text() == receiver)
                .unwrap();
            let receiver_type = model.infer_expr(LuaExpr::NameExpr(read)).unwrap();
            let owner = match receiver {
                "Canvas" => "self.pnlCanvas",
                _ if path == "lua/menu/openurl.lua" => "self.CustomPanel",
                _ => "self.resizeHandle",
            };
            assert_eq!(
                created_class(receiver_type),
                created_class(index_expr_type(&ws, file, owner)),
                "{path}"
            );
            if receiver == "s" {
                assert_eq!(
                    installed_param_source(&ws, file, "w"),
                    ParamInferenceSource::Explicit,
                    "{path}"
                );
            }
            let reports = ws
                .analysis
                .diagnose_file(file, tokio_util::sync::CancellationToken::new())
                .unwrap();
            for code in [
                crate::DiagnosticCode::InferUnguardedChild,
                crate::DiagnosticCode::UndefinedField,
                crate::DiagnosticCode::ParamTypeMismatch,
            ] {
                assert!(
                    reports.iter().all(|report| report.code
                        != Some(lsp_types::NumberOrString::String(
                            code.get_name().to_string(),
                        ))),
                    "{path}: {reports:?}"
                );
            }
        }
    }

    #[test]
    fn installed_callbacks_keep_explicit_receivers_and_non_receiver_parameter_contracts() {
        use crate::semantic::ParamInferenceSource;
        let mut ws = installed_panel_workspace();
        let mut config = ws.get_emmyrc();
        config.strict.strict_type_coercion = true;
        ws.update_emmyrc(config);
        let file = ws.def_file(
            "lua/autorun/client/installed_contract_controls.lua",
            r#"
            local label = vgui.Create("DLabel")
            ---@param explicit Panel
            label.Paint = function(explicit, w, h)
                need_number(explicit)
            end
            label.Receive = function(value)
                need_string(value)
            end
        "#,
        );
        assert_eq!(
            installed_param_source(&ws, file, "explicit"),
            ParamInferenceSource::Explicit
        );
        assert_eq!(
            installed_param_source(&ws, file, "value"),
            ParamInferenceSource::Explicit
        );
        assert_eq!(param_mismatches(&mut ws, file), 2);
    }

    #[test]
    fn installed_receiver_provenance_follows_annotation_edits_delete_and_reopen() {
        use crate::semantic::ParamInferenceSource;
        let mut ws = installed_panel_workspace();
        let path = "lua/autorun/client/installed_receiver_edit.lua";
        let borrowed = r#"
            local label = vgui.Create("DLabel")
            label.Paint = function(s, w, h)
                local receiver = s
            end
        "#;
        let annotated = borrowed.replace("label.Paint =", "---@param s Panel\nlabel.Paint =");
        for (source, expected) in [
            (borrowed, ParamInferenceSource::Contextual),
            (annotated.as_str(), ParamInferenceSource::Explicit),
            (borrowed, ParamInferenceSource::Contextual),
        ] {
            let file = ws.def_file(path, source);
            assert_eq!(installed_param_source(&ws, file, "s"), expected);
        }
        let uri = ws.virtual_url_generator.new_uri(path);
        let _ = ws.analysis.update_file_by_uri(&uri, None);
        let file = ws.def_file(path, &annotated);
        assert_eq!(
            installed_param_source(&ws, file, "s"),
            ParamInferenceSource::Explicit
        );
    }

    /// A local function passed by name as a callback takes the callback's
    /// parameter types, as a closure written in its place does; a parameter it
    /// documents itself keeps its own type, and a direct call of it is not
    /// held to the callback's contract.
    #[test]
    fn a_local_function_passed_as_a_callback_takes_its_param_types() {
        let source = r#"
            ---@param name string
            ---@param callback fun(ply: number, cmd: string, args: string[], argStr: string)
            local function add_command(name, callback) end

            ---@param cmd string?
            local function handler(ply, cmd, args)
                first_arg = args[1]
                own_cmd = cmd
            end
            add_command("x", handler)
            handler(1, nil, { 0 })
            "#;
        let mut ws = VirtualWorkspace::new();
        ws.def(source);

        assert_eq!(ws.expr_ty("first_arg"), ws.ty("string"));
        assert_eq!(ws.expr_ty("own_cmd"), ws.ty("string?"));
        for code in [
            crate::DiagnosticCode::ParamTypeMismatch,
            crate::DiagnosticCode::MissingParameter,
        ] {
            let mut ws = VirtualWorkspace::new();
            assert!(ws.check_code_for(code, source), "{code:?}");
        }
    }

    #[test]
    fn test_closure_param_infer() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"

        ---@class EventData
        ---@field name string

        ---@class EventDispatcher
        ---@field pre fun(self:EventDispatcher,callback:fun(context:EventData))
        local EventDispatcher = {}

        EventDispatcher:pre(function(context)
            b = context
        end)
        "#,
        );

        let ty = ws.expr_ty("b");
        let expected = ws.ty("EventData");
        assert_eq!(ty, expected);
    }

    #[test]
    fn unannotated_function_callback_infers_table_param_from_direct_invocations() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let file_ids = ws.def_files(vec![
            (
                "lua/autorun/shared/api.lua",
                r#"
                ---@class CallbackEntity
                CallbackApi = {}

                function CallbackApi.Read(callback)
                    ---@type CallbackEntity
                    local proc
                    local data = { proc = proc }
                    callback(false, data, "failed")
                    callback(true, data)
                end
                "#,
            ),
            (
                "lua/autorun/shared/consumer.lua",
                r#"
                CallbackApi.Read(function(ok, data, err)
                    callback_ok = ok
                    callback_proc = data.proc
                    callback_err = err
                end)
                "#,
            ),
        ]);

        let expected_entity = ws.ty("CallbackEntity");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_ids[1])
            .expect("consumer semantic model");
        let param_type = |name: &str| {
            let param = semantic_model
                .get_root()
                .descendants::<LuaNameExpr>()
                .find(|param| param.get_name_text().as_deref() == Some(name))
                .expect("callback parameter use");
            semantic_model
                .get_semantic_info(param.syntax().clone().into())
                .expect("callback parameter semantic info")
                .display_typ()
                .clone()
        };

        assert_eq!(param_type("ok"), LuaType::Boolean);
        let proc_expr = semantic_model
            .get_root()
            .descendants::<LuaIndexExpr>()
            .find(|expr| expr.syntax().text() == "data.proc")
            .expect("callback data.proc expression");
        assert_eq!(
            semantic_model
                .infer_expr(LuaExpr::IndexExpr(proc_expr))
                .expect("callback proc type"),
            expected_entity
        );
        assert_eq!(ws.humanize_type(param_type("err")), "string?");
    }

    #[test]
    fn callback_table_param_refreshes_after_callee_edit_and_reopen() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "lua/autorun/shared/types.lua",
            "---@class CallbackEntityA\n---@class CallbackEntityB\n",
        );
        let api_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/shared/callback_api.lua");
        let api_source = |entity_type: &str| {
            format!(
                r#"
                CallbackApi = {{}}
                function CallbackApi.Read(callback)
                    ---@type {entity_type}
                    local proc
                    local data = {{}}
                    data.proc = proc
                    callback(data)
                end
                "#,
            )
        };
        ws.analysis
            .update_file_by_uri(&api_uri, Some(api_source("CallbackEntityA")))
            .map(|(id, _)| id)
            .expect("initial callback API");
        let consumer_file_id = ws.def_file(
            "lua/autorun/shared/callback_consumer.lua",
            r#"
            CallbackApi.Read(function(data)
                callback_proc = data.proc
            end)
            "#,
        );

        assert_eq!(
            index_expr_type(&ws, consumer_file_id, "data.proc"),
            ws.ty("CallbackEntityA")
        );

        ws.analysis
            .update_file_by_uri(&api_uri, Some(api_source("CallbackEntityB")))
            .map(|(id, _)| id)
            .expect("edited callback API");
        assert_eq!(
            index_expr_type(&ws, consumer_file_id, "data.proc"),
            ws.ty("CallbackEntityB")
        );

        ws.analysis
            .remove_file_by_uri(&api_uri)
            .0
            .expect("removed callback API");
        ws.analysis
            .update_file_by_uri(&api_uri, Some(api_source("CallbackEntityA")))
            .map(|(id, _)| id)
            .expect("reopened callback API");
        assert_eq!(
            index_expr_type(&ws, consumer_file_id, "data.proc"),
            ws.ty("CallbackEntityA")
        );
    }

    #[test]
    fn test_function_param_inherit() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
        ---@alias Outfit_t table

        ---@class Creature
        ---@field onChangeOutfit fun(self:Creature, outfit:Outfit_t):boolean
        ---@overload fun(id:integer):Creature?
        Creature = {}

        function Creature:onChangeOutfit(outfit)
            a = outfit
        end

        "#,
        );

        let ty = ws.expr_ty("a");
        let expected = ws.ty("Outfit_t");
        assert_eq!(ty, expected);
    }

    #[test]
    fn test_table_field_function_param() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@alias ProxyHandler.Getter fun(self: self, raw: any, key: any, receiver: table): any

            ---@class ProxyHandler
            ---@field get ProxyHandler.Getter
        "#,
        );

        ws.def(
            r#"

        ---@class A: ProxyHandler
        local A

        function A:get(target, key, receiver, name)
            a = self
        end
                "#,
        );
        let ty = ws.expr_ty("a");
        let expected = ws.ty("A");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));

        ws.def(
            r#"

        ---@class B: ProxyHandler
        local B

        B.get = function(self, target, key, receiver, name)
            b = self
        end
                "#,
        );
        let ty = ws.expr_ty("b");
        let expected = ws.ty("B");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));

        ws.def(
            r#"
        ---@class C: ProxyHandler
        local C = {
            get = function(self, target, key, receiver, name)
                c = self
            end,
        }
                "#,
        );
        let ty = ws.expr_ty("c");
        let expected = ws.ty("C");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_table_field_function_param_2() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class ProxyHandler
            local P

            ---@param raw any
            ---@param key any
            ---@param receiver table
            ---@return any
            function P:get(raw, key, receiver) end
            "#,
        );

        ws.def(
            r#"
            ---@class A: ProxyHandler
            local A

            function A:get(raw, key, receiver)
                a = receiver
            end
            "#,
        );
        let ty = ws.expr_ty("a");
        let expected = ws.ty("table");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_table_field_function_param_3() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class SimpleClass.Meta
            ---@field __defineSet fun(self: self, key: string, f: fun(self: self, value: any))

            ---@class Dep:  SimpleClass.Meta
            local Dep
            Dep:__defineSet('subs', function(self, value)
                a  = self
            end)
            "#,
        );
        let ty = ws.expr_ty("a");
        let expected = ws.ty("Dep");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_table_field_function_param_4() {
        let mut ws = VirtualWorkspace::new();
        ws.def(r#"
                ---@alias ProxyHandler.Getter fun(self: self, raw: any, key: any, receiver: table): any

                ---@class ProxyHandler
                ---@field get? ProxyHandler.Getter
            "#
        );

        ws.def(
            r#"
            ---@class ShallowUnwrapHandlers: ProxyHandler
            local ShallowUnwrapHandlers = {
                get = function(self, target, key, receiver)
                    a = self
                end,
            }
            "#,
        );
        let ty = ws.expr_ty("a");
        let expected = ws.ty("ShallowUnwrapHandlers");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn table_literal_assigned_to_declared_field_contextualizes_nested_closure() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class ContextEntityA
            ---@class ContextEntityB

            ---@class ContextHolder
            ---@field condition (fun(id: string, ent: ContextEntityA|ContextEntityB): boolean?)?

            ---@class ContextMeta
            ---@field templates table<string, ContextHolder>?

            ---@type ContextMeta
            local meta = {}

            meta.templates = {
                example = {
                    condition = function(id, ent)
                        inferred_condition_id = id
                        inferred_condition_ent = ent
                    end,
                },
            }
            "#,
        );

        assert_eq!(ws.expr_ty("inferred_condition_id"), LuaType::String);
        let actual_ent = ws.expr_ty("inferred_condition_ent");
        let expected_ent = ws.ty("ContextEntityA|ContextEntityB");
        assert_eq!(ws.humanize_type(actual_ent), ws.humanize_type(expected_ent));
    }

    #[test]
    fn table_literal_assigned_to_field_of_return_typed_value_contextualizes_nested_closure() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class ReturnContextEntity

            ---@class ReturnContextHolder
            ---@field condition fun(id: string, ent: ReturnContextEntity): boolean?

            ---@class ReturnContextMeta
            ---@field templates table<string, ReturnContextHolder>

            ---@return ReturnContextMeta
            local function new_meta()
                return {}
            end

            local meta = new_meta()
            meta.templates = {
                example = {
                    condition = function(id, ent)
                        inferred_return_condition_id = id
                        inferred_return_condition_ent = ent
                    end,
                },
            }
            "#,
        );

        assert_eq!(ws.expr_ty("inferred_return_condition_id"), LuaType::String);
        let actual_ent = ws.expr_ty("inferred_return_condition_ent");
        let expected_ent = ws.ty("ReturnContextEntity");
        assert_eq!(ws.humanize_type(actual_ent), ws.humanize_type(expected_ent));
    }

    #[test]
    fn table_literal_assigned_to_field_of_generic_value_contextualizes_nested_closure() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class GenericContextEntity

            ---@class GenericContextHolder
            ---@field condition fun(id: string, ent: GenericContextEntity): boolean?

            ---@class GenericContextMeta<T>
            ---@field templates table<string, T>

            ---@type GenericContextMeta<GenericContextHolder>
            local meta = {}
            meta.templates = {
                example = {
                    condition = function(id, ent)
                        inferred_generic_condition_id = id
                        inferred_generic_condition_ent = ent
                    end,
                },
            }
            "#,
        );

        assert_eq!(ws.expr_ty("inferred_generic_condition_id"), LuaType::String);
        let actual_ent = ws.expr_ty("inferred_generic_condition_ent");
        let expected_ent = ws.ty("GenericContextEntity");
        assert_eq!(ws.humanize_type(actual_ent), ws.humanize_type(expected_ent));
    }

    #[test]
    fn test_issue_350() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                --- @param x string|fun(args: string[])
                function cmd(x) end
            "#,
        );

        ws.def(
            r#"
                cmd(function(args)
                a = args -- should be string[]
                end)
            "#,
        );
        let ty = ws.expr_ty("a");
        let expected = ws.ty("string[]");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_callback_union_order_selects_deterministic_doc_function_variant() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                ---@alias CallbackString fun(arg: string)
                ---@alias CallbackInteger fun(arg: integer)

                ---@param cb CallbackString|CallbackInteger
                function takes_union_first(cb) end

                ---@param cb CallbackInteger|CallbackString
                function takes_union_second(cb) end

                takes_union_first(function(arg)
                    callback_union_first = arg
                end)

                takes_union_second(function(arg)
                    callback_union_second = arg
                end)
            "#,
        );

        let first_ty = ws.expr_ty("callback_union_first");
        let second_ty = ws.expr_ty("callback_union_second");
        assert_eq!(
            ws.humanize_type(first_ty),
            ws.humanize_type(second_ty),
            "callback inference should be independent of union member order"
        );
    }

    #[test]
    fn test_field_doc_function() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class ClosureTest
            ---@field e fun(a: string, b: boolean)
            ---@field e fun(a: number, b: boolean)
            local Test

            function Test.e(a, b)
            end
            A = Test.e
            "#,
        );
        // This has to be written this way: `A = a` cannot yield the actual type of `a`, `A` is inferred independently and cached before `Test.e` is inferred
        let ty = ws.expr_ty("A");
        let expected_a = ws.ty("string|number");

        match ty {
            LuaType::Union(union) => {
                let types = union.into_vec();
                let signature = types
                    .iter()
                    .last()
                    .and_then(|t| match t {
                        LuaType::Signature(id) => {
                            ws.get_db_mut().get_signature_index_mut().get_mut(id)
                        }
                        _ => None,
                    })
                    .expect("Expected a function type");

                let param_type = signature
                    .get_param_info_by_name("a")
                    .map(|p| p.type_ref.clone())
                    .expect("Parameter 'a' not found");

                assert_eq!(param_type, expected_a);
            }
            _ => panic!("Expected a union type"),
        }
    }

    #[test]
    fn test_field_doc_function_2() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class ClosureTest
            local Test

            ---@overload fun(a: string, b: number)
            ---@overload fun(a: number, b: number)
            function Test.e(a, b)
                A = a
                B = b
            end
            "#,
        );

        {
            let ty = ws.expr_ty("A");
            let expected = ws.ty("string|number");
            assert_eq!(ty, expected);
        }

        {
            let ty = ws.expr_ty("B");
            let expected = ws.ty("number");
            assert_eq!(ty, expected);
        }
    }

    #[test]
    fn test_field_doc_function_3() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class ClosureTest
            ---@field e fun(a: string, b: number) -- 不在 overload 时必须声明 self 才被视为方法
            ---@field e fun(a: number, b: number)
            local Test

            function Test:e(a, b) -- `:`声明
                A = a
            end
            "#,
        );
        let ty = ws.expr_ty("A");
        let expected = ws.ty("number");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_issue_416() {
        let mut ws = VirtualWorkspace::new();
        ws.def_files(vec![
            (
                "test.lua",
                r#"
                ---@class CustomEvent
                ---@field private custom_event_manager? EventManager
                local M = {}

                ---@return EventManager
                function newEventManager()
                end

                function M:event_on()
                    if not self.custom_event_manager then
                        self.custom_event_manager = newEventManager()
                    end
                    B = self.custom_event_manager
                    local trigger = self.custom_event_manager:get_trigger()
                    A = trigger
                    return trigger
                end
            "#,
            ),
            (
                "test2.lua",
                r#"
                require "test1"
                ---@class Trigger

                ---@class EventManager
                local EventManager

                ---@return Trigger
                function EventManager:get_trigger()
                end
            "#,
            ),
        ]);

        let ty = ws.expr_ty("A");
        let expected = ws.ty("Trigger");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_field_doc_function_4() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                ---@alias Trigger.CallBack fun(trg: Trigger, ...): any, any, any, any

                ---@class CustomEvent1
                ---@field event_on fun(self: self, event_name:string, callback:Trigger.CallBack):Trigger
                ---@field event_on fun(self: self, event_name:string, args:any[] | any, callback:Trigger.CallBack):Trigger
                local M


                function M:event_on(...)
                    local event_name, args, callback = ...
                    A = args
                end

            "#,
        );
        let ty = ws.expr_ty("A");
        let expected = ws.ty("any");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_field_doc_function_5() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                ---@alias Trigger.CallBack fun(trg: Trigger, ...): any, any, any, any

                ---@class CustomEvent1
                local M

                ---@overload fun(self: self, event_name:string, callback:Trigger.CallBack):Trigger
                ---@overload fun(self: self, event_name:string, args:any[] | any, callback:Trigger.CallBack):Trigger
                function M:event_on(...)
                    local event_name, args, callback = ...
                    A = args
                end

            "#,
        );
        let ty = ws.expr_ty("A");
        let expected = ws.ty("any");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_issue_498() {
        let mut ws = VirtualWorkspace::new();
        ws.def_files(vec![
            (
                "test.lua",
                r#"
                ---@class CustomEvent
                ---@field private custom_event_manager? EventManager
                local M = {}

                function M:event_on()
                    if not self.custom_event_manager then
                        self.custom_event_manager = New 'EventManager' (self)
                    end
                    local trigger = self.custom_event_manager:get_trigger()
                    A = trigger
                    return trigger
                end
            "#,
            ),
            (
                "test2.lua",
                r#"
                ---@class Trigger

                ---@class EventManager
                ---@overload fun(object?: table): self
                local EventManager

                ---@return Trigger
                function EventManager:get_trigger()
                end
            "#,
            ),
            (
                "class.lua",
                r#"
                local M = {}

                ---@generic T: string
                ---@param name `T`
                ---@param tbl? table
                ---@return T
                function M.declare(name, tbl)
                end
                return M
            "#,
            ),
            (
                "init.lua",
                r#"
                New = require "class".declare
            "#,
            ),
        ]);
        let ty = ws.expr_ty("A");
        let expected = ws.ty("Trigger");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_param_function_is_alias() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class LocalTimer
            ---@alias LocalTimer.OnTimer fun(timer: LocalTimer, count: integer, ...: any)

            ---@param on_timer LocalTimer.OnTimer
            ---@return LocalTimer
            function loop_count(on_timer)
            end

            loop_count(function(timer, count)
                A = timer
            end)
            "#,
        );
        let ty = ws.expr_ty("A");
        let expected = ws.ty("LocalTimer");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_issue_791() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@alias HookAlias fun(a:integer)

            ---@class TypeA
            ---@field hook HookAlias

            ---@class TypeB
            ---@field hook fun(a:integer)

            ---@param d TypeA
            function fnA(d) end

            ---@param d TypeB
            function fnB(d) end

            fnA({ hook = function(obj) a = obj end }) -- obj is any, not integer
            "#,
        );
        let ty = ws.expr_ty("a");
        let expected = ws.ty("integer");
        assert_eq!(ty, expected);
    }

    #[test]
    fn test_local_table_field_function_param_infers_from_call_argument_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class ModelEntity
            ---@field GetModel fun(self: ModelEntity): string

            ---@class SkeletonConvertor
            ---@field IsApplicable fun(self: SkeletonConvertor, ent: ModelEntity): boolean

            ---@param builder SkeletonConvertor
            function register(builder) end

            local Builder = {
                IsApplicable = function(self, ent)
                    A = ent
                    B = ent:GetModel()
                    local model = ent:GetModel()
                    C = model
                    return true
                end
            }

            register(Builder)
            "#,
        );
        let ty = ws.expr_ty("A");
        let expected = ws.ty("ModelEntity");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
        let ty = ws.expr_ty("B");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
        let ty = ws.expr_ty("C");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_local_table_field_function_param_infers_from_overload_call_argument_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class ModelEntity
            ---@field GetModel fun(self: ModelEntity): string

            ---@class SkeletonConvertor
            ---@field IsApplicable fun(self: SkeletonConvertor, ent: ModelEntity): boolean

            list = {}

            ---@overload fun(identifier: "SkeletonConvertor", key: string, item: SkeletonConvertor)
            ---@param identifier string
            ---@param key any
            ---@param item any
            function list.Set(identifier, key, item) end

            local Builder = {
                IsApplicable = function(self, ent)
                    A = ent
                    B = ent:GetModel()
                    local model = ent:GetModel()
                    C = model
                    return true
                end
            }

            list.Set("SkeletonConvertor", "TF2_engineer", Builder)
            "#,
        );
        let ty = ws.expr_ty("A");
        let expected = ws.ty("ModelEntity");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
        let ty = ws.expr_ty("B");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
        let ty = ws.expr_ty("C");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_local_table_field_function_param_infers_from_cross_file_overload_call_argument_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class ModelEntity
            ---@field GetModel fun(self: ModelEntity): string

            ---@class SkeletonConvertor
            ---@field IsApplicable fun(self: SkeletonConvertor, ent: ModelEntity): boolean

            list = {}

            ---@overload fun(identifier: "SkeletonConvertor", key: string, item: SkeletonConvertor)
            ---@param identifier string
            ---@param key any
            ---@param item any
            function list.Set(identifier, key, item) end
            "#,
        );
        ws.def(
            r#"
            local Builder = {
                IsApplicable = function(self, ent)
                    A = ent
                    B = ent:GetModel()
                    local model = ent:GetModel()
                    C = model
                    return true
                end
            }

            list.Set("SkeletonConvertor", "TF2_engineer", Builder)
            "#,
        );

        let ty = ws.expr_ty("A");
        let expected = ws.ty("ModelEntity");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
        let ty = ws.expr_ty("B");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
        let ty = ws.expr_ty("C");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_dot_function_param_inherit() {
        // Tests that dot-style function definitions inherit param types from
        // annotated Signatures (e.g. TOOL.BuildCPanel pattern in Garry's Mod)
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class ControlPanel
            ---@field AddControl fun(self: ControlPanel, type: string, controlinfo: table): Panel

            ---@class Tool
            ---@field BuildCPanel fun(panel: ControlPanel)

            ---@class TOOL : Tool
            TOOL = {}

            ---@param panel ControlPanel
            function TOOL.BuildCPanel(panel) end
            "#,
        );

        ws.def(
            r#"
            function TOOL.BuildCPanel(panel)
                a = panel
            end
            "#,
        );

        let ty = ws.expr_ty("a");
        let expected = ws.ty("ControlPanel");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn inherited_param_uses_later_superclass_with_usable_contract() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class UntypedBase
            ---@field Run function
            local UntypedBase = {}

            ---@class TypedBase
            ---@field Run fun(value: string)
            local TypedBase = {}

            ---@class MultiBaseChild : UntypedBase, TypedBase
            local MultiBaseChild = {}

            function MultiBaseChild.Run(value)
                later_super_param = value
            end
            "#,
        );

        assert_eq!(ws.expr_ty("later_super_param"), LuaType::String);
    }

    #[test]
    fn inherited_param_from_generic_base_method_takes_the_template_constraint() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class GenericBase
            local GenericBase = {}

            ---@generic T : GenericBase
            ---@param name `T`
            ---@param fallback T
            function GenericBase:Make(name, fallback) end

            ---@class GenericChild : GenericBase
            local GenericChild = {}

            function GenericChild:Make(name, fallback)
                inherited_template_name = name
                inherited_template_fallback = fallback
            end
            "#,
        );

        assert_eq!(ws.expr_ty("inherited_template_name"), LuaType::String);
        let fallback = ws.expr_ty("inherited_template_fallback");
        assert_eq!(ws.humanize_type(fallback), "GenericBase");
    }

    #[test]
    fn test_stool_buildcpanel_param_inherits_global_tool_contract() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);
        ws.def_file(
            "library/tool.lua",
            r#"
            ---@meta
            ---@class ControlPanel
            ---@type fun(panel: ControlPanel, ...any)
            TOOL.BuildCPanel = nil
            "#,
        );
        ws.def_file(
            "lua/weapons/gmod_tool/stools/context_test.lua",
            r#"
            function TOOL.BuildCPanel(panel)
                inferred_panel = panel
            end
            "#,
        );

        let ty = ws.expr_ty("inferred_panel");
        let expected = ws.ty("ControlPanel");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_explicit_member_function_type_overrides_inherited_contract() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class ExplicitParent
            ---@field Run fun(value: string)
            local ExplicitParent = {}

            ---@class ExplicitChild : ExplicitParent
            local ExplicitChild = {}

            ---@type fun(value: number)
            ExplicitChild.Run = function(value)
                explicit_member_value = value
            end
            "#,
        );

        let ty = ws.expr_ty("explicit_member_value");
        let expected = ws.ty("number");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_inherited_member_contract_respects_main_workspace_visibility() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.workspace.enable_isolation = true;
        ws.update_emmyrc(emmyrc);
        let other_workspace = ws
            .virtual_url_generator
            .base
            .parent()
            .expect("virtual workspace parent")
            .join("other_workspace");
        ws.analysis.add_main_workspace(other_workspace.clone());
        let other_uri =
            lsp_types::Uri::parse_from_file_path(&other_workspace.join("base.lua")).unwrap();
        let other_file_id = ws
            .analysis
            .update_file_by_uri(
                &other_uri,
                Some(
                    r#"
            ---@class WorkspaceBase
            ---@field Run fun(value: number)
            "#
                    .to_string(),
                ),
            )
            .map(|(id, _)| id)
            .expect("other workspace file");
        let main_file_id = ws.def_file(
            "base.lua",
            r#"
            ---@class WorkspaceBase
            ---@field Run fun(value: string)
            "#,
        );
        let caller_file_id = ws.def_file(
            "override.lua",
            r#"
            ---@class WorkspaceChild : WorkspaceBase
            local WorkspaceChild = {}

            function WorkspaceChild.Run(value)
                workspace_member_value = value
            end
            "#,
        );

        let expected_contract = ws.ty("fun(value: string)");
        let module_index = ws.analysis.compilation.get_db().get_module_index();
        assert_ne!(
            module_index.get_workspace_id(other_file_id),
            module_index.get_workspace_id(main_file_id)
        );
        assert_eq!(
            module_index.get_workspace_id(main_file_id),
            module_index.get_workspace_id(caller_file_id)
        );
        let caller_workspace_id = module_index
            .get_workspace_id(caller_file_id)
            .expect("caller workspace");
        let inherited_members = find_members_with_key_in_workspace_for_file(
            ws.analysis.compilation.get_db(),
            &LuaType::Ref(LuaTypeDeclId::global("WorkspaceBase")),
            LuaMemberKey::name("Run"),
            false,
            caller_workspace_id,
            caller_file_id,
        )
        .expect("visible inherited member");
        assert_eq!(
            ws.humanize_type(inherited_members[0].typ.clone()),
            ws.humanize_type(expected_contract)
        );

        let ty = ws.expr_ty("workspace_member_value");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    fn infer_scripted_class_param_from_workspace_super_edge(
        enable_isolation: Option<bool>,
        current_super: Option<(&str, &str)>,
    ) -> LuaType {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        if let Some(enable_isolation) = enable_isolation {
            emmyrc.workspace.enable_isolation = enable_isolation;
        }
        ws.update_emmyrc(emmyrc);

        let other_workspace = ws
            .virtual_url_generator
            .base
            .parent()
            .expect("virtual workspace parent")
            .join("other_workspace");
        ws.analysis.add_main_workspace(other_workspace.clone());
        let other_uri = lsp_types::Uri::parse_from_file_path(
            &other_workspace.join("lua/weapons/gmod_tool/stools/context_test.lua"),
        )
        .expect("other workspace uri");
        ws.analysis
            .update_file_by_uri(
                &other_uri,
                Some(
                    r#"
                ---@class TOOL.context_test : WrongBase
                TOOL = {}
                "#
                    .to_string(),
                ),
            )
            .map(|(id, _)| id);

        let (base_contract, class_contract) = current_super.map_or_else(
            || (
                "---@class WrongBase\n---@field CustomRun fun(value: string)\nlocal WrongBase = {}"
                    .to_string(),
                "---@class TOOL.context_test".to_string(),
            ),
            |(base, param_type)| {
                (
                    format!(
                        "---@class WrongBase\n---@field CustomRun fun(value: string)\nlocal WrongBase = {{}}\n---@class {base}\n---@field CustomRun fun(value: {param_type})\nlocal {base} = {{}}"
                    ),
                    format!("---@class TOOL.context_test : {base}"),
                )
            },
        );
        ws.def_file(
            "lua/weapons/gmod_tool/stools/context_test.lua",
            &format!(
                r#"
                {base_contract}
                {class_contract}
                TOOL = {{}}

                function TOOL.CustomRun(value)
                    inherited_workspace_param = value
                end
                "#
            ),
        );

        ws.expr_ty("inherited_workspace_param")
    }

    #[test]
    fn inherited_scripted_class_param_ignores_other_main_workspace_edges_with_isolation() {
        assert_eq!(
            infer_scripted_class_param_from_workspace_super_edge(Some(true), None),
            LuaType::Unknown
        );
    }

    #[test]
    fn inherited_scripted_class_param_uses_current_edge_with_isolation() {
        assert_eq!(
            infer_scripted_class_param_from_workspace_super_edge(
                Some(true),
                Some(("RightBase", "number")),
            ),
            LuaType::Number
        );
    }

    #[test]
    fn inherited_scripted_class_param_prefers_current_workspace_edge_without_isolation() {
        assert_eq!(
            infer_scripted_class_param_from_workspace_super_edge(
                Some(false),
                Some(("RightBase", "number")),
            ),
            LuaType::Number
        );
    }

    #[test]
    fn inherited_scripted_class_param_keeps_other_main_workspace_edges_by_default() {
        assert_eq!(
            infer_scripted_class_param_from_workspace_super_edge(None, None),
            LuaType::String
        );
    }

    #[test]
    fn inherited_member_contract_rejects_branch_realm_edges_at_every_hop() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let edge_source = |realm| {
            format!(
                r#"
            ---@class WrongBase
            ---@field Run fun(value: string)

            if {realm} then
                ---@class RealmMid : WrongBase
                local RealmMid = {{}}
            end
            "#
            )
        };
        let edge_uri = ws.virtual_url_generator.new_uri("sh_contract.lua");
        ws.analysis
            .update_file_by_uri(&edge_uri, Some(edge_source("CLIENT")))
            .map(|(id, _)| id)
            .expect("client edge file");
        ws.def_file(
            "sh_override.lua",
            r#"
            ---@class RightBase
            ---@field Run fun(value: number)

            ---@class RealmMid : RightBase
            local RealmMid = {}

            ---@class RealmChild : RealmMid
            local RealmChild = {}

            if SERVER then
                function RealmChild.Run(value)
                    realm_edge_param = value
                end
            end
            "#,
        );

        assert_eq!(ws.expr_ty("realm_edge_param"), LuaType::Number);
    }

    #[test]
    fn registered_entity_contract_uses_base_source_realm() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        let registration_file_id = ws.def_file(
            "lua/sh_registration.lua",
            r#"
            ---@class WrongEntityBase
            ---@field Run fun(value: string)
            local WrongEntityBase = {}

            if CLIENT then
                DEFINE_BASECLASS("WrongEntityBase")
            end

            local ENT = {}
            scripted_ents.Register(ENT, "RealmRegisteredEntity")
            "#,
        );
        ws.def_file(
            "lua/sv_override.lua",
            r#"
            ---@class RightEntityBase
            ---@field Run fun(value: number)
            local RightEntityBase = {}

            ---@class RealmRegisteredEntity : RightEntityBase
            local RealmRegisteredEntity = {}

            function RealmRegisteredEntity.Run(value)
                registered_entity_realm_param = value
            end
            "#,
        );

        let db = ws.get_db_mut();
        let wrong_base = LuaType::Ref(LuaTypeDeclId::global("WrongEntityBase"));
        let wrong_edge = db
            .get_type_index()
            .get_super_type_entries(&LuaTypeDeclId::global("RealmRegisteredEntity"))
            .and_then(|entries| entries.iter().find(|entry| entry.value.typ == wrong_base))
            .expect("registered entity base edge");
        assert_eq!(wrong_edge.file_id, registration_file_id);
        assert_eq!(
            db.get_gmod_infer_index()
                .get_realm_at_offset(&registration_file_id, wrong_edge.value.source_range.start()),
            GmodRealm::Client
        );

        assert_eq!(ws.expr_ty("registered_entity_realm_param"), LuaType::Number);
    }

    #[test]
    fn inherited_member_contract_rejects_isolated_intermediate_edge() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.workspace.enable_isolation = true;
        ws.update_emmyrc(emmyrc);

        let other_workspace = ws
            .virtual_url_generator
            .base
            .parent()
            .expect("virtual workspace parent")
            .join("other_workspace");
        ws.analysis.add_main_workspace(other_workspace.clone());
        let other_uri =
            lsp_types::Uri::parse_from_file_path(&other_workspace.join("lua/foreign_contract.lua"))
                .expect("other workspace uri");
        ws.analysis
            .update_file_by_uri(
                &other_uri,
                Some(
                    r#"
                ---@class WorkspaceMid : WorkspaceContract
                local WorkspaceMid = {}
                "#
                    .to_string(),
                ),
            )
            .map(|(id, _)| id);
        ws.def_file(
            "lua/current_override.lua",
            r#"
            ---@class WorkspaceContract
            ---@field Run fun(value: string)
            local WorkspaceContract = {}

            ---@class WorkspaceMid
            local WorkspaceMid = {}

            ---@class WorkspaceChild : WorkspaceMid
            local WorkspaceChild = {}

            function WorkspaceChild.Run(value)
                isolated_intermediate_param = value
            end
            "#,
        );

        assert_eq!(ws.expr_ty("isolated_intermediate_param"), LuaType::Unknown);
    }

    fn infer_cross_workspace_inherited_callback_call_params(
        enable_isolation: bool,
    ) -> [LuaType; 3] {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        emmyrc.workspace.enable_isolation = enable_isolation;
        ws.update_emmyrc(emmyrc);

        let other_workspace = ws
            .virtual_url_generator
            .base
            .parent()
            .expect("virtual workspace parent")
            .join("other_workspace");
        ws.analysis.add_main_workspace(other_workspace.clone());
        let other_uri = lsp_types::Uri::parse_from_file_path(
            &other_workspace.join("lua/foreign_callback_edges.lua"),
        )
        .expect("other workspace uri");
        ws.analysis
            .update_file_by_uri(
                &other_uri,
                Some(
                    r#"
                ---@class CallbackChild : CallbackBase
                local CallbackChild = {}

                ---@class GenericCallbackChild<T> : T
                local GenericCallbackChild = {}

                ---@class IndexCallbackChild : IndexCallbackBase
                local IndexCallbackChild = {}
                "#
                    .to_string(),
                ),
            )
            .map(|(id, _)| id);
        ws.def_file(
            "lua/current_callback_calls.lua",
            r#"
            ---@class CallbackBase
            ---@field Run fun(callback: fun(value: string))
            local CallbackBase = {}
            ---@class CallbackChild
            local CallbackChild = {}

            ---@class GenericCallbackChild<T>
            local GenericCallbackChild = {}

            ---@class IndexCallbackBase
            ---@field [string] fun(callback: fun(value: string))
            local IndexCallbackBase = {}
            ---@class IndexCallbackChild
            local IndexCallbackChild = {}

            ---@type CallbackChild
            local direct
            direct.Run(function(value)
                direct_inherited_callback_param = value
            end)

            ---@type GenericCallbackChild<{ Run: fun(callback: fun(value: string)) }>
            local generic
            generic.Run(function(value)
                generic_inherited_callback_param = value
            end)

            ---@type IndexCallbackChild
            local indexed
            indexed.Run(function(value)
                index_inherited_callback_param = value
            end)
            "#,
        );

        [
            ws.expr_ty("direct_inherited_callback_param"),
            ws.expr_ty("generic_inherited_callback_param"),
            ws.expr_ty("index_inherited_callback_param"),
        ]
    }

    #[test]
    fn inherited_callback_calls_filter_every_isolated_super_path() {
        assert_eq!(
            infer_cross_workspace_inherited_callback_call_params(false),
            [LuaType::String, LuaType::String, LuaType::String]
        );
        assert_eq!(
            infer_cross_workspace_inherited_callback_call_params(true),
            [LuaType::Unknown, LuaType::Unknown, LuaType::Unknown]
        );
    }

    #[test]
    fn test_inherited_member_contract_respects_realm_visibility() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_file(
            "sv_contract.lua",
            r#"
            ---@class RealmBase
            ---@field Run fun(value: number)
            "#,
        );
        ws.def_file(
            "cl_contract.lua",
            r#"
            ---@class RealmBase
            ---@field Run fun(value: string)
            "#,
        );
        ws.def_file(
            "cl_override.lua",
            r#"
            ---@class RealmChild : RealmBase
            local RealmChild = {}

            function RealmChild.Run(value)
                realm_member_value = value
            end
            "#,
        );

        let ty = ws.expr_ty("realm_member_value");
        let expected = ws.ty("string");
        assert_eq!(ws.humanize_type(ty), ws.humanize_type(expected));
    }

    #[test]
    fn test_gmod_hook_add_callback_params_infer_from_hook_name() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        let file_id = ws.def(
            r#"
            ---@class Entity
            local Entity = {}

            ---@class GM
            GM = {}

            ---@hook AcceptInput
            ---@param ent Entity
            ---@param input string
            ---@param activator Entity
            ---@param caller Entity
            ---@param value any
            ---@return boolean
            function GM:AcceptInput(ent, input, activator, caller, value) end

            hook.Add("AcceptInput", "Test", function(ent, input, activator, caller, value)
                gmod_hook_ent = ent
                gmod_hook_input = input
                gmod_hook_activator = activator
                gmod_hook_caller = caller
                gmod_hook_value = value
            end)
            "#,
        );

        {
            let metadata = ws
                .get_db_mut()
                .get_gmod_infer_index()
                .get_hook_file_metadata(&file_id)
                .expect("expected hook metadata for annotated hook.Add");
            let site = metadata
                .sites
                .iter()
                .find(|site| {
                    site.kind == GmodHookKind::Add
                        && site.hook_name.as_deref() == Some("AcceptInput")
                })
                .expect("expected AcceptInput hook metadata");
            assert_eq!(site.callback_arg_idx, Some(2));
        }

        let hook_ent = ws.expr_ty("gmod_hook_ent");
        let hook_input = ws.expr_ty("gmod_hook_input");
        let hook_activator = ws.expr_ty("gmod_hook_activator");
        let hook_caller = ws.expr_ty("gmod_hook_caller");
        let hook_value = ws.expr_ty("gmod_hook_value");
        let entity_type = ws.ty("Entity");
        let string_type = ws.ty("string");
        let any_type = ws.ty("any");

        assert_eq!(
            ws.humanize_type(hook_ent),
            ws.humanize_type(entity_type.clone())
        );
        assert_eq!(ws.humanize_type(hook_input), ws.humanize_type(string_type));
        assert_eq!(
            ws.humanize_type(hook_activator),
            ws.humanize_type(entity_type.clone())
        );
        assert_eq!(ws.humanize_type(hook_caller), ws.humanize_type(entity_type));
        assert_eq!(ws.humanize_type(hook_value), ws.humanize_type(any_type));
    }

    #[test]
    fn gmod_hook_callback_uses_realm_compatible_populate_signature() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def_file(
            "annotations/populate_hooks.lua",
            r#"
            ---@class DTree_Node
            local DTree_Node = {}

            ---@class SpawnmenuContentPanel
            local SpawnmenuContentPanel = {}

            ---@class GM
            GM = {}

            ---@realm server
            ---@param unexpected string
            ---@param ignored number
            ---@param node string
            function GM:PopulateContent(unexpected, ignored, node) end

            ---@realm client
            ---@param content SpawnmenuContentPanel
            ---@param node DTree_Node
            function GM:PopulateContent(content, node) end
            "#,
        );
        ws.def_file(
            "lua/autorun/client/populate_hooks.lua",
            r#"
            hook.Add("PopulateContent", "test", function(content, node)
                inferred_populate_content = content
                inferred_populate_node = node
            end)

            hook.Add("UnregisteredPopulate", "test", function(node)
                unregistered_populate_node = node
            end)
            "#,
        );

        let content = ws.expr_ty("inferred_populate_content");
        let expected_content = ws.ty("SpawnmenuContentPanel");
        assert_eq!(
            ws.humanize_type(content),
            ws.humanize_type(expected_content)
        );
        let node = ws.expr_ty("inferred_populate_node");
        let expected_node = ws.ty("DTree_Node");
        assert_eq!(ws.humanize_type(node), ws.humanize_type(expected_node));
        assert_eq!(ws.expr_ty("unregistered_populate_node"), LuaType::Unknown);
    }

    #[test]
    fn test_gmod_hook_callback_params_infer_from_annotated_wrapper() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def(
            r#"
            ---@class Player
            local Player = {}

            ---@class GM
            GM = {}

            ---@param ply Player
            ---@return boolean
            function GM:PlayerSpawn(ply) end

            ---@[call_arg("gmod.hook", "add")]
            ---@param eventName string
            ---@[call_arg("gmod.hook", "callback")]
            ---@param callback function
            local function add_hook(eventName, callback, identifier) end

            add_hook("PlayerSpawn", function(ply)
                gmod_wrapper_hook_ply = ply
            end, "Test")
            "#,
        );

        let hook_ply = ws.expr_ty("gmod_wrapper_hook_ply");
        let player_type = ws.ty("Player");
        assert_eq!(ws.humanize_type(hook_ply), ws.humanize_type(player_type));
    }

    #[test]
    fn test_schema_hook_owner_infers_gamemode_hook_params() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);

        ws.def(
            r#"
            ---@class Player
            local Player = {}

            ---@class GM
            GM = {}

            ---@param client Player
            function GM:PlayerSpawn(client) end
            "#,
        );
        ws.def_file(
            "gamemodes/example-rp/schema/sh_hooks.lua",
            r#"
            function Schema:PlayerSpawn(client)
                schema_hook_client = client
            end
            "#,
        );

        let client_type = ws.expr_ty("schema_hook_client");
        let player_type = ws.ty("Player");
        assert_eq!(ws.humanize_type(client_type), ws.humanize_type(player_type));
    }
    #[test]
    fn test_gmod_hook_callback_prefers_annotated_contract_over_peer_closure() {
        // A peer `hook.Add` closure filling the same slot carries params only
        // because this pass copied them off its own receiver. Ranking must
        // prefer the annotated `GM` contract regardless of batch order, so a
        // warm re-analysis cannot degrade the callback to `any`.
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = ws.get_emmyrc();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();

        ws.def(
            r#"
            ---@class Player
            local Player = {}

            ---@class Entity
            local Entity = {}

            ---@class GM
            GM = {}

            ---@param player Player
            ---@param entity Entity
            ---@return boolean
            function GM:PhysgunPickup(player, entity) end

            hook.Add("PhysgunPickup", "peer", function(player, entity)
                peer_hook_player = player
            end)

            hook.Add("PhysgunPickup", "target", function(ply, ent)
                target_hook_ply = ply
                target_hook_ent = ent
            end)
            "#,
        );

        let ply = ws.expr_ty("target_hook_ply");
        let ent = ws.expr_ty("target_hook_ent");
        let player_type = ws.ty("Player");
        let entity_type = ws.ty("Entity");
        assert_eq!(ws.humanize_type(ply), ws.humanize_type(player_type));
        assert_eq!(ws.humanize_type(ent), ws.humanize_type(entity_type));
    }

    #[test]
    fn a_handler_under_a_constant_key_takes_no_param_type_from_a_sibling_handler() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            Lib = {}
            Lib.CMD_TEXT = 2
            Lib.CMD_VALUE = 1

            ---@param text string
            local function on_text(text) end

            local handlers = {}
            handlers[Lib.CMD_TEXT] = on_text
            handlers[Lib.CMD_VALUE] = function(value)
                first_handler_value = value
            end
            "#,
        );

        let ty = ws.expr_ty("first_handler_value");
        assert_ne!(ws.humanize_type(ty), "string");
    }

    /// A `...` forwards whatever the caller passed; a one-position base does
    /// not type it.
    #[test]
    fn test_dots_override_of_positional_base_does_not_type_forwarded_args() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            crate::DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param count number
            local function take_count(count) end

            ---@class DotsPositionalBase
            ---@field Run fun(entities: table)

            ---@class DotsPositionalChild : DotsPositionalBase
            local DotsPositionalChild = {}

            function DotsPositionalChild.Run(...)
                take_count(...)
            end
            "#
        ));
    }

    /// A `...` the base declares still types the forwarded args.
    #[test]
    fn test_dots_override_of_variadic_base_types_forwarded_args() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            crate::DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param name table
            local function take_name(name) end

            ---@class DotsVariadicBase
            ---@field Run fun(...: number)

            ---@class DotsVariadicChild : DotsVariadicBase
            local DotsVariadicChild = {}

            function DotsVariadicChild.Run(...)
                take_name(...)
            end
            "#
        ));
    }

    /// A declared `...` type survives a positional overload of the same function.
    #[test]
    fn test_declared_dots_type_survives_positional_overload() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            crate::DiagnosticCode::ParamTypeMismatch,
            r#"
            ---@param value table
            local function need_table(value) end

            ---@overload fun(value: number)
            ---@param ... number
            local function forward(...)
                need_table(...)
            end

            forward(1)
            "#
        ));
    }

    #[test]
    fn test_declared_dots_type_is_inferred_beside_positional_overload() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@overload fun(value: number)
            ---@param ... number
            local function forward(...)
                local first = ...
                return first
            end
            "#,
        );
        let first = ws.local_ty(file_id, "first");
        assert_eq!(ws.humanize_type(first), "number");
    }

    fn param_mismatches(ws: &mut VirtualWorkspace, file_id: crate::FileId) -> usize {
        ws.analysis
            .diagnostic
            .enable_only(crate::DiagnosticCode::ParamTypeMismatch);
        ws.analysis
            .diagnose_file(file_id, tokio_util::sync::CancellationToken::new())
            .expect("diagnostics")
            .len()
    }

    /// A callee whose body starts calling one of its parameters moves what
    /// `get_declared` readers observe, so a caller file that read the callee's
    /// declaration picks the callback parameter's type up without a reopen.
    #[test]
    fn a_callee_starting_to_call_its_callback_param_refreshes_its_callers() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lua/autorun/review_api.lua",
            r#"
                ReviewApi = {}
                local function alt(x) end
                function ReviewApi.Read(cbk)
                    alt({ ready = 1 })
                end
            "#,
        );
        let caller = ws.def_file(
            "lua/autorun/review_caller.lua",
            r#"
                ReviewApi.Read(function(data)
                    local probe = data
                    print(probe)
                end)
            "#,
        );
        assert_eq!(ws.humanize_type(ws.local_ty(caller, "probe")), "unknown");

        let uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/review_api.lua");
        ws.analysis.update_file_by_uri(
            &uri,
            Some(
                r#"
                ReviewApi = {}
                local function alt(x) end
                function ReviewApi.Read(cbk)
                    cbk({ ready = 1 })
                end
            "#
                .to_string(),
            ),
        );

        let inferred = ws.local_ty(caller, "probe");
        let LuaType::Object(object) = &inferred else {
            panic!(
                "the callback parameter's table should reach the caller once the callee calls it, got {inferred:?}"
            )
        };
        assert_eq!(
            object.get_fields().get(&LuaMemberKey::name("ready")),
            Some(&LuaType::IntegerConst(1))
        );
    }

    fn workspace_with_documented_is_valid(library: &str) -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new();
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);
        ws.def_file("library/globals.lua", &format!("---@meta\n{library}"));
        ws
    }

    /// A workspace function replacing a global a library documents takes that
    /// global's parameter types.
    #[test]
    fn a_global_function_overriding_a_documented_one_takes_its_param_types() {
        let mut ws = workspace_with_documented_is_valid(
            r#"
            ---@param toBeValidated any
            ---@return boolean
            function IsValid(toBeValidated) end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_optimisation.lua",
            r#"
            function IsValid(object)
                overriding_param = object
                if not object then return false end
                local func = object.IsValid
                if not func then return false end
                return func(object)
            end
            "#,
        );

        assert_eq!(ws.expr_ty("overriding_param"), LuaType::Any);
    }

    /// A local function of a documented global's name replaces nothing, so its
    /// parameter keeps whatever the calls pass.
    #[test]
    fn a_local_function_of_a_documented_globals_name_takes_no_contract() {
        let mut ws = workspace_with_documented_is_valid(
            r#"
            ---@param toBeValidated string
            ---@return boolean
            function IsValid(toBeValidated) end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_local.lua",
            r#"
            local function IsValid(object)
                local_param = object
            end
            IsValid(true)
            "#,
        );

        let ty = ws.expr_ty("local_param");
        assert!(!ws.check_type(&ty, &LuaType::String), "{ty:?}");
    }

    #[test]
    fn review121_inherited_generic_return_uses_its_bound_not_a_free_template() {
        let mut ws = workspace_with_documented_is_valid(
            r#"
            ---@generic T: table
            ---@param input T
            ---@return T
            function Wrap(input) end

            ---@generic U: table
            ---@param input U
            ---@return U
            function WrapKnown(input) end
        "#,
        );
        ws.def_file(
            "lua/autorun/sh_replacements.lua",
            r#"
            function Wrap(input) return UnknownResult end
            function WrapKnown(input) return 7 end
        "#,
        );
        ws.def_file(
            "lua/autorun/sh_caller.lua",
            "bound_result = Wrap({}); body_result = WrapKnown({})",
        );
        assert_eq!(ws.expr_ty("bound_result"), LuaType::Table);
        assert!(matches!(
            ws.expr_ty("body_result"),
            LuaType::Integer | LuaType::IntegerConst(7)
        ));
    }

    #[test]
    fn review121_enums_and_shared_aliases_keep_proven_truthiness() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
            ---@enum Mask : number
            Mask = { Zero = 0, One = 1 }
            ---@enum Toggle : boolean
            Toggle = { Off = false, On = true }
            ---@enum Listed
            Listed = { Zero = 0, One = 1 }
            ---@enum ListedToggle
            ListedToggle = { Off = false, On = 1 }
            ---@alias TruthA Mask | string
            ---@alias TruthB TruthA | number
            ---@alias TruthC TruthA | TruthB
            ---@alias MaybeTruth TruthC | nil
            local function wrap(value)
                if not value then return end
                return {valid = true}
            end
            ---@param numeric Mask
            ---@param bool Toggle
            ---@param aliases TruthC
            ---@param optional MaybeTruth
            ---@param listed Listed
            ---@param listed_bool ListedToggle
            local function check(numeric, bool, aliases, optional, listed, listed_bool)
                local numeric_result = wrap(numeric)
                local bool_result = wrap(bool)
                local shared_result = wrap(aliases)
                local optional_result = wrap(optional)
                local listed_result = wrap(listed)
                local listed_bool_result = wrap(listed_bool)
            end
        "#,
        );
        for name in ["numeric_result", "shared_result", "listed_result"] {
            let typ = ws.local_ty(file, name);
            assert!(!typ.is_nullable() && !typ.is_unknown(), "{name}: {typ:?}");
        }
        for name in ["bool_result", "optional_result", "listed_bool_result"] {
            let typ = ws.local_ty(file, name);
            assert!(typ.is_nullable(), "{name}: {typ:?}");
        }
    }

    #[test]
    fn review121_documented_fallback_preserves_partial_multi_return() {
        let mut ws = workspace_with_documented_is_valid(
            r#"
            ---@param value any
            ---@return boolean
            function Review121Api(value) end
            "#,
        );
        let file = ws.def_file(
            "lua/autorun/sh_replacement.lua",
            r#"
            function Review121Api(value)
                return 7, value
            end
            "#,
        );
        let closure = ws.get_node::<glua_parser::LuaClosureExpr>(file);
        let signature = ws
            .analysis
            .compilation
            .get_db()
            .get_signature_index()
            .get(&crate::LuaSignatureId::from_closure(file, &closure))
            .expect("override signature");
        // Calls consume the public return pack, not the internal number of
        // documented return records.
        let return_type = signature.get_return_type();
        let LuaType::Variadic(returns) = &return_type else {
            panic!("expected two return slots, got {return_type:?}");
        };
        let crate::VariadicType::Multi(slots) = returns.as_ref() else {
            panic!("expected finite return slots, got {returns:?}");
        };
        assert!(matches!(
            slots.as_slice(),
            [
                LuaType::Integer | LuaType::IntegerConst(7),
                LuaType::Unknown | LuaType::Any
            ]
        ));

        let caller = ws.def_file(
            "lua/autorun/sh_caller.lua",
            "local first, second = Review121Api({})",
        );
        assert!(matches!(
            ws.local_ty(caller, "first"),
            LuaType::Integer | LuaType::IntegerConst(7)
        ));
    }

    fn workspace_with_review121_realm_contracts() -> VirtualWorkspace {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut config = ws.get_emmyrc();
        config.gmod.enabled = true;
        config.runtime.version = crate::EmmyrcLuaVersion::Lua51;
        ws.update_emmyrc(config);
        let library_root = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library_root);
        ws.def_file(
            "library/override_apis.lua",
            r#"
            ---@meta

            ---@realm client
            ---@param value string
            function Review121Global(value) end

            Review121Module = {}

            ---@realm client
            ---@param value boolean
            function Review121Module.Receive(value) end

            ---@realm server
            ---@param value number
            function Review121Global(value) end

            ---@realm server
            ---@param value number
            function Review121Module.Receive(value) end
            "#,
        );
        ws
    }

    #[test]
    fn review121_global_overrides_choose_same_realm_documented_contract() {
        let mut ws = workspace_with_review121_realm_contracts();
        ws.def_file(
            "lua/autorun/server/override_globals.lua",
            r#"
            function Review121Global(value)
                review121_server_global_param = value
            end
            "#,
        );
        assert_eq!(ws.expr_ty("review121_server_global_param"), LuaType::Number);
    }

    #[test]
    fn review121_module_overrides_choose_same_realm_documented_contract() {
        let mut ws = workspace_with_review121_realm_contracts();
        ws.def_file(
            "lua/autorun/server/override_module.lua",
            r#"
            module("Review121Module", package.seeall)

            function Receive(value)
                _G.review121_server_module_param = value
            end
            "#,
        );
        assert_eq!(ws.expr_ty("review121_server_module_param"), LuaType::Number);
    }

    /// A replacement whose own return says nothing, such as one returning
    /// `func(object)` for an `any` object, returns what the global it replaces
    /// documents.
    #[test]
    fn a_global_replacement_with_an_uninformative_return_returns_the_documented_type() {
        let mut ws = workspace_with_documented_is_valid(
            r#"
            ---@param toBeValidated any
            ---@return boolean
            function IsValid(toBeValidated) end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_optimisation.lua",
            r#"
            function IsValid(object)
                if not object then return false end
                local func = object.IsValid
                if not func then return false end
                return func(object)
            end
            "#,
        );
        ws.def_file("lua/autorun/sh_caller.lua", "valid = IsValid(5)");

        assert_eq!(ws.expr_ty("valid"), LuaType::Boolean);
    }

    /// A replacement's return that settles after the documented one filled it,
    /// as when an edit gives the function it returns a value, is its own, as in
    /// a cold build.
    #[test]
    fn a_global_replacement_whose_return_settles_after_an_edit_keeps_its_own_return() {
        const DESCRIBE_FILE: &str = "lua/autorun/sh_describe.lua";
        const DESCRIBED: &str = "function Describe(object) return \"described\" end";
        let workspace = |describe: &str| {
            let mut ws = workspace_with_documented_is_valid(
                r#"
                ---@param toBeValidated any
                ---@return boolean
                function IsValid(toBeValidated) end
                "#,
            );
            ws.def_file(
                "lua/autorun/sh_optimisation.lua",
                "function IsValid(object) return Describe(object) end",
            );
            ws.def_file(DESCRIBE_FILE, describe);
            ws.def_file("lua/autorun/sh_caller.lua", "valid = IsValid(5)");
            ws
        };
        let mut warm = workspace("function Describe(object) return Unknown end");
        warm.def_file(DESCRIBE_FILE, DESCRIBED);
        let mut cold = workspace(DESCRIBED);

        let warm_valid = warm.expr_ty("valid");
        let cold_valid = cold.expr_ty("valid");
        assert_eq!(
            warm.humanize_type(warm_valid),
            cold.humanize_type(cold_valid)
        );
    }

    /// GMod's `hook.lua`, `markup.lua` and `derma.lua` define `hook.Remove( event_name, name )`,
    /// `markup.Color( col )` and `derma.Color( strName, panel, default )` after `module()`,
    /// while a global `Color` exists.
    #[test]
    fn a_module_function_takes_its_documented_members_param_types() {
        let mut ws = workspace_with_documented_is_valid(
            r#"
            ---@param r number
            ---@return table
            function Color(r) end

            markup = {}
            ---@param col table
            ---@return string
            function markup.Color(col) end

            hook = {}
            ---@param eventName string
            ---@param identifier any
            function hook.Remove(eventName, identifier) end
            "#,
        );
        ws.def_files(vec![
            (
                "lua/includes/modules/markup.lua",
                r#"
                module( "markup", package.seeall )
                function Color( col )
                    _G.color_param = col
                end
                "#,
            ),
            (
                "lua/includes/modules/hook.lua",
                r#"
                module( "hook", package.seeall )
                function Remove( event_name, name )
                    _G.remove_param = name
                end
                "#,
            ),
            (
                "lua/includes/modules/skin.lua",
                r#"
                module( "skin", package.seeall )
                function Color( name )
                    _G.undocumented_param = name
                end
                "#,
            ),
            (
                "lua/autorun/sh_caller.lua",
                r#"hook.Remove( "Think", "id" )"#,
            ),
        ]);

        assert_eq!(ws.expr_ty("color_param"), LuaType::Table);
        assert_eq!(ws.expr_ty("remove_param"), LuaType::Any);
        assert_ne!(ws.expr_ty("undocumented_param"), LuaType::Number);
    }

    #[test]
    fn a_documented_callback_types_its_named_registration_and_retracts_on_edit() {
        let mut ws = VirtualWorkspace::new();
        let files = ws.def_files(vec![
            (
                "api.lua",
                r#"
                ---@meta
                ---@class CommandSender
                Commands = {}
                ---@param name string
                ---@param callback fun(sender: CommandSender, args: string[])
                function Commands.Add(name, callback) end
            "#,
            ),
            (
                "lua/autorun/sh_handlers.lua",
                r#"
                function HandleOpen(sender, args)
                    local caller = sender
                    local words = args
                    local maybe_word = args[2]
                    if #args >= 2 then
                        local in_bounds = args[2]
                        _G.checked_callback_word = in_bounds
                    end
                end
                function HandleOther(sender, args)
                    local other = sender
                end
            "#,
            ),
            (
                "lua/autorun/sh_register.lua",
                r#"Commands.Add("open", HandleOpen)"#,
            ),
        ]);
        assert_eq!(ws.local_ty(files[1], "caller"), ws.ty("CommandSender"));
        assert_eq!(ws.humanize_type(ws.local_ty(files[1], "words")), "string[]");
        assert_eq!(
            ws.humanize_type(ws.local_ty(files[1], "maybe_word")),
            "string?"
        );
        assert_eq!(ws.expr_ty("checked_callback_word"), LuaType::String);
        assert!(ws.local_ty(files[1], "other").is_unknown());
        ws.def_file(
            "lua/autorun/sh_register.lua",
            r#"
                local Commands = { Add = function() end }
                Commands.Add("open", HandleOpen)
            "#,
        );
        assert!(ws.local_ty(files[1], "caller").is_unknown());
        ws.def_file(
            "lua/autorun/sh_register.lua",
            r#"Commands.Add("other", HandleOther)"#,
        );
        assert!(ws.local_ty(files[1], "caller").is_unknown());
        assert_eq!(ws.local_ty(files[1], "other"), ws.ty("CommandSender"));
    }

    #[test]
    fn caller_evidence_ignores_unreachable_ordinary_calls_and_named_registrations() {
        let mut ws = VirtualWorkspace::new();
        let caller = "lua/autorun/sh_reachability_callers.lua";
        let source = r#"
            Accept(1)
            RegisterText(Handle)
            if false then
                Accept("inactive")
                RegisterFlag(Handle)
            end
            local function Unreachable()
                do return end
                Accept("after return")
                RegisterFlag(Handle)
            end
        "#;
        let target_path = "lua/autorun/sh_reachability_targets.lua";
        ws.def_files(vec![
            (
                target_path,
                r#"
                    function Accept(value) local accepted = value end
                    function Handle(value) local handled = value end
                    ---@param callback fun(payload: string)
                    function RegisterText(callback) end
                    ---@param callback fun(payload: boolean)
                    function RegisterFlag(callback) end
                "#,
            ),
            (caller, source),
        ]);
        let targets = fixture_file(&ws, target_path);
        assert_eq!(ws.local_ty(targets, "accepted"), LuaType::Integer);
        assert_eq!(ws.local_ty(targets, "handled"), LuaType::String);
        ws.def_file(caller, &source.replace("if false", "if true"));
        assert_eq!(
            ws.local_ty(targets, "accepted"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String])
        );
        assert_eq!(
            ws.local_ty(targets, "handled"),
            LuaType::from_inferred_vec(vec![LuaType::String, LuaType::Boolean])
        );
        ws.def_file(caller, source);
        assert_eq!(ws.local_ty(targets, "accepted"), LuaType::Integer);
        assert_eq!(ws.local_ty(targets, "handled"), LuaType::String);
    }

    #[test]
    fn a_call_after_a_return_does_not_type_a_local_function() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def_file(
            "lua/autorun/sh_call_after_return.lua",
            r#"
            local function Accept(value) local accepted = value end
            Accept(1)
            local function Retired()
                do return end
                Accept("dead")
            end
            Retired()

            local function Only(value) local only = value end
            local function Unused()
                do return end
                Only("kept")
            end
            Unused()
            "#,
        );
        assert_eq!(ws.local_ty(file, "accepted"), LuaType::IntegerConst(1));
        assert_eq!(
            ws.local_ty(file, "only"),
            LuaType::StringConst(smol_str::SmolStr::new("kept").into())
        );
    }

    #[test]
    fn a_local_functions_dead_calls_type_it_only_when_it_is_dead_too() {
        let mut ws = VirtualWorkspace::new();
        let path = "lua/autorun/sh_local_dead_calls.lua";
        let source = r#"
            ---@param callback fun(payload: string)
            local function Register(callback) end
            local function Handle(payload) local handled = payload end
            Register(Handle)
            if false then Handle(42) end

            local function Accept(value) local accepted = value end
            Accept(1)
            local skipped = false and Accept("and")
            local taken = true or Accept("or")
            local reached = true and false or Accept(true)

            if false then
                local function Disabled(value) local disabled = value end
                Disabled("kept")
            end
        "#;
        let file = ws.def_file(path, source);
        assert_eq!(ws.local_ty(file, "handled"), LuaType::String);
        assert_eq!(
            ws.local_ty(file, "accepted"),
            LuaType::from_inferred_vec(vec![LuaType::IntegerConst(1), LuaType::BooleanConst(true)])
        );
        assert_eq!(
            ws.local_ty(file, "disabled"),
            LuaType::StringConst(smol_str::SmolStr::new("kept").into())
        );
        ws.def_file(
            path,
            &source.replace("if false then Handle", "if true then Handle"),
        );
        assert_eq!(
            ws.local_ty(file, "handled"),
            LuaType::from_inferred_vec(vec![LuaType::IntegerConst(42), LuaType::String])
        );
        ws.def_file(path, source);
        assert_eq!(ws.local_ty(file, "handled"), LuaType::String);
    }

    #[test]
    fn review126_ordinary_calls_do_not_type_an_ambiguous_member_body() {
        let mut ws = VirtualWorkspace::new();
        let path = "lua/autorun/sh_replaced_method.lua";
        let one = r#"
            local Menu = {}
            function Menu.Show(value) local first = value end
            Menu.Show(42)
        "#;
        let two = one.replace(
            "Menu.Show(42)",
            "function Menu.Show(value) local replacement = value end
Menu.Show(42)",
        );
        let id = ws.def_file(path, &two);
        assert!(ws.local_ty(id, "first").is_unknown());
        ws.def_file(path, one);
        assert_eq!(ws.local_ty(id, "first"), LuaType::Integer);
        ws.def_file(path, &two);
        assert!(ws.local_ty(id, "first").is_unknown());
    }

    #[test]
    fn review126_direct_callback_evidence_requires_a_live_registration() {
        let mut ws = VirtualWorkspace::new();
        let path = "lua/autorun/sh_direct_registration.lua";
        let source = r#"
            local function Deliver(cb) cb(1) end
            Deliver(function(value) local live = value end)
            if false then
                Deliver(function(value) local gated = value end)
            end
        "#;
        let id = ws.def_file(path, source);
        assert_eq!(ws.local_ty(id, "live"), LuaType::Integer);
        assert!(ws.local_ty(id, "gated").is_unknown());
        ws.def_file(path, &source.replace("if false", "if true"));
        assert_eq!(ws.local_ty(id, "gated"), LuaType::Integer);
        ws.def_file(path, source);
        assert!(ws.local_ty(id, "gated").is_unknown());
    }

    #[test]
    fn review126_protected_formal_callback_preserves_all_payloads() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let path = "lua/autorun/sh_protected_callback.lua";
        let source = r#"
            local function Deliver(cb)
                cb(1)
                pcall(cb, "text")
            end
            Deliver(function(value) local received = value end)
        "#;
        let id = ws.def_file(path, source);
        assert_eq!(
            ws.local_ty(id, "received"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String])
        );

        ws.def_file(path, &source.replace("cb(1)", ""));
        assert_eq!(ws.local_ty(id, "received"), LuaType::String);

        ws.def_file(
            path,
            &source.replace(r#"pcall(cb, "text")"#, "pcall(cb, UnknownValue)"),
        );
        assert!(ws.local_ty(id, "received").is_unknown());

        ws.def_file(
            path,
            &format!(
                "local function pcall(fn, ...) end
{source}"
            ),
        );
        assert_eq!(ws.local_ty(id, "received"), LuaType::Integer);

        ws.def_file(
            path,
            &source.replace(
                r#"pcall(cb, "text")"#,
                r#"if false then pcall(cb, "text") end"#,
            ),
        );
        assert_eq!(ws.local_ty(id, "received"), LuaType::Integer);
        ws.def_file(path, source);
        assert_eq!(
            ws.local_ty(id, "received"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String])
        );
    }

    #[test]
    fn review126_callback_alias_of_array_union_retains_optional_elements() {
        let mut ws = VirtualWorkspace::new();
        let id = ws.def(
            r#"
            ---@alias ChoiceList string[]|integer[]
            ---@param callback fun(args: ChoiceList)
            function Register(callback) end
            function Handler(args)
                local union_item = args[1]
            end
            Register(Handler)

            ---@param args ChoiceList
            function Ordinary(args) local ordinary_item = args[1] end
        "#,
        );
        assert_eq!(
            ws.local_ty(id, "union_item"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String, LuaType::Nil])
        );
        assert_eq!(
            ws.local_ty(id, "ordinary_item"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String])
        );
    }

    #[test]
    fn caller_evidence_ignores_unreachable_registry_dispatches() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let dispatch = "lua/autorun/sh_registry_dispatch.lua";
        let source = r#"
            ---@param name string
            function Dispatch(name)
                Handlers[name](42)
                if false then pcall(Handlers[name], "inactive") end
                do return end
                Handlers[name]("after return")
            end
        "#;
        let register_path = "lua/autorun/sh_registry_register.lua";
        ws.def_files(vec![
            (
                register_path,
                r#"
                    Handlers = {}
                    ---@param name string
                    function Register(name, callback) Handlers[name] = callback end
                    Register("one", function(value) local payload = value end)
                "#,
            ),
            (dispatch, source),
        ]);
        let register = fixture_file(&ws, register_path);
        assert_eq!(ws.local_ty(register, "payload"), LuaType::Integer);
        ws.def_file(dispatch, &source.replace("if false", "if true"));
        assert_eq!(
            ws.local_ty(register, "payload"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String])
        );
        ws.def_file(dispatch, source);
        assert_eq!(ws.local_ty(register, "payload"), LuaType::Integer);
    }

    #[test]
    fn caller_evidence_rejects_rebound_local_callback_parameters() {
        let mut ws = VirtualWorkspace::new();
        let id = ws.def(
            r#"
                local function Redirect(cb)
                    cb = function() end
                    cb(1)
                end
                Redirect(function(value) local redirected = value end)

                local function Deliver(cb)
                    do
                        local cb
                        cb = function() end
                        cb("not the parameter")
                    end
                    cb(1)
                end
                Deliver(function(value) local delivered = value end)
            "#,
        );
        assert!(ws.local_ty(id, "redirected").is_unknown());
        assert_eq!(ws.local_ty(id, "delivered"), LuaType::Integer);
    }

    #[test]
    fn caller_evidence_preserves_callback_array_optionality_through_length_guards() {
        let mut ws = VirtualWorkspace::new();
        let id = ws.def(
            r#"
                ---@param callback fun(args: string[])
                function Register(callback) end
                function Handler(args)
                    ---@type 2
                    local second = 2
                    if #args >= 1 then
                        local checked_first = args[1]
                        local unchecked_second = args[2]
                        local unchecked_expression = args[second]
                    end
                    if #args == 2 then
                        local checked_second = args[2]
                        local unchecked_third = args[3]
                    end
                    for i = 1, #args do
                        if i == 1 then
                            local checked_loop_index = args[i]
                        end
                    end
                end
                Register(Handler)

                ---@param ordinary string[]
                function NonCallback(ordinary)
                    if #ordinary >= 1 then
                        local ordinary_second = ordinary[2]
                    end
                end
            "#,
        );
        for variable in [
            "checked_first",
            "checked_second",
            "ordinary_second",
            "checked_loop_index",
        ] {
            assert_eq!(ws.local_ty(id, variable), LuaType::String, "{variable}");
        }
        for variable in [
            "unchecked_second",
            "unchecked_third",
            "unchecked_expression",
        ] {
            assert_eq!(
                ws.humanize_type(ws.local_ty(id, variable)),
                "string?",
                "{variable}"
            );
        }
    }

    #[test]
    fn caller_evidence_preserves_optionality_in_direct_callback_array_unions() {
        let mut ws = VirtualWorkspace::new();
        let id = ws.def(
            r#"
                ---@param callback fun(args: string[]|integer[])
                function Register(callback) end
                function Handler(args)
                    local union_item = args[1]
                end
                Register(Handler)
            "#,
        );
        assert_eq!(
            ws.local_ty(id, "union_item"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String, LuaType::Nil])
        );
    }

    #[test]
    fn caller_evidence_normalizes_callback_array_aliases_without_changing_other_aliases() {
        let mut ws = VirtualWorkspace::new();
        let aliases = "lua/autorun/sh_callback_aliases.lua";
        let callers = "lua/autorun/sh_callback_aliases_callers.lua";
        let definitions =
            "---@alias WordList string[]\n---@alias CommandArgs WordList\n---@alias Word string";
        ws.def_files(vec![
            (aliases, definitions),
            (
                callers,
                r#"
                    ---@param callback fun(args: CommandArgs, choices: CommandArgs|integer[], word: Word)
                    function Register(callback) end
                    function Handler(args, choices, word)
                        local maybe_arg = args[1]
                        local maybe_choice = choices[1]
                        local scalar = word
                    end
                    Register(Handler)

                    ---@param args CommandArgs
                    function Ordinary(args) local ordinary_arg = args[1] end
                "#,
            ),
        ]);
        let id = fixture_file(&ws, callers);
        assert_eq!(ws.humanize_type(ws.local_ty(id, "maybe_arg")), "string?");
        assert_eq!(
            ws.local_ty(id, "maybe_choice"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String, LuaType::Nil])
        );
        assert_eq!(ws.local_ty(id, "scalar"), ws.ty("Word"));
        assert_eq!(ws.local_ty(id, "ordinary_arg"), LuaType::String);
        ws.def_file(aliases, &definitions.replace("string[]", "integer[]"));
        assert_eq!(ws.humanize_type(ws.local_ty(id, "maybe_arg")), "integer?");
        ws.def_file(aliases, definitions);
        assert_eq!(ws.humanize_type(ws.local_ty(id, "maybe_arg")), "string?");
    }

    #[test]
    fn caller_evidence_only_types_reachable_registry_registrations() {
        let mut ws = VirtualWorkspace::new();
        let registrations = "lua/autorun/sh_registry_array_callbacks.lua";
        let source = r#"
            Register("one", function(value) local live_word = value[1] end)
            if false then
                Register("one", function(value)
                    local gated_value = value
                    local gated_word = value[1]
                end)
            end
        "#;
        ws.def_files(vec![
            (
                "lua/autorun/sh_registry_array_api.lua",
                r#"
                    ---@alias RegistryWords string[]
                    Handlers = {}
                    ---@param name string
                    function Register(name, callback) Handlers[name] = callback end
                    ---@param name string
                    ---@param words RegistryWords
                    function Dispatch(name, words) Handlers[name](words) end
                "#,
            ),
            (registrations, source),
        ]);
        let id = fixture_file(&ws, registrations);
        assert_eq!(ws.humanize_type(ws.local_ty(id, "live_word")), "string?");
        assert!(ws.local_ty(id, "gated_value").is_unknown());
        ws.def_file(registrations, &source.replace("if false", "if true"));
        assert_eq!(ws.humanize_type(ws.local_ty(id, "gated_word")), "string?");
        ws.def_file(registrations, source);
        assert!(ws.local_ty(id, "gated_value").is_unknown());
    }

    #[test]
    fn named_callbacks_infer_missing_fixed_slots_but_not_variadic_slots() {
        let mut ws = VirtualWorkspace::new();
        let id = ws.def(
            r#"
                ---@param cb fun(payload: string)
                function RegisterText(cb) end
                ---@param cb fun()
                function RegisterNoPayload(cb) end
                ---@param cb fun(...: any)
                function RegisterVariadic(cb) end

                function FixedHandler(payload) local fixed_payload = payload end
                function VariadicHandler(payload) local variadic_payload = payload end

                RegisterText(FixedHandler)
                RegisterNoPayload(FixedHandler)
                RegisterText(VariadicHandler)
                RegisterVariadic(VariadicHandler)
            "#,
        );
        assert_eq!(ws.local_ty(id, "variadic_payload"), LuaType::String);
        assert_eq!(
            ws.humanize_type(ws.local_ty(id, "fixed_payload")),
            "string?"
        );
    }

    #[test]
    fn callback_array_reads_stay_optional_after_in_place_ipairs_transform() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut config = Emmyrc::default();
        config.strict.array_index = false;
        ws.update_emmyrc(config);
        let id = ws.def(
            r#"
                ---@param callback fun(args: string[])
                function Register(callback) end
                function Handler(args)
                    local items = args
                    local before = items[1]
                    for i, value in ipairs(items) do
                        items[i] = #value
                    end
                    local after = items[1]
                    if #items >= 1 then
                        local checked = items[1]
                    end
                end
                Register(Handler)
            "#,
        );
        assert_eq!(ws.humanize_type(ws.local_ty(id, "before")), "string?");
        assert_eq!(ws.local_ty(id, "checked"), LuaType::Integer);
        assert_eq!(ws.humanize_type(ws.local_ty(id, "after")), "integer?");
    }

    #[test]
    fn a_named_callback_vararg_contract_does_not_publish_unbounded_any() {
        let mut ws = VirtualWorkspace::new();
        let files = ws.def_files(vec![
            (
                "api.lua",
                r#"
                ---@meta
                Events = {}
                ---@param callback fun(id: number, ...: any)
                function Events.Add(callback) end
            "#,
            ),
            (
                "lua/autorun/sh_handler.lua",
                r#"
                function HandleEvent(id, value)
                    local concrete = id
                    local unbounded = value
                end
                Events.Add(HandleEvent)
            "#,
            ),
        ]);
        assert_eq!(ws.local_ty(files[1], "concrete"), LuaType::Number);
        assert!(ws.local_ty(files[1], "unbounded").is_unknown());
        let graph = ws.analysis.compilation.get_db().reader_graph();
        use crate::db_index::derivation::{DerivationKind, FactKey};
        assert!(
            !files
                .iter()
                .flat_map(|file| graph.derivations_of_file(*file))
                .any(|id| {
                    id.kind == DerivationKind::CallTarget
                        && graph
                            .reads_of(id)
                            .any(|key| matches!(key, FactKey::CallbackParam(..)))
                })
        );
    }

    #[test]
    fn a_helper_callback_infers_scalars_and_only_proven_omission() {
        let mut ws = VirtualWorkspace::new();
        let provider = "lua/autorun/sh_helper.lua";
        let full = "function Deliver(cb) cb(1, 'ready'); cb(2) end";
        let ids = ws.def_files(vec![
            (provider, full),
            (
                "lua/autorun/sh_receiver.lua",
                r#"
                Deliver(function(n, label)
                    local count = n
                    local message = label
                end)
            "#,
            ),
        ]);
        assert_eq!(ws.local_ty(ids[1], "count"), LuaType::Integer);
        assert_eq!(ws.humanize_type(ws.local_ty(ids[1], "message")), "string?");
        ws.def_file(
            provider,
            "function Deliver(cb) cb(1, 'ready'); cb(2, opaque) end",
        );
        assert_eq!(ws.local_ty(ids[1], "count"), LuaType::Integer);
        assert!(ws.local_ty(ids[1], "message").is_unknown());
        ws.def_file(
            provider,
            "function Deliver(cb) cb(1, 'ready'); cb(2, unfold()) end",
        );
        assert_eq!(ws.local_ty(ids[1], "count"), LuaType::Integer);
        assert!(ws.local_ty(ids[1], "message").is_unknown());
        ws.def_file(provider, full);
        assert_eq!(ws.humanize_type(ws.local_ty(ids[1], "message")), "string?");
    }

    #[test]
    fn helper_callback_uses_only_reachable_calls_in_the_registration_realm() {
        let mut ws = VirtualWorkspace::new();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        let helper = "lua/autorun/sh_deliver.lua";
        let provider = r#"
            function Deliver(cb)
                if false then cb(true) end
                if SERVER then cb("server") else cb(11) end
            end
        "#;
        let files = ws.def_files(vec![
            (helper, provider),
            (
                "lua/autorun/sh_receive.lua",
                r#"
                if CLIENT then
                    Deliver(function(v) local client_value = v end)
                end
                if SERVER then
                    Deliver(function(v) local server_value = v end)
                end
                Deliver(function(v) local shared_value = v end)
                "#,
            ),
        ]);
        let receiver = files[1];
        assert_eq!(ws.local_ty(receiver, "client_value"), LuaType::Integer);
        assert_eq!(ws.local_ty(receiver, "server_value"), LuaType::String);
        assert_eq!(
            ws.local_ty(receiver, "shared_value"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String])
        );
        ws.def_file(helper, &provider.replace("if false", "if true"));
        assert_eq!(
            ws.local_ty(receiver, "client_value"),
            LuaType::from_inferred_vec(vec![LuaType::BooleanConst(true), LuaType::Integer])
        );
        ws.def_file(helper, provider);
        assert_eq!(ws.local_ty(receiver, "client_value"), LuaType::Integer);

        let server = ws.def_file(
            "lua/autorun/server/sv_deliver.lua",
            r#"
            function DeliverToServer(cb)
                if CLIENT then cb("unreachable") end
                cb(11)
            end
            DeliverToServer(function(v) local result = v end)
            "#,
        );
        assert_eq!(ws.local_ty(server, "result"), LuaType::Integer);
    }

    #[test]
    fn ordinary_call_evidence_respects_function_realm_annotations() {
        let mut ws = VirtualWorkspace::new();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        let callers = "lua/autorun/sh_annotated_callers.lua";
        let source = r#"
            ---@realm client
            function ClientUse()
                ReceiveRealmEvidence(42)
                RealmApi.Receive(42)
            end

            ---@realm server
            function ServerUse()
                ReceiveRealmEvidence("ok")
                RealmApi.Receive("ok")
            end
        "#;
        ws.def_files(vec![
            (
                "lua/autorun/sh_annotated_receivers.lua",
                r#"
                    ---@realm server
                    function ReceiveRealmEvidence(payload) local received = payload end

                    RealmApi = {}
                    ---@realm server
                    function RealmApi.Receive(payload) local member_received = payload end
                "#,
            ),
            (callers, source),
        ]);
        let file = fixture_file(&ws, "lua/autorun/sh_annotated_receivers.lua");
        for variable in ["received", "member_received"] {
            assert_eq!(ws.local_ty(file, variable), LuaType::String, "{variable}");
        }
        ws.def_file(callers, &source.replace("realm client", "realm server"));
        for variable in ["received", "member_received"] {
            assert_eq!(
                ws.local_ty(file, variable),
                LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String]),
                "{variable}"
            );
        }
        ws.def_file(callers, source);
        for variable in ["received", "member_received"] {
            assert_eq!(ws.local_ty(file, variable), LuaType::String, "{variable}");
        }
    }

    #[test]
    fn review_round6_126_ordinary_shared_function_includes_narrowed_caller_realms() {
        let mut ws = VirtualWorkspace::new();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        let caller = "lua/autorun/sh_branch_callers.lua";
        let provider = "lua/autorun/sh_branch_provider.lua";
        let server_provider = "lua/autorun/sh_server_branch_provider.lua";
        let unguarded = "ReceiveBranchValue(1)\nReceiveServerValue(9)";
        let branch = r#"
            if CLIENT then
                ReceiveBranchValue("client")
                ReceiveServerValue("not a server call")
            end
        "#;
        ws.def_files(vec![
            (
                provider,
                "function ReceiveBranchValue(value) local shared_value = value end",
            ),
            (
                server_provider,
                "---@realm server\nfunction ReceiveServerValue(value) local server_value = value end",
            ),
            (caller, unguarded),
        ]);
        let file = fixture_file(&ws, provider);
        let server = fixture_file(&ws, server_provider);
        assert_eq!(ws.local_ty(file, "shared_value"), LuaType::Integer);
        assert_eq!(ws.local_ty(server, "server_value"), LuaType::Integer);

        let source = format!("{unguarded}\n{branch}");
        let expected = LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String]);
        ws.def_file(caller, &source);
        assert_eq!(ws.local_ty(file, "shared_value"), expected);
        assert_eq!(ws.local_ty(server, "server_value"), LuaType::Integer);

        ws.def_file(caller, unguarded);
        assert_eq!(ws.local_ty(file, "shared_value"), LuaType::Integer);

        ws.def_file(caller, &source);
        assert_eq!(ws.local_ty(file, "shared_value"), expected);
    }

    #[test]
    fn named_callback_evidence_respects_registrar_and_handler_realms() {
        let mut ws = VirtualWorkspace::new();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        let caller = "lua/autorun/sh_callback_annotated_callers.lua";
        let source = r#"
            ---@realm client
            function ClientRegister()
                RegisterServerCallback(SharedCallback)
                RegisterSharedCallback(ServerCallback)
            end
        "#;
        ws.def_files(vec![
            (
                "lua/autorun/sh_callback_annotated_definitions.lua",
                r#"
                    ---@realm server
                    ---@param callback fun(payload: string)
                    function RegisterServerCallback(callback) end

                    ---@param callback fun(payload: string)
                    function RegisterSharedCallback(callback) end

                    ---@realm server
                    function ServerCallback(payload) local server_received = payload end

                    function SharedCallback(payload) local shared_received = payload end
                "#,
            ),
            (caller, source),
        ]);
        let file = fixture_file(&ws, "lua/autorun/sh_callback_annotated_definitions.lua");
        for variable in ["server_received", "shared_received"] {
            assert!(ws.local_ty(file, variable).is_unknown(), "{variable}");
        }
        ws.def_file(caller, &source.replace("realm client", "realm server"));
        for variable in ["server_received", "shared_received"] {
            assert_eq!(ws.local_ty(file, variable), LuaType::String, "{variable}");
        }
    }

    #[test]
    fn named_callback_evidence_resolves_aliases_but_not_ambiguous_contracts() {
        let mut ws = VirtualWorkspace::new();
        let alias_path = "lua/autorun/sh_callback_contract_aliases.lua";
        let aliases = r#"
            ---@alias StringHandler fun(payload: string)
            ---@alias IntegerHandler fun(payload: integer)
        "#;
        ws.def_files(vec![
            (alias_path, aliases),
            (
                "lua/autorun/sh_callback_contract_registrations.lua",
                r#"
                    ---@param callback StringHandler
                    function RegisterAlias(callback) end
                    ---@param callback StringHandler|nil
                    function RegisterNullable(callback) end
                    ---@param callback StringHandler|IntegerHandler|nil
                    function RegisterAmbiguous(callback) end

                    function AliasHandler(payload) local aliased = payload end
                    function NullableHandler(payload) local optional = payload end
                    function AmbiguousHandler(payload) local ambiguous = payload end
                    RegisterAlias(AliasHandler)
                    RegisterNullable(NullableHandler)
                    RegisterAmbiguous(AmbiguousHandler)
                "#,
            ),
        ]);
        let file = fixture_file(&ws, "lua/autorun/sh_callback_contract_registrations.lua");
        assert_eq!(ws.local_ty(file, "aliased"), LuaType::String);
        assert_eq!(ws.local_ty(file, "optional"), LuaType::String);
        assert!(ws.local_ty(file, "ambiguous").is_unknown());
        ws.def_file(
            alias_path,
            &aliases.replace("payload: string", "payload: boolean"),
        );
        assert_eq!(ws.local_ty(file, "aliased"), LuaType::Boolean);
        assert_eq!(ws.local_ty(file, "optional"), LuaType::Boolean);
        assert!(ws.local_ty(file, "ambiguous").is_unknown());
    }

    #[test]
    fn named_callback_registration_keeps_ordinary_call_evidence() {
        let mut ws = VirtualWorkspace::new();
        let api = r#"
            ---@param n number
            function NeedsNumber(n) end

            ---@param cb fun(payload: number)
            function Register(cb) end
        "#;
        let receiver = r#"
            function Receiver(payload)
                local observed = payload
                NeedsNumber(observed)
            end
        "#;
        let call_path = "lua/autorun/sh_review_call.lua";
        ws.def_files(vec![
            ("lua/autorun/sh_review_api.lua", api),
            ("lua/autorun/sh_review_receiver.lua", receiver),
            (call_path, r#"Receiver("bad")"#),
        ]);
        let id = fixture_file(&ws, "lua/autorun/sh_review_receiver.lua");
        assert_eq!(param_mismatches(&mut ws, id), 1);
        ws.def_file(call_path, "Receiver(\"bad\")\nRegister(Receiver)");
        assert_eq!(param_mismatches(&mut ws, id), 1);
        ws.def_file(call_path, "Register(Receiver)");
        assert_eq!(ws.local_ty(id, "observed"), LuaType::Number);
        assert_eq!(param_mismatches(&mut ws, id), 0);

        let mut ws = VirtualWorkspace::new();
        let local = ws.def(&format!(
            "{api}\nlocal {receiver}\nReceiver(\"bad\")\nRegister(Receiver)"
        ));
        assert_eq!(param_mismatches(&mut ws, local), 1);
    }

    #[test]
    fn ordinary_params_cross_file_methods_and_globals_follow_caller_edits() {
        let mut ws = VirtualWorkspace::new();
        let files = ws.def_files(vec![
            (
                "lua/autorun/sh_money.lua",
                r#"
                Money = {}
                function Money:SetAmount(amount)
                    local stored = amount
                end
                function Describe(label)
                    local shown = label
                end
                "#,
            ),
            (
                "lua/autorun/sh_use.lua",
                r#"Money:SetAmount(5); Describe("cash")"#,
            ),
        ]);
        let (callee, caller) = (files[0], files[1]);
        assert_eq!(ws.local_ty(callee, "stored"), LuaType::Integer);
        assert_eq!(ws.local_ty(callee, "shown"), LuaType::String);
        ws.def_file(
            "lua/autorun/sh_use.lua",
            r#"Money:SetAmount("five"); Describe(true)"#,
        );
        assert_eq!(ws.local_ty(callee, "stored"), LuaType::String);
        assert_eq!(ws.local_ty(callee, "shown"), LuaType::BooleanConst(true));

        let uri = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_uri(&caller)
            .unwrap();
        ws.analysis.update_file_by_uri(&uri, None);
        assert!(ws.local_ty(callee, "stored").is_unknown());
        assert!(ws.local_ty(callee, "shown").is_unknown());

        ws.def_file("lua/autorun/sh_use.lua", "Money:SetAmount(10)");
        assert_eq!(ws.local_ty(callee, "stored"), LuaType::Integer);
    }

    #[test]
    fn ordinary_params_preserve_false_defaulting_and_true_negative() {
        let mut ws = VirtualWorkspace::new();
        let api = "lua/autorun/sh_api.lua";
        let use_file = "lua/autorun/sh_caller.lua";
        let provider = r#"
            ---@param id number
            local function accepts_id(id) end
            function Store(id)
                local saved = id or 42
                accepts_id(saved)
            end
        "#;
        ws.def_files(vec![(api, provider), (use_file, "Store(false)")]);
        assert!(ws.check_file_for(crate::DiagnosticCode::ParamTypeMismatch, api, provider));
        ws.def_file(use_file, "Store(true)");
        assert!(!ws.check_file_for(crate::DiagnosticCode::ParamTypeMismatch, api, provider));
        ws.def_file(use_file, "Store(false)");
        assert!(ws.check_file_for(crate::DiagnosticCode::ParamTypeMismatch, api, provider));
    }

    #[test]
    fn ordinary_params_follow_an_inline_closure_value_and_retract_it() {
        let mut ws = VirtualWorkspace::new();
        let provider = "lua/autorun/sh_install.lua";
        let caller = "lua/autorun/sh_install_caller.lua";
        let source = "Install(function() end)";
        let files = ws.def_files(vec![
            (
                provider,
                "function Install(onclose) local saved = onclose end",
            ),
            (caller, source),
        ]);
        assert!(matches!(
            ws.local_ty(files[0], "saved"),
            LuaType::Signature(_)
        ));
        ws.def_file(caller, "Install(42)");
        assert_eq!(ws.local_ty(files[0], "saved"), LuaType::Integer);
        ws.def_file(caller, source);
        assert!(matches!(
            ws.local_ty(files[0], "saved"),
            LuaType::Signature(_)
        ));
        ws.def_file(caller, "");
        assert!(ws.local_ty(files[0], "saved").is_unknown());
    }

    #[test]
    fn ordinary_params_observed_table_is_not_a_closed_contract() {
        let mut ws = VirtualWorkspace::new();
        let api = "lua/autorun/sh_api.lua";
        let use_file = "lua/autorun/sh_caller.lua";
        let provider = r#"
            function Paint(options)
                local known = options.label
                local optional = options.parent
            end
        "#;
        let files = ws.def_files(vec![(api, provider), (use_file, "Paint({ label = 'ok' })")]);
        assert!(ws.check_type(&LuaType::String, &ws.local_ty(files[0], "known")));
        assert!(ws.check_file_for(crate::DiagnosticCode::UndefinedField, api, provider));
        ws.def_file(use_file, "Paint({ label = 42 })");
        assert!(ws.check_type(&LuaType::Integer, &ws.local_ty(files[0], "known")));
        assert!(!ws.check_code_for(
            crate::DiagnosticCode::UndefinedField,
            "local closed = {label = 42}; local bad = closed.parent"
        ));
    }

    #[test]
    fn ordinary_params_local_table_calls_respect_shadowing_and_receiver_slots() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
            local T = {}
            function T.foo(x)
                local outer = x
            end
            do
                local T = {}
                function T:foo(x)
                    local inner = x
                end
                T:foo("inside")
            end
            T.foo(42)
        "#,
        );
        assert_eq!(ws.local_ty(file, "outer"), LuaType::Integer);
        assert!(ws.check_type(&LuaType::String, &ws.local_ty(file, "inner")));
    }

    #[test]
    fn ordinary_params_follow_producer_removal_and_callee_shift() {
        let mut ws = VirtualWorkspace::new();
        let path = "lua/autorun/server/collect.lua";
        let source = "function Collect(value) local result = value end";
        let callee = ws.def_file(path, source);
        assert!(ws.local_ty(callee, "result").is_unknown());
        ws.def_file("lua/autorun/client/other.lua", "Collect(false)");
        ws.def_file("lua/autorun/server/one.lua", "Collect(1)");
        assert_eq!(ws.local_ty(callee, "result"), LuaType::Integer);
        ws.def_file("lua/autorun/server/two.lua", "Collect('money')");
        assert!(matches!(ws.local_ty(callee, "result"), LuaType::Union(_)));
        ws.def_file(path, &format!("local shifted = true\n{source}"));
        ws.def_file("lua/autorun/server/two.lua", "");
        assert_eq!(ws.local_ty(callee, "result"), LuaType::Integer);
        ws.def_file("lua/autorun/server/one.lua", "");
        assert!(ws.local_ty(callee, "result").is_unknown());
    }

    #[test]
    fn ordinary_params_keep_docs_and_retract_incomplete_evidence() {
        let mut ws = VirtualWorkspace::new();
        let callee = ws.def_file(
            "lua/autorun/sh_sink.lua",
            r#"
            ---@param label string
            function Store(label, value)
                local documented = label
                local saved = value
            end
            Store(false, 1)
            "#,
        );
        let caller = "lua/autorun/sh_writer.lua";
        ws.def_file(caller, "Store(false, dynamic)");
        assert_eq!(ws.local_ty(callee, "documented"), LuaType::String);
        assert!(ws.local_ty(callee, "saved").is_unknown());
        ws.def_file(caller, "Store(false, 2)");
        assert_eq!(ws.local_ty(callee, "saved"), LuaType::Integer);
        ws.def_file(caller, "Store(false)");
        assert!(ws.local_ty(callee, "saved").is_unknown());
    }

    #[test]
    fn ordinary_params_revise_body_and_return_without_owning_the_declaration() {
        use crate::db_index::derivation::{DerivationKind, FactKey};
        let mut ws = VirtualWorkspace::new();
        let api = "lua/autorun/sh_record.lua";
        let caller = "lua/autorun/sh_record_one.lua";
        let source = "function Record(value) local saved = value return saved end";
        let files = ws.def_files(vec![
            (api, source),
            (caller, "local first = Record(1)"),
            ("lua/autorun/sh_record_two.lua", "local second = Record(2)"),
        ]);
        let check = |ws: &VirtualWorkspace, expected: LuaType| {
            assert_eq!(ws.local_ty(files[0], "saved"), expected);
            assert_eq!(ws.local_ty(files[2], "second"), expected);
        };
        check(&ws, LuaType::Integer);
        let db = ws.analysis.compilation.get_db();
        let graph = db.reader_graph();
        let ordinary = graph
            .derivations_of_file(files[0])
            .flat_map(|id| graph.reads_of(id))
            .find(|k| matches!(k, FactKey::OrdinaryParam(..)))
            .unwrap()
            .clone();
        let FactKey::OrdinaryParam(id, _) = ordinary else {
            unreachable!()
        };
        let decl = FactKey::SignatureDecl(id);
        assert!(
            graph
                .producers_of_fact(&decl)
                .any(|d| d.kind == DerivationKind::Source)
        );
        assert!(
            !graph
                .producers_of_fact(&decl)
                .any(|d| d.kind == DerivationKind::Closure)
        );
        let before = db.fact_fingerprint(&ordinary);
        ws.def_file(caller, "");
        assert_eq!(
            ws.analysis.compilation.get_db().fact_fingerprint(&ordinary),
            before
        );
        check(&ws, LuaType::Integer);
        ws.def_file(caller, "Record('hi')");
        assert!(matches!(ws.local_ty(files[0], "saved"), LuaType::Union(_)));
        ws.def_file(caller, "");
        check(&ws, LuaType::Integer);
        ws.def_file(
            "lua/autorun/sh_record_two.lua",
            "local second = Record('ok')",
        );
        check(&ws, LuaType::String);
        ws.def_file("lua/autorun/sh_record_two.lua", "");
        assert!(ws.local_ty(files[0], "saved").is_unknown());
    }

    #[test]
    fn ordinary_params_follow_contract_and_returned_callable_edits() {
        let mut ws = VirtualWorkspace::new();
        let api = "lua/autorun/sh_api.lua";
        let source = "---@param value string\nfunction Store(value) local saved = value end\nfunction Factory() return function() return 1 end end";
        let files = ws.def_files(vec![
            (api, source),
            (
                "lua/autorun/sh_client.lua",
                "Store(true) local callback = Factory() local result = callback()",
            ),
        ]);
        assert_eq!(ws.local_ty(files[0], "saved"), LuaType::String);
        assert!(ws.check_type(&LuaType::Integer, &ws.local_ty(files[1], "result")));
        ws.def_file(
            api,
            &source
                .replace("string", "number")
                .replace("return 1", "return 'a'"),
        );
        assert_eq!(ws.local_ty(files[0], "saved"), LuaType::Number);
        assert!(ws.check_type(&LuaType::String, &ws.local_ty(files[1], "result")));
        let plain = "function Store(value, other) local saved = value end";
        ws.def_file(api, plain);
        assert_eq!(ws.local_ty(files[0], "saved"), LuaType::BooleanConst(true));
        ws.def_file(api, &plain.replace("value, other", "other, value"));
        assert!(ws.local_ty(files[0], "saved").is_unknown());
        let uri = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_uri(&files[0])
            .unwrap();
        ws.analysis.update_file_by_uri(&uri, None);
        let reopened = ws.def_file(api, plain);
        assert_eq!(ws.local_ty(reopened, "saved"), LuaType::BooleanConst(true));
    }

    fn fixture_file(ws: &VirtualWorkspace, path: &str) -> crate::FileId {
        ws.analysis
            .get_file_id(&ws.virtual_url_generator.new_uri(path))
            .expect("registry fixture path must be loaded")
    }

    fn assert_registry_payload_writer(ws: &VirtualWorkspace, path: &str) {
        use crate::db_index::derivation::FactKey;
        let file = fixture_file(ws, path);
        let db = ws.analysis.compilation.get_db();
        let graph = db.reader_graph();
        assert!(
            graph.derivations_of_file(file).any(|id| graph
                .outputs_of(id)
                .any(|key| matches!(key, FactKey::RegistryPayload(..)))),
            "dispatch did not publish a registry payload: {path}"
        );
    }

    #[test]
    fn registry_dispatch_callback_payload_retracts_and_preserves_independent_scopes() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let register = r#"
            Registered = {}
            Others = {}
            ---@param name string
            function Register(name, callback) Registered[name] = callback end
            ---@param name string
            function RegisterOther(name, callback) Others[name] = callback end
        "#;
        let direct = r#"
            ---@param name string
            function DeliverByName(name) Registered[name](42, 'ok') end
        "#;
        let dispatch = "registry_dispatch.lua";
        ws.def_files(vec![
            ("registry_register.lua", register),
            (dispatch, direct),
            (
                "registry_consumer.lua",
                r#"
                Register("one", function(a, b)
                    local value = a
                    local label = b
                end)
                RegisterOther("one", function(a)
                    local unrelated = a
                end)
            "#,
            ),
        ]);
        let consumer = fixture_file(&ws, "registry_consumer.lua");
        assert_registry_payload_writer(&ws, dispatch);
        assert_eq!(ws.local_ty(consumer, "value"), LuaType::Integer);
        assert_eq!(ws.local_ty(consumer, "label"), LuaType::String);
        assert!(ws.local_ty(consumer, "unrelated").is_unknown());
        ws.def_file(
            "registry_second_dispatch.lua",
            r#"
            ---@param name string
            function AlsoByName(name) Registered[name](10) end
        "#,
        );
        assert_eq!(ws.humanize_type(ws.local_ty(consumer, "label")), "string?");
        ws.def_file(dispatch, "");
        assert_eq!(ws.local_ty(consumer, "value"), LuaType::Integer);
        assert!(ws.local_ty(consumer, "label").is_nil());
        ws.def_file("registry_second_dispatch.lua", "");
        assert!(ws.local_ty(consumer, "value").is_unknown());
        ws.def_file(dispatch, direct);
        assert_eq!(ws.local_ty(consumer, "value"), LuaType::Integer);
        assert_eq!(ws.local_ty(consumer, "label"), LuaType::String);
        ws.def_file(
            dispatch,
            r#"
            ---@param name string
            function DeliverByName(name, ...) Registered[name](42, ...) end
        "#,
        );
        assert_eq!(ws.local_ty(consumer, "value"), LuaType::Integer);
        assert!(ws.local_ty(consumer, "label").is_unknown());
    }

    #[test]
    fn protected_registry_dispatch_uses_the_exact_stored_callback_and_payload() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let dispatcher = r#"
            ---@param name string
            ---@param sender RegistrySender
            ---@param args string[]
            function DispatchRegistry(name, sender, args)
                pcall(RegistryCallbacks[name].callback, sender, args)
            end
        "#;
        ws.def_files(vec![
            (
                "registry_declare.lua",
                r#"
                ---@class RegistrySender
                ---@field label string
                RegistryCallbacks = {}
                ---@param name string
                function AddRegistryCallback(name, fn)
                    RegistryCallbacks[name] = { callback = fn, other = function(...) end }
                end
            "#,
            ),
            ("registry_protected.lua", dispatcher),
            (
                "registry_handle.lua",
                r#"
                AddRegistryCallback("go", function(sender, args)
                    local delivered = sender
                    local tokens = args
                end)
            "#,
            ),
        ]);
        let handler = fixture_file(&ws, "registry_handle.lua");
        assert_registry_payload_writer(&ws, "registry_protected.lua");
        assert_eq!(ws.local_ty(handler, "delivered"), ws.ty("RegistrySender"));
        assert_eq!(ws.humanize_type(ws.local_ty(handler, "tokens")), "string[]");
        ws.def_file(
            "registry_protected.lua",
            &format!("local function pcall(handler, ...) end\n{dispatcher}"),
        );
        assert!(ws.local_ty(handler, "delivered").is_unknown());
        ws.def_file("registry_protected.lua", dispatcher);
        assert_eq!(ws.local_ty(handler, "delivered"), ws.ty("RegistrySender"));

        // The editor selects the real GMod meta declaration ahead of Lua std.
        // The same declaration from a library not selected as the annotation
        // source is not a trusted runtime override.
        let library = ws
            .virtual_url_generator
            .new_path("__test_registry_engine_meta");
        ws.analysis.add_library_workspace(library.clone());
        ws.analysis.update_files_by_path(vec![(
            library.join("global.lua"),
            Some(
                r#"---@meta
---@generic T, R, R1
---@param f sync fun(...: T...): R1, R...
---@param ... T...
---@return boolean, R1|string, R...
function _G.pcall(f, ...) end"#
                    .to_owned(),
            ),
        )]);
        assert!(ws.local_ty(handler, "delivered").is_unknown());
        let mut config = ws.get_emmyrc();
        config.prioritize_gmod_annotations_library(library.to_string_lossy().into_owned());
        ws.update_emmyrc(config);
        assert_registry_payload_writer(&ws, "registry_protected.lua");
        assert_eq!(ws.local_ty(handler, "delivered"), ws.ty("RegistrySender"));
    }

    #[test]
    fn registry_payload_follows_the_dispatch_selector_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let dispatch = r#"
            ---@param key string
            function DispatchReview(key) pcall(RegistryReview[key].callback, "text") end
        "#;
        ws.def_files(vec![
            (
                "registry_review.lua",
                r#"
                RegistryReview = {}
                ---@param key string|integer
                function StoreReview(key, cb) RegistryReview[key] = { callback = cb } end
                "#,
            ),
            ("registry_review_dispatch.lua", dispatch),
            (
                "registry_review_consumers.lua",
                r#"
                local key = 123
                StoreReview(key, function(v) local numeric = v end)
                StoreReview("id", function(v) local textual = v end)
                "#,
            ),
        ]);
        let consumer = fixture_file(&ws, "registry_review_consumers.lua");
        assert_eq!(ws.local_ty(consumer, "textual"), LuaType::String);
        assert!(ws.local_ty(consumer, "numeric").is_unknown());
        ws.def_file(
            "registry_review_dispatch.lua",
            &format!(
                r#"{dispatch}
                ---@param key integer
                function DispatchNumericReview(key) RegistryReview[key].callback(7) end"#
            ),
        );
        assert_eq!(ws.local_ty(consumer, "numeric"), LuaType::Integer);
        assert_eq!(ws.local_ty(consumer, "textual"), LuaType::String);
        ws.def_file("registry_review_dispatch.lua", dispatch);
        assert!(ws.local_ty(consumer, "numeric").is_unknown());
    }

    #[test]
    fn registry_callback_payload_does_not_cross_realms() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        ws.def_files(vec![
            (
                "lua/autorun/server/sv_reg.lua",
                r#"
                RegistryRealm = {}
                ---@param name string
                function RegisterRealm(name, handler) RegistryRealm[name] = handler end
            "#,
            ),
            (
                "lua/autorun/client/cl_emit.lua",
                r#"
                ---@param name string
                function EmitOtherRealm(name) RegistryRealm[name]("wrong") end
            "#,
            ),
            (
                "lua/autorun/server/sv_handle.lua",
                r#"
                RegisterRealm("go", function(arg) local captured = arg end)
            "#,
            ),
        ]);
        let handler = fixture_file(&ws, "lua/autorun/server/sv_handle.lua");
        assert!(ws.local_ty(handler, "captured").is_unknown());
        ws.def_file(
            "lua/autorun/server/sv_emit.lua",
            r#"
            ---@param name string
            function EmitMyRealm(name) RegistryRealm[name](9) end
        "#,
        );
        assert_registry_payload_writer(&ws, "lua/autorun/server/sv_emit.lua");
        assert_eq!(ws.local_ty(handler, "captured"), LuaType::Integer);
    }

    #[test]
    fn registry_dispatch_keeps_guarded_payloads_for_shared_registrations() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        let dispatch = "lua/autorun/sh_guarded_registry_dispatch.lua";
        let consumers = "lua/autorun/sh_guarded_registry_consumers.lua";
        let ordinary = r#"
            ---@param key string
            function DispatchGuarded(key)
                GuardedHandlers[key](1)
            end
        "#;
        let guarded = r#"
            ---@param key string
            function DispatchGuarded(key)
                GuardedHandlers[key](1)
                if CLIENT then
                    if key == "special" then
                        GuardedHandlers[key]("text")
                    end
                end
            end
        "#;
        ws.def_files(vec![
            (
                "lua/autorun/sh_guarded_registry.lua",
                r#"
                GuardedHandlers = {}
                ---@param key string
                function RegisterGuarded(key, callback)
                    GuardedHandlers[key] = callback
                end
                "#,
            ),
            (dispatch, ordinary),
            (
                consumers,
                r#"
                RegisterGuarded("special", function(value) local selected_value = value end)
                RegisterGuarded("other", function(value) local other_value = value end)
                "#,
            ),
        ]);
        let file = fixture_file(&ws, consumers);
        let check = |ws: &VirtualWorkspace, selected: LuaType| {
            assert_eq!(ws.local_ty(file, "other_value"), LuaType::Integer);
            assert_eq!(ws.local_ty(file, "selected_value"), selected);
        };
        check(&ws, LuaType::Integer);
        ws.def_file(dispatch, guarded);
        check(
            &ws,
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String]),
        );

        let uri = ws.virtual_url_generator.new_uri(dispatch);
        ws.analysis.update_file_by_uri(&uri, None);
        assert!(ws.local_ty(file, "selected_value").is_unknown());
        assert!(ws.local_ty(file, "other_value").is_unknown());
        ws.def_file(dispatch, ordinary);
        check(&ws, LuaType::Integer);
    }

    #[test]
    fn registry_dispatch_respects_explicit_member_realms_in_shared_files() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        ws.update_emmyrc(config);
        ws.def_files(vec![
            (
                "lua/autorun/sh_registry_realm.lua",
                r#"
                RegistrySides = {}
                ---@realm server
                ---@param name string
                function RegisterSide(name, handler) RegistrySides[name] = handler end
            "#,
            ),
            (
                "lua/autorun/sh_registry_cross.lua",
                r#"
                ---@realm client
                ---@param name string
                function CrossRealm(name) RegistrySides[name]("wrong") end
            "#,
            ),
            (
                "lua/autorun/server/sv_registry_consumer.lua",
                r#"
                RegisterSide("go", function(arg) local observed = arg end)
            "#,
            ),
        ]);
        let consumer = fixture_file(&ws, "lua/autorun/server/sv_registry_consumer.lua");
        assert!(ws.local_ty(consumer, "observed").is_unknown());
        ws.def_file(
            "lua/autorun/sh_registry_ok.lua",
            r#"
            ---@realm server
            ---@param name string
            function CorrectRealm(name) RegistrySides[name](9) end
        "#,
        );
        assert_registry_payload_writer(&ws, "lua/autorun/sh_registry_ok.lua");
        assert_eq!(ws.local_ty(consumer, "observed"), LuaType::Integer);
    }

    #[test]
    fn review_round5_126_registry_callback_includes_narrowed_key_payload() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let common = r#"
            ---@param key string
            function DispatchNarrowed(key)
                NarrowedHandlers[key](1)
            end
        "#;
        let narrowed = r#"
            ---@param key string
            function DispatchNarrowed(key)
                NarrowedHandlers[key](1)
                if key == "special" then
                    NarrowedHandlers[key]("text")
                end
            end
        "#;
        let dispatch = "registry_narrowed_dispatch.lua";
        let handlers = "registry_narrowed_handlers.lua";
        ws.def_files(vec![
            (
                "registry_narrowed_source.lua",
                r#"
                NarrowedHandlers = {}
                ---@param key string
                function RegisterNarrowed(key, handler)
                    NarrowedHandlers[key] = handler
                end
            "#,
            ),
            (dispatch, common),
            (
                handlers,
                r#"
                RegisterNarrowed("special", function(value) local selected_value = value end)
                RegisterNarrowed("other", function(value) local other_value = value end)
                local alternate = "alternate"
                RegisterNarrowed(alternate, function(value) local alternate_value = value end)
            "#,
            ),
        ]);
        let file = fixture_file(&ws, handlers);
        let assert_unrelated = |ws: &VirtualWorkspace| {
            assert_eq!(ws.local_ty(file, "other_value"), LuaType::Integer);
            assert_eq!(ws.local_ty(file, "alternate_value"), LuaType::Integer);
        };
        assert_eq!(ws.local_ty(file, "selected_value"), LuaType::Integer);
        assert_unrelated(&ws);

        ws.def_file(dispatch, narrowed);
        assert_eq!(
            ws.local_ty(file, "selected_value"),
            LuaType::from_inferred_vec(vec![LuaType::Integer, LuaType::String])
        );
        assert_unrelated(&ws);

        ws.def_file(dispatch, common);
        assert_eq!(ws.local_ty(file, "selected_value"), LuaType::Integer);
        assert_unrelated(&ws);
    }

    #[test]
    fn protected_registry_subset_does_not_type_an_unrelated_key() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_files(vec![
            (
                "registry_subset_source.lua",
                r#"
                RegistrySubset = {}
                ---@param name string
                function StoreSubset(name, callback)
                    RegistrySubset[name] = { callback = callback }
                end
            "#,
            ),
            (
                "registry_subset_dispatch.lua",
                r#"
                ---@param name string
                function DispatchSubset(name)
                    if name == "selected" then
                        pcall(RegistrySubset[name].callback, 42)
                    end
                end
            "#,
            ),
            (
                "registry_subset_handlers.lua",
                r#"
                StoreSubset("other", function(value) local unrelated_value = value end)
            "#,
            ),
        ]);
        let file = fixture_file(&ws, "registry_subset_handlers.lua");
        assert!(ws.local_ty(file, "unrelated_value").is_unknown());
        ws.def_file(
            "registry_subset_dispatch.lua",
            r#"
            ---@param name string
            function DispatchSubset(name)
                pcall(RegistrySubset[name].callback, 42)
            end
        "#,
        );
        assert_eq!(ws.local_ty(file, "unrelated_value"), LuaType::Integer);
    }
}
