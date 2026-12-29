#[cfg(test)]
mod test {
    use glua_parser::{LuaAstNode, LuaCallExpr, LuaClosureExpr, LuaIndexExpr};

    use crate::{
        DiagnosticCode, FileId, LuaDocDefaultValue, LuaMemberOwner, LuaSemanticDeclId, LuaType,
        LuaTypeDeclId, VirtualWorkspace, convert_fetched_schemas,
    };

    fn index_expr_ty(ws: &VirtualWorkspace, file_id: FileId, expr_text: &str) -> LuaType {
        index_expr_ty_at_occurrence(ws, file_id, expr_text, 0)
    }

    fn index_expr_ty_at_occurrence(
        ws: &VirtualWorkspace,
        file_id: FileId,
        expr_text: &str,
        occurrence: usize,
    ) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");

        let mut seen = Vec::new();
        let mut seen_occurrence = 0usize;
        for index_expr in semantic_model.get_root().descendants::<LuaIndexExpr>() {
            let text = index_expr.syntax().text().to_string();
            seen.push(text.clone());
            if text == expr_text
                && seen_occurrence == occurrence
                && let Some(info) =
                    semantic_model.get_semantic_info(index_expr.syntax().clone().into())
            {
                return info.display_typ().clone();
            } else if text == expr_text {
                seen_occurrence += 1;
            }
        }

        panic!("expected semantic info for `{expr_text}` at occurrence {occurrence}, saw {seen:?}");
    }

    fn type_decl_id_from_type(typ: &LuaType) -> Option<LuaTypeDeclId> {
        match typ {
            LuaType::Def(type_decl_id) | LuaType::Ref(type_decl_id) => Some(type_decl_id.clone()),
            LuaType::Instance(instance) => type_decl_id_from_type(instance.get_base()),
            LuaType::TypeGuard(inner) => type_decl_id_from_type(inner),
            _ => None,
        }
    }

    #[test]
    fn test_inline_default_metadata_storage() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
        ---@class Example
        ---@field ContentsLeft=0 CONTENTS
        ---@field ContentsRight CONTENTS=0
        ---@field EntityDefault Entity="NULL"
        local Example = {}

        ---@param retries_left=3 number
        ---@param retries_right number=3
        ---@return boolean=false
        function Example:Run(retries_left, retries_right)
        end
        "#,
        );

        let class_type = ws.ty("Example");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let db = semantic_model.get_db();

        let closure = semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .next()
            .expect("expected closure");
        let signature_id = crate::LuaSignatureId::from_closure(file_id, &closure);
        let signature = db
            .get_signature_index()
            .get(&signature_id)
            .expect("expected function signature");

        let left_idx = signature
            .find_param_idx("retries_left")
            .expect("missing retries_left param");
        let right_idx = signature
            .find_param_idx("retries_right")
            .expect("missing retries_right param");
        let left_default = signature
            .param_docs
            .get(&left_idx)
            .and_then(|doc| doc.default_value.clone());
        let right_default = signature
            .param_docs
            .get(&right_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(
            left_default,
            Some(LuaDocDefaultValue::Number("3".to_string()))
        );
        assert_eq!(
            right_default,
            Some(LuaDocDefaultValue::Number("3".to_string()))
        );

        let return_default = signature
            .return_docs
            .first()
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(return_default, Some(LuaDocDefaultValue::Boolean(false)));

        let class_decl_id =
            type_decl_id_from_type(&class_type).expect("expected class type declaration id");
        let members = db
            .get_member_index()
            .get_members(&LuaMemberOwner::Type(class_decl_id))
            .expect("expected class members");

        for key_name in ["ContentsLeft", "ContentsRight"] {
            let member = members
                .iter()
                .filter_map(|item| db.get_member_index().get_member(&item.get_id()))
                .find(|member| member.get_key().get_name() == Some(key_name))
                .expect("expected field member");
            let property = db
                .get_property_index()
                .get_property(&LuaSemanticDeclId::Member(member.get_id()))
                .expect("expected field property");
            assert_eq!(
                property.default_value(),
                Some(&LuaDocDefaultValue::Number("0".to_string()))
            );
        }

        let entity_member = members
            .iter()
            .filter_map(|item| db.get_member_index().get_member(&item.get_id()))
            .find(|member| member.get_key().get_name() == Some("EntityDefault"))
            .expect("expected EntityDefault member");
        let entity_property = db
            .get_property_index()
            .get_property(&LuaSemanticDeclId::Member(entity_member.get_id()))
            .expect("expected EntityDefault property");
        assert_eq!(
            entity_property.default_value(),
            Some(&LuaDocDefaultValue::String("NULL".to_string()))
        );
    }

    #[test]
    fn test_inline_default_boolean_and_string_in_param_context() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
        ---@param flag boolean=true
        ---@param name string="default"
        function Example:Run(flag, name)
        end
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let db = semantic_model.get_db();

        let closure = semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .next()
            .expect("expected closure");
        let signature_id = crate::LuaSignatureId::from_closure(file_id, &closure);
        let signature = db
            .get_signature_index()
            .get(&signature_id)
            .expect("expected function signature");

        let flag_idx = signature
            .find_param_idx("flag")
            .expect("missing flag param");
        let flag_default = signature
            .param_docs
            .get(&flag_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(flag_default, Some(LuaDocDefaultValue::Boolean(true)));

        let name_idx = signature
            .find_param_idx("name")
            .expect("missing name param");
        let name_default = signature
            .param_docs
            .get(&name_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(
            name_default,
            Some(LuaDocDefaultValue::String("default".to_string()))
        );
    }

    #[test]
    fn test_inline_default_float_in_param_context() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
        ---@param rate number=3.14
        function Example:SetRate(rate)
        end
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let db = semantic_model.get_db();

        let closure = semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .next()
            .expect("expected closure");
        let signature_id = crate::LuaSignatureId::from_closure(file_id, &closure);
        let signature = db
            .get_signature_index()
            .get(&signature_id)
            .expect("expected function signature");

        let rate_idx = signature
            .find_param_idx("rate")
            .expect("missing rate param");
        let rate_default = signature
            .param_docs
            .get(&rate_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(
            rate_default,
            Some(LuaDocDefaultValue::Number("3.14".to_string()))
        );
    }

    #[test]
    fn test_inline_default_hex_in_param_context() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
        ---@param flags integer=0xFF
        function Example:SetFlags(flags)
        end
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let db = semantic_model.get_db();

        let closure = semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .next()
            .expect("expected closure");
        let signature_id = crate::LuaSignatureId::from_closure(file_id, &closure);
        let signature = db
            .get_signature_index()
            .get(&signature_id)
            .expect("expected function signature");

        let flags_idx = signature
            .find_param_idx("flags")
            .expect("missing flags param");
        let flags_default = signature
            .param_docs
            .get(&flags_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(
            flags_default,
            Some(LuaDocDefaultValue::Number("0xFF".to_string()))
        );
    }

    #[test]
    fn test_inline_default_expression_in_param_context() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
        ---@param entity Entity=NULL
        ---@param origin Vector=Vector( 0, 0, 0 )
        ---@param angle Angle=Angle( 0, 0, 0 )
        function Example:SetDefaults(entity, origin, angle)
        end
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let db = semantic_model.get_db();

        let closure = semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .next()
            .expect("expected closure");
        let signature_id = crate::LuaSignatureId::from_closure(file_id, &closure);
        let signature = db
            .get_signature_index()
            .get(&signature_id)
            .expect("expected function signature");

        let entity_idx = signature
            .find_param_idx("entity")
            .expect("missing entity param");
        let entity_default = signature
            .param_docs
            .get(&entity_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(
            entity_default,
            Some(LuaDocDefaultValue::Expression("NULL".to_string()))
        );

        let origin_idx = signature
            .find_param_idx("origin")
            .expect("missing origin param");
        let origin_default = signature
            .param_docs
            .get(&origin_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(
            origin_default,
            Some(LuaDocDefaultValue::Expression(
                "Vector( 0, 0, 0 )".to_string()
            ))
        );

        let angle_idx = signature
            .find_param_idx("angle")
            .expect("missing angle param");
        let angle_default = signature
            .param_docs
            .get(&angle_idx)
            .and_then(|doc| doc.default_value.clone());
        assert_eq!(
            angle_default,
            Some(LuaDocDefaultValue::Expression(
                "Angle( 0, 0, 0 )".to_string()
            ))
        );
    }

    #[test]
    fn test_inline_default_metadata_storage_for_local_function() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
        ---@param retries number=3
        ---@return boolean
        local function run(retries)
        end
        "#,
        );
        let expected_number = ws.ty("number");
        let expected_boolean = ws.ty("boolean");

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let db = semantic_model.get_db();

        let closure = semantic_model
            .get_root()
            .descendants::<LuaClosureExpr>()
            .next()
            .expect("expected closure");
        let signature_id = crate::LuaSignatureId::from_closure(file_id, &closure);
        let signature = db
            .get_signature_index()
            .get(&signature_id)
            .expect("expected function signature");

        let retries_idx = signature
            .find_param_idx("retries")
            .expect("missing retries param");
        let retries_default = signature
            .param_docs
            .get(&retries_idx)
            .and_then(|doc| doc.default_value.clone());
        let retries_type = signature
            .param_docs
            .get(&retries_idx)
            .map(|doc| doc.type_ref.clone());
        assert_eq!(
            retries_default,
            Some(LuaDocDefaultValue::Number("3".to_string()))
        );
        assert_eq!(retries_type, Some(expected_number));
        assert_eq!(
            signature
                .return_docs
                .first()
                .map(|doc| doc.type_ref.clone()),
            Some(expected_boolean)
        );
    }

    #[test]
    fn test_local_function_call_infers_defaulted_param_and_return_metadata() {
        let mut ws = VirtualWorkspace::new();

        let file_id = ws.def(
            r#"
        ---@param retries number=3
        ---@return boolean
        local function run(retries)
        end

        local result = run()
        "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let call_expr = semantic_model
            .get_root()
            .descendants::<LuaCallExpr>()
            .next()
            .expect("expected call");
        let func = semantic_model
            .infer_call_expr_func(call_expr, None)
            .expect("expected callable");

        assert!(func.is_param_optional(0));
        assert_eq!(func.get_ret(), &ws.ty("boolean"));
    }

    #[test]
    fn test_issue_223() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        ws.check_code_for(
            DiagnosticCode::ReturnTypeMismatch,
            r#"
        --- @return integer
        function foo()
            local a
            return a --[[@as integer]]
        end
        "#,
        );
    }

    #[test]
    fn test_issue_234() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        ws.def(
            r#"
        GG = {} --- @type table

        GG.f = {}

        function GG.fun() end

        function GG.f.fun() end
        "#,
        );

        let ty = ws.expr_ty("GG.fun");
        assert_eq!(
            format!("{:?}", ty),
            "Signature(LuaSignatureId { file_id: FileId { id: 20 }, position: 76 })"
        );
    }

    #[test]
    fn test_issue_493() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
        local async = {}
        --- @async
        --- @generic T, R
        --- @param argc integer
        --- @param func fun(...:T..., cb: fun(...:R...))
        --- @param ... T...
        --- @return R...
        function async.await(argc, func, ...)
            error('not implemented')
        end

        --- @param func async fun()
        function async.run(func)
            error('not implemented')
        end

        --- @alias FsStat {path: string, type:string, size:integer}

        --- @param path string
        --- @param callback fun(stat: FsStat)
        local function fs_stat(path, callback)
            error('not implemented')
        end

        async.run(function ()
            stat = async.await(2, fs_stat, 'a.lua')
        end)

        "#,
        );

        let ty = ws.expr_ty("stat");
        let expected = ws.ty("FsStat");
        assert_eq!(ty, expected);
    }

    #[test]
    fn test_issue_497() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
        --- @generic T, R
        --- @param argc integer
        --- @param func fun(...:T..., cb: fun(...:R...))
        --- @return async fun(...:T...):R...
        local function wrap(argc, func) end

        --- @param a string
        --- @param b string
        --- @param callback fun(out: string)
        local function system(a, b, callback) end

        local wrapped = wrap(3, system)
        -- type is 'async fun(a: string, b: string): unknown'

        d = wrapped("a", "b")
        "#,
        );

        let ty = ws.expr_ty("d");
        let expected = ws.ty("string");
        assert_eq!(ty, expected);
    }

    #[test]
    fn test_generic_type_inference() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::TypeNotFound,
            r#"
            ---@class AnonymousObserver<T>: Observer<T>
        "#,
        ));
    }

    #[test]
    fn alias_parameters_do_not_bind_later_type_or_parameter_tags() {
        for usage in [
            "---@type S13ScopedAlias<T>\nlocal value",
            "---@param value T\nlocal function consume(value) end",
        ] {
            let mut ws = VirtualWorkspace::new();
            assert!(!ws.check_code_for(
                DiagnosticCode::TypeNotFound,
                &format!("---@alias S13ScopedAlias<T> {{ value: T }}\n{usage}\n"),
            ));
        }
    }

    #[test]
    fn an_explicit_generic_binder_remains_visible_after_an_alias_tag() {
        for usage in [
            "---@type S13ScopedAlias<T>\nlocal value",
            "---@param value T\nlocal function consume(value) end",
        ] {
            let mut ws = VirtualWorkspace::new();
            assert!(ws.check_code_for(
                DiagnosticCode::TypeNotFound,
                &format!("---@alias S13ScopedAlias<T> {{ value: T }}\n---@generic T\n{usage}\n"),
            ));
        }
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
---@alias S13ScopedAlias<T> { value: T }
---@generic T
---@param value T
---@return S13ScopedAlias<T>
local function wrap(value)
    return { value = value }
end
---@type string
local input
local value = wrap(input).value
"#,
        );
        assert_eq!(ws.local_ty(file, "value"), LuaType::String);
    }

    #[test]
    fn two_alias_tags_keep_their_own_generic_parameter_lists() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
---@alias S13FirstAlias<T> { value: T }
---@alias S13SecondAlias<U> { value: U }
local aliases
---@type S13FirstAlias<string>
local first
---@type S13SecondAlias<number>
local second
local firstValue = first.value
local secondValue = second.value
"#,
        );
        assert_eq!(ws.local_ty(file, "firstValue"), LuaType::String);
        assert_eq!(ws.local_ty(file, "secondValue"), LuaType::Number);
    }

    #[test]
    fn multiline_alias_origins_keep_the_alias_generic_parameter_in_scope() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
---@alias S13MultilineAlias<T>
---| { value: T }
---| { other: T }
local aliases
---@type S13MultilineAlias<string>
local receiver
local value = receiver.value
local other = receiver.other
"#,
        );
        let db = ws.analysis.compilation.get_db();
        for name in ["value", "other"] {
            assert_eq!(
                crate::TypeOps::Remove.apply(db, &ws.local_ty(file, name), &LuaType::Nil),
                LuaType::String
            );
        }
    }

    #[test]
    fn a_generic_class_after_an_alias_uses_its_own_parameter() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
---@class S13AliasPayload
---@field value string
---@alias S13Passthrough<T> T
---@class S13SubstitutedSibling<T> : S13Passthrough<T>
local classes
---@type S13SubstitutedSibling<S13AliasPayload>
local receiver
local value = receiver.value
"#,
        );
        assert_eq!(ws.local_ty(file, "value"), LuaType::String);
    }

    #[test]
    fn test_generic_type_extends() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            ---@generic T
            ---@[constructor("__init")]
            ---@param name `T`
            ---@return T
            function meta(name)
            end
        "#,
        );
        ws.def(
            r#"
            ---@class State
            ---@field a string

            ---@class StateMachine<T: State>
            ---@field aaa T
            ---@field new fun(self: self): self
            StateMachine = meta("StateMachine")

            ---@return self
            function StateMachine:abc()
            end


            ---@return self
            function StateMachine:__init()
            end
            "#,
        );
        {
            ws.def(
                r#"
            A = StateMachine:new()
            "#,
            );
            let ty = ws.expr_ty("A");
            let expected = ws.ty("StateMachine<State>");
            assert_eq!(ty, expected);
        }
        {
            ws.def(
                r#"
            B = StateMachine:abc()
            "#,
            );
            let ty = ws.expr_ty("B");
            let expected = ws.ty("StateMachine<State>");
            assert_eq!(ty, expected);
        }
        {
            ws.def(
                r#"
            C = StateMachine:abc()
            "#,
            );
            let ty = ws.expr_ty("C");
            let expected = ws.ty("StateMachine<State>");
            assert_eq!(ty, expected);
        }
    }

    #[test]
    fn review120_merge_keeps_a_bound_open_tuple_tail_readable() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
            ---@generic T, U
            ---@param lhs T
            ---@param rhs U
            ---@return Merge<T, U>
            local function combine(lhs, rhs) end

            ---@alias std.RawGet<T, K> unknown
            ---@generic V
            ---@param value V
            ---@return std.RawGet<V, 2>
            local function second(value) end

            ---@type [integer, string...]
            local source
            local merged = combine(source, {[1] = false})
            local first = merged[1]
            local tail = second(merged)
            local again = combine({}, combine(merged, {}))
            local again_first = again[1]
            local again_tail = second(again)

            ---@type [integer, boolean...]
            local other
            local replaced_tail = second(combine(merged, other))
        "#,
        );
        assert!(matches!(ws.local_ty(file, "source"), LuaType::Tuple(tuple)
            if matches!(tuple.get_types().last(), Some(LuaType::Variadic(_)))));
        assert!(
            matches!(ws.local_ty(file, "merged"), LuaType::Object(object)
            if object.get_index_access() == [(LuaType::Integer, LuaType::String)])
        );
        assert_eq!(ws.local_ty(file, "first"), LuaType::BooleanConst(false));
        assert_eq!(ws.local_ty(file, "tail"), LuaType::String);
        assert_eq!(
            ws.local_ty(file, "again_first"),
            LuaType::BooleanConst(false)
        );
        assert_eq!(ws.local_ty(file, "again_tail"), LuaType::String);
        assert_eq!(ws.local_ty(file, "replaced_tail"), LuaType::Boolean);
    }

    #[test]
    fn review120_unknown_sum_keeps_an_authored_integer_operand() {
        let mut ws = VirtualWorkspace::new();
        let file = ws.def(
            r#"
            ---@param unresolved unknown
            ---@param one 1
            local function calculate(unresolved, one)
                local left = unresolved + one
                local right = one + unresolved
                return left, right
            end
        "#,
        );
        assert_eq!(ws.local_ty(file, "left"), LuaType::DocIntegerConst(1));
        assert_eq!(ws.local_ty(file, "right"), LuaType::DocIntegerConst(1));
    }

    #[test]
    fn review120_fixed_constructor_key_ignores_only_proven_trailing_writes() {
        let assess = |body, nullable| {
            let mut ws = VirtualWorkspace::new();
            let file = ws.def(body);
            let access = index_expr_ty(&ws, file, "t[key]");
            assert!(
                !access.is_unknown(),
                "the constructor shape must be known: {body}"
            );
            assert_eq!(access.is_nullable(), nullable, "{body}");
        };
        assess(
            r#"
            ---@param input string
            ---@param other string
            local function read(input, other)
                local key = input
                local t = {[key] = {field = true}}
                local value = t[key]
                key = other
                return value
            end
        "#,
            false,
        );
        assess(
            r#"
            ---@param input string
            ---@param other string
            local function read(input, other)
                local key = input
                local t = {[key] = {field = true}}
                key = other
                return t[key]
            end
        "#,
            true,
        );
        assess(
            r#"
            ---@param input string
            ---@param other string
            local function run(input, other)
                local key = input
                local t = {[key] = {field = true}}
                local function read() return t[key] end
                key = other
                return read()
            end
        "#,
            true,
        );
    }

    #[test]
    fn test_merge_right_mapped_type() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
        ---@generic T: table, U: table
        ---@param a T
        ---@param b U
        ---@return Merge<T, U>
        local function extend(a, b) end

        ---@type { x: number, y: number }
        local a = { x = 1, y = 2 }

        ---@type { y: string, z: boolean }
        local b = { y = "hello", z = true }

        c = extend(a, b)
        "#,
        );

        let ty = ws.expr_ty("c.y");
        let expected = ws.ty("string");
        assert_eq!(ty, expected);
    }

    #[test]
    fn test_extend_with_policy_overwrite() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
        ---@overload fun<T: table, U: table>(a: T, b: U, policy: "never"): T & U
        ---@overload fun<T: table, U: table>(a: T, b: U, policy: "right"): Merge<T, U>
        ---@overload fun<T: table, U: table>(a: T, b: U, policy: "left"): Merge<U, T>
        ---@generic T: table, U: table
        ---@param a T
        ---@param b U
        ---@param policy "never" | "left" | "right"
        ---@return (T & U) | Merge<T, U> | Merge<U, T>
        local function extend(a, b, policy) end

        ---@type { x: number, y: number }
        local a = { x = 1, y = 2 }

        ---@type { y: string, z: boolean }
        local b = { y = "hello", z = true }

        c_never = extend(a, b, "never")
        c_right = extend(a, b, "right")
        c_left = extend(a, b, "left")
        "#,
        );

        let never_ty = ws.expr_ty("c_never.y");
        let never_expected = ws.ty("never");
        assert_eq!(never_ty, never_expected);

        let right_ty = ws.expr_ty("c_right.y");
        let right_expected = ws.ty("string");
        assert_eq!(right_ty, right_expected);

        let left_ty = ws.expr_ty("c_left.y");
        let left_expected = ws.ty("number");
        assert_eq!(left_ty, left_expected);
    }

    #[test]
    fn test_intersection_conflict_yields_never() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
        ---@return { y: number } & { y: string }
        local function foo() end

        c = foo()
        "#,
        );

        let ty = ws.expr_ty("c.y");
        let expected = ws.ty("never");
        assert_eq!(ty, expected);
    }

    #[test]
    fn test_type_return_usage() {
        let mut ws = VirtualWorkspace::new();

        assert!(ws.check_code_for(
            DiagnosticCode::AnnotationUsageError,
            r#"
            ---@type string
            return ""
        "#,
        ));
    }

    #[test]
    fn test_outparam_updates_literal_output_field_and_referenced_local() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                ---@return TraceResult
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                util.TraceLine(traceData)

                local hitFromConfig = traceData.output.Hit
                local hitFromRay = ray.Hit
                "#,
        );
        let trace_result_ty = ws.ty("TraceResult");
        assert_eq!(
            index_expr_ty(&ws, file_id, "traceData.output"),
            trace_result_ty
        );
        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), ws.ty("boolean"));
    }

    #[test]
    fn test_outparam_without_field_updates_the_parameter_itself() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "layout.lua",
            r#"
                ---@class HUDStackLayout
                ---@field rowHeight integer

                glide = {}

                ---@outparam out HUDStackLayout
                ---@param out table
                function glide.GetHUDStackLayout(out) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local layout = {}

                glide.GetHUDStackLayout(layout)

                local rowHeight = layout.rowHeight
                "#,
        );
        assert_eq!(
            index_expr_ty(&ws, file_id, "layout.rowHeight"),
            ws.ty("integer")
        );
    }

    #[test]
    fn test_outparam_updates_assigned_output_field() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                ---@return TraceResult
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {}
                traceData.output = ray

                util.TraceLine(traceData)

                local hitFromConfig = traceData.output.Hit
                local hitFromRay = ray.Hit
                "#,
        );
        let trace_result_ty = ws.ty("TraceResult");

        assert_eq!(
            index_expr_ty_at_occurrence(&ws, file_id, "traceData.output", 1),
            trace_result_ty
        );
        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), ws.ty("boolean"));
    }

    #[test]
    fn test_outparam_applies_through_local_callable_alias() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local TraceLine = util.TraceLine
                local ray = {}
                local traceData = {
                    output = ray,
                }

                TraceLine(traceData)
                local hitFromRay = ray.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), ws.ty("boolean"));
    }

    #[test]
    fn test_outparam_type_flows_to_alias_created_after_call() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                util.TraceLine(traceData)
                local primary = ray
                local hitFromPrimary = primary.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "primary.Hit"), ws.ty("boolean"));
    }

    #[test]
    fn test_outparam_alias_after_optional_call_stays_nullable() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                if shouldTrace then
                    util.TraceLine(traceData)
                end

                local primary = ray
                local hitFromPrimary = primary.Hit
                "#,
        );

        assert_eq!(
            index_expr_ty(&ws, file_id, "primary.Hit"),
            ws.ty("boolean|nil")
        );
    }

    #[test]
    fn test_outparam_alias_does_not_use_nested_closure_effect() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                local function later()
                    util.TraceLine(traceData)
                end

                local primary = ray
                local hitFromPrimary = primary.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "primary.Hit"), LuaType::Nil);
    }

    #[test]
    fn test_outparam_updates_nested_output_field() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.inner.output TraceResult
                ---@param traceConfig table
                function util.TraceNested(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    inner = {
                        output = ray,
                    },
                }

                util.TraceNested(traceData)

                local hitFromConfig = traceData.inner.output.Hit
                local hitFromRay = ray.Hit
                "#,
        );
        let trace_result_ty = ws.ty("TraceResult");

        assert_eq!(
            index_expr_ty(&ws, file_id, "traceData.inner.output"),
            trace_result_ty
        );
        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), ws.ty("boolean"));
    }

    #[test]
    fn test_outparam_does_not_invent_missing_field() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local traceData = {}

                util.TraceLine(traceData)

                local maybeOutput = traceData.output
                "#,
        );

        assert_eq!(
            index_expr_ty(&ws, file_id, "traceData.output"),
            ws.ty("nil")
        );
    }

    #[test]
    fn test_outparam_only_applies_after_call() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                local before = ray.Hit
                util.TraceLine(traceData)
                local after = ray.Hit
                "#,
        );

        assert_eq!(
            index_expr_ty_at_occurrence(&ws, file_id, "ray.Hit", 0),
            ws.ty("nil")
        );
        assert_eq!(
            index_expr_ty_at_occurrence(&ws, file_id, "ray.Hit", 1),
            ws.ty("boolean")
        );
    }

    #[test]
    fn test_outparam_merges_across_optional_branch() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                local shouldTrace = ...
                if shouldTrace then
                    util.TraceLine(traceData)
                end

                local after = ray.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), ws.ty("boolean|nil"));
    }

    #[test]
    fn test_outparam_does_not_globally_bind_for_embedded_condition_call() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                if false and util.TraceLine(traceData) then
                end

                local after = ray.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), LuaType::Nil);
    }

    #[test]
    fn test_defaulted_field_reads_as_non_nil_after_omitted_table_assignment() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "test.lua",
            r#"
                ---@class TraceLike
                ---@field Hit boolean=false
                ---@field HitPos number
                local TraceLike = {}

                ---@type TraceLike
                local trace = {
                    HitPos = 1,
                }

                local hit = trace.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "trace.Hit"), ws.ty("boolean"));
    }

    #[test]
    fn test_outparam_applies_after_call_used_in_local_initializer() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                ---@return boolean
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                local ok = util.TraceLine(traceData)
                local after = ray.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), ws.ty("boolean"));
    }

    #[test]
    fn test_outparam_updates_original_container_alias_after_call() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                local cfg = traceData
                util.TraceLine(cfg)
                local after = traceData.output.Hit
                "#,
        );

        assert_eq!(
            index_expr_ty(&ws, file_id, "traceData.output.Hit"),
            ws.ty("boolean")
        );
    }

    #[test]
    fn test_outparam_does_not_back_propagate_through_reassigned_alias() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }
                local other = {}

                local cfg = traceData
                cfg = other
                util.TraceLine(cfg)
                local after = traceData.output.Hit
                "#,
        );

        assert_eq!(
            index_expr_ty(&ws, file_id, "traceData.output.Hit"),
            LuaType::Nil
        );
    }

    #[test]
    fn test_outparam_path_match_does_not_affect_similar_sibling_fields() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResult
                ---@field Hit boolean
                local TraceResult = {}

                util = {}

                ---@outparam traceConfig.output TraceResult
                ---@param traceConfig table
                function util.TraceLine(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local other = {}
                local traceData = {
                    output = ray,
                    output2 = other,
                }

                util.TraceLine(traceData)

                local hit = ray.Hit
                local untouched = other.Hit
                "#,
        );

        assert_eq!(index_expr_ty(&ws, file_id, "ray.Hit"), ws.ty("boolean"));
        assert_eq!(index_expr_ty(&ws, file_id, "other.Hit"), LuaType::Nil);
    }

    #[test]
    fn test_outparam_unions_effects_from_multiple_callable_candidates() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "trace.lua",
            r#"
                ---@class TraceResultBool
                ---@field Hit boolean
                local TraceResultBool = {}

                ---@class TraceResultString
                ---@field Hit string
                local TraceResultString = {}

                util = {}

                ---@outparam traceConfig.output TraceResultBool
                ---@param traceConfig table
                function util.TraceBool(traceConfig) end

                ---@outparam traceConfig.output TraceResultString
                ---@param traceConfig table
                function util.TraceString(traceConfig) end
                "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local traceData = {
                    output = ray,
                }

                ---@param flag boolean
                local function run(flag)
                    (flag and util.TraceBool or util.TraceString)(traceData)
                    local hit = traceData.output.Hit
                end
                "#,
        );

        assert_eq!(
            index_expr_ty(&ws, file_id, "traceData.output.Hit"),
            ws.ty("boolean|string")
        );
    }

    #[test]
    fn test_outparam_duplicate_replaces() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lib.lua",
            r#"
                ---@class ResultInt
                ---@field Value integer

                ---@class ResultStr
                ---@field Value string

                util = {}

                ---@outparam data.output ResultInt
                ---@outparam data.output ResultStr
                ---@param data table
                function util.Process(data) end
            "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                local ray = {}
                local data = {
                    output = ray,
                }

                util.Process(data)
                local val = data.output.Value
            "#,
        );
        // Second @outparam should win (last-writer-wins), so Value is string not integer
        assert_eq!(
            index_expr_ty(&ws, file_id, "data.output.Value"),
            ws.ty("string")
        );
    }

    /// A local whose `---@schema` was read before its schema was fetched is
    /// typed once the schema resolves.
    #[test]
    fn a_schema_fetched_after_its_tag_was_read_types_the_local() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "lua/autorun/sh_config.lua",
            "---@schema https://example.com/config.json\nlocal config = {}\n",
        );
        let url = url::Url::parse("https://example.com/config.json").expect("a URL");
        let schema =
            r#"{"title":"Config","type":"object","properties":{"port":{"type":"integer"}}}"#;

        ws.analysis.apply_fetched_schemas(convert_fetched_schemas(
            std::collections::HashMap::from([(url, schema.to_string())]),
        ));

        let typ = ws.local_ty(file_id, "config");
        assert!(matches!(typ, LuaType::Ref(_)), "{typ:?}");
    }

    /// A schema that resolved reports the url it resolved and the files it
    /// retyped, so a background fetch can re-diagnose them.
    #[test]
    fn a_resolved_schema_reports_the_files_it_retyped() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "lua/autorun/sh_config.lua",
            "---@schema https://example.com/config.json\nlocal config = {}\n",
        );
        let url = url::Url::parse("https://example.com/config.json").expect("a URL");
        let schema =
            r#"{"title":"Config","type":"object","properties":{"port":{"type":"integer"}}}"#;

        let applied = ws.analysis.apply_fetched_schemas(convert_fetched_schemas(
            std::collections::HashMap::from([(url.clone(), schema.to_string())]),
        ));

        assert_eq!(applied.resolved, vec![url]);
        assert!(
            applied.affected.contains(&file_id),
            "{:?}",
            applied.affected
        );
    }

    /// Content that does not convert resolves nothing, so the fetch that
    /// reported it is not treated as done.
    #[test]
    fn schema_content_that_does_not_convert_resolves_nothing() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lua/autorun/sh_config.lua",
            "---@schema https://example.com/config.json\nlocal config = {}\n",
        );
        let url = url::Url::parse("https://example.com/config.json").expect("a URL");

        let applied = ws.analysis.apply_fetched_schemas(convert_fetched_schemas(
            std::collections::HashMap::from([(url, "{".to_string())]),
        ));

        assert!(applied.resolved.is_empty());
        assert!(applied.affected.is_empty(), "{:?}", applied.affected);
    }

    /// A receiver out-param added to or taken from a method in another file
    /// reaches its callers as a cold build of the same text does.
    #[test]
    fn an_edited_receiver_outparam_reaches_its_callers_like_a_cold_run() {
        const WITHOUT: &str = r#"
                ---@class Panel
                ---@class Node
                ---@field ChildNodes? Panel
                local Node = {}

                ---@param x Panel
                function Node:CreateChildNodes(x) end
            "#;
        const WITH: &str = r#"
                ---@class Panel
                ---@class Node
                ---@field ChildNodes? Panel
                local Node = {}

                ---@outparam self.ChildNodes Panel
                function Node:CreateChildNodes(x) end
            "#;
        const CALLER: &str = r#"
                ---@type Node
                local node = {}

                node:CreateChildNodes()
                local children = node.ChildNodes
            "#;
        for (before, after) in [(WITHOUT, WITH), (WITH, WITHOUT)] {
            VirtualWorkspace::assert_warm_matches_cold(
                |_| {},
                &[("lib.lua", before), ("test.lua", CALLER)],
                &[("lib.lua", after)],
            );
        }
    }

    #[test]
    fn test_outparam_self_receiver_updates_field_after_colon_call() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lib.lua",
            r#"
                ---@class Panel
                ---@field Add fun(self: Panel)

                ---@class Node
                ---@field ChildNodes? Panel
                local Node = {}

                ---@outparam self.ChildNodes Panel
                function Node:CreateChildNodes() end
            "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                ---@type Node
                local node = {}

                node:CreateChildNodes()
                local children = node.ChildNodes
            "#,
        );

        assert_eq!(
            index_expr_ty(&ws, file_id, "node.ChildNodes"),
            ws.ty("Panel")
        );
    }

    #[test]
    fn test_outparam_self_receiver_updates_explicit_dot_call_receiver() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lib.lua",
            r#"
                ---@class Panel
                ---@field Add fun(self: Panel)

                ---@class Node
                ---@field ChildNodes? Panel
                local Node = {}

                ---@outparam self.ChildNodes Panel
                function Node:CreateChildNodes() end
            "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                ---@type Node
                local node = {}

                node.CreateChildNodes(node)
                local children = node.ChildNodes
            "#,
        );

        assert_eq!(
            index_expr_ty(&ws, file_id, "node.ChildNodes"),
            ws.ty("Panel")
        );
    }

    #[test]
    fn test_outparam_self_receiver_does_not_override_later_field_write() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lib.lua",
            r#"
                ---@class Panel
                ---@field Add fun(self: Panel)

                ---@class Node
                ---@field ChildNodes? Panel
                local Node = {}

                ---@outparam self.ChildNodes Panel
                function Node:CreateChildNodes() end
            "#,
        );
        let file_id = ws.def_file(
            "test.lua",
            r#"
                ---@param maybeChildren Panel?
                local function reset(maybeChildren)
                    ---@type Node
                    local node = {}

                    node:CreateChildNodes()
                    node.ChildNodes = maybeChildren
                    local children = node.ChildNodes
                end
            "#,
        );

        assert_eq!(
            index_expr_ty_at_occurrence(&ws, file_id, "node.ChildNodes", 1),
            ws.ty("Panel?")
        );
    }

    #[test]
    fn test_outparam_self_root_requires_colon_method() {
        let mut ws = VirtualWorkspace::new();

        assert!(!ws.check_code_for(
            DiagnosticCode::AnnotationUsageError,
            r#"
            ---@class Panel

            ---@outparam self.ChildNodes Panel
            function CreateChildNodes() end
            "#,
        ));
    }

    /// A class documented in two files is one shared property. The merged view takes each
    /// scalar field from the lowest-sorting contributor, whichever order the files arrive in,
    /// and re-indexing one file leaves the other's contribution standing.
    fn shared_doc_description(ws: &mut VirtualWorkspace) -> Option<String> {
        ws.get_db_mut()
            .get_property_index()
            .get_property(&LuaSemanticDeclId::TypeDecl(LuaTypeDeclId::global(
                "SharedDoc",
            )))
            .and_then(|property| property.description().cloned())
    }

    const SHARED_DOC_A: (&str, &str) = (
        "lua/shared_doc_a.lua",
        "--- doc from a\n---@class SharedDoc\n---@field alpha integer\n",
    );
    const SHARED_DOC_B: (&str, &str) = (
        "lua/shared_doc_b.lua",
        "--- doc from b\n---@class SharedDoc\n---@field beta integer\n",
    );

    #[test]
    fn test_class_documented_in_two_files_merges_in_path_order() {
        let mut a_first = VirtualWorkspace::new();
        a_first.def_file(SHARED_DOC_A.0, SHARED_DOC_A.1);
        a_first.def_file(SHARED_DOC_B.0, SHARED_DOC_B.1);

        let mut b_first = VirtualWorkspace::new();
        b_first.def_file(SHARED_DOC_B.0, SHARED_DOC_B.1);
        b_first.def_file(SHARED_DOC_A.0, SHARED_DOC_A.1);

        assert_eq!(
            shared_doc_description(&mut a_first).as_deref(),
            Some("doc from a")
        );
        assert_eq!(
            shared_doc_description(&mut b_first).as_deref(),
            Some("doc from a")
        );
    }

    #[test]
    fn test_reindexing_one_documenting_file_keeps_the_other_contribution() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(SHARED_DOC_A.0, SHARED_DOC_A.1);
        ws.def_file(SHARED_DOC_B.0, SHARED_DOC_B.1);

        // Re-index the winner; b's contribution has to be what is left.
        ws.def_file(SHARED_DOC_A.0, "---@class SharedDoc\n");

        assert_eq!(
            shared_doc_description(&mut ws).as_deref(),
            Some("doc from b")
        );

        // And the winner coming back retakes the field.
        ws.def_file(SHARED_DOC_A.0, SHARED_DOC_A.1);

        assert_eq!(
            shared_doc_description(&mut ws).as_deref(),
            Some("doc from a")
        );
    }

    #[test]
    fn test_reindexing_a_documenting_file_does_not_accumulate_tags() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(SHARED_DOC_A.0, SHARED_DOC_A.1);
        ws.def_file(
            SHARED_DOC_B.0,
            "--- doc from b\n---@class SharedDoc\n---@see Other\n",
        );
        ws.def_file(
            SHARED_DOC_B.0,
            "--- doc from b\n---@class SharedDoc\n---@see Other\n",
        );

        let tags = ws
            .get_db_mut()
            .get_property_index()
            .get_property(&LuaSemanticDeclId::TypeDecl(LuaTypeDeclId::global(
                "SharedDoc",
            )))
            .and_then(|property| property.tag_content().map(|tags| tags.get_all_tags().len()));

        assert_eq!(tags, Some(1));
    }

    #[test]
    fn doc_tag_trailing_an_opening_line_describes_it() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::AnnotationUsageError,
            r#"
            ---@class TraceResult
            ---@field Hit boolean

            local function can(p) ---@return boolean
                return p
            end

            local tr = { ---@type TraceResult
            }

            a = can(1)
            b = tr
            "#,
        ));
        assert_eq!(ws.expr_ty("a"), ws.ty("boolean"));
        assert_eq!(ws.expr_ty("b"), ws.ty("TraceResult"));
        assert!(!ws.check_code_for(
            DiagnosticCode::AnnotationUsageError,
            r#"
            print({ ---@type TraceResult
            })
            "#,
        ));
    }

    #[test]
    fn doc_tags_type_a_function_alias() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::AnnotationUsageError,
            r#"
            local function f(s) return #s end
            A = {}

            ---@param s string
            ---@return number
            A.Len = f

            ---@overload fun(): string
            A.UUID = {}
            "#,
        ));
        assert_eq!(ws.expr_ty("A.Len"), ws.ty("fun(s: string): number"));
        assert_eq!(ws.expr_ty("A.Len('a')"), ws.ty("number"));
        assert!(!ws.check_code_for(
            DiagnosticCode::AnnotationUsageError,
            r#"
            ---@param s string
            local x = 5
            "#,
        ));
    }
}
