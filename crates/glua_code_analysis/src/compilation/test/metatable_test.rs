#[cfg(test)]
mod test {
    use glua_parser::{
        LuaAstNode, LuaAstToken, LuaCallExpr, LuaExpr, LuaFuncStat, LuaIndexKey, LuaLocalFuncStat,
        LuaLocalName, LuaTableField, LuaVarExpr,
    };
    use lsp_types::NumberOrString;
    use tokio_util::sync::CancellationToken;

    use crate::{
        DiagnosticCode, Emmyrc, InFiled, LuaMemberKey, LuaMemberOwner, LuaSignatureId, LuaType,
        LuaTypeDeclId, VirtualWorkspace,
    };

    fn signature_return_type(ws: &VirtualWorkspace, file_id: crate::FileId, name: &str) -> LuaType {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let root = semantic_model.get_root();
        let closure = root
            .descendants::<LuaFuncStat>()
            .find(|stat| function_stat_name_is(stat, name))
            .and_then(|func_stat| func_stat.get_closure())
            .or_else(|| {
                root.descendants::<LuaLocalFuncStat>()
                    .find(|stat| local_function_stat_name_is(stat, name))
                    .and_then(|func_stat| func_stat.get_closure())
            })
            .expect("expected function declaration");
        let signature_id = LuaSignatureId::from_closure(file_id, &closure);
        semantic_model
            .get_db()
            .get_signature_index()
            .get(&signature_id)
            .expect("expected function signature")
            .get_return_type()
    }

    fn table_field_closure_signatures(
        ws: &VirtualWorkspace,
        file_id: crate::FileId,
        field_name: &str,
    ) -> Vec<LuaSignatureId> {
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        semantic_model
            .get_root()
            .descendants::<LuaTableField>()
            .filter_map(|field| {
                let Some(LuaIndexKey::Name(key)) = field.get_field_key() else {
                    return None;
                };
                if key.get_name_text() != field_name {
                    return None;
                }
                let Some(LuaExpr::ClosureExpr(closure)) = field.get_value_expr() else {
                    return None;
                };
                Some(LuaSignatureId::from_closure(file_id, &closure))
            })
            .collect()
    }

    fn function_stat_name_is(stat: &LuaFuncStat, name: &str) -> bool {
        match stat.get_func_name() {
            Some(LuaVarExpr::IndexExpr(index_expr)) => {
                matches!(index_expr.get_index_key(), Some(LuaIndexKey::Name(name_token)) if name_token.get_name_text() == name)
            }
            Some(LuaVarExpr::NameExpr(name_expr)) => {
                name_expr.get_name_text().as_deref() == Some(name)
            }
            _ => false,
        }
    }

    fn local_function_stat_name_is(stat: &LuaLocalFuncStat, name: &str) -> bool {
        matches!(
            stat.get_local_name().and_then(|local_name| local_name.get_name_token()),
            Some(name_token) if name_token.get_name_text() == name
        )
    }
    #[test]
    fn test_metatable() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();

        ws.def(
            r#"
            cmd = setmetatable({}, {
                --- @param command string|string[]
                __call = function (_, command)
                end,

                --- @param command string
                --- @return fun(...:string)
                __index = function(_, command)
                end,
            })
            "#,
        );

        assert!(!ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            cmd(1)
        "#
        ));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            cmd("hello)
        "#
        ));

        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
            cmd({ "hello", "world" })
        "#
        ));

        let ty = ws.expr_ty("cmd.hihihi");
        let ty_desc = ws.humanize_type(ty);
        assert_eq!(ty_desc, "fun(...: string)");
    }

    #[test]
    fn test_metatable_2() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class switch
            ---@field map table
            ---@field cachedCases table
            local switchMT = {}
            switchMT.__index = switchMT

            ---@return switch
            local function switch()
                local obj = setmetatable({
                    map = {},
                    cachedCases = {},
                }, switchMT)
                a =  obj
            end
            "#,
        );

        let ty = ws.expr_ty("a");
        assert_eq!(ws.humanize_type(ty), "switch");
    }

    #[test]
    fn test_issue_599() {
        let mut ws = VirtualWorkspace::new();

        ws.def(
            r#"
            ---@class Class.Config
            ---@field abc string
            local ClassConfigMeta = {}

            ---@type table<string, Class.Config>
            local _classConfigMap = {}


            ---@param name string
            ---@return Class.Config
            local function getConfig(name)
                local config = _classConfigMap[name]
                if not config then
                    A = setmetatable({ name = name }, { __index = ClassConfigMeta })
                end
            end
            "#,
        );

        let ty = ws.expr_ty("A");
        assert_eq!(ws.humanize_type(ty), "Class.Config");
    }

    #[test]
    fn test_return_setmetatable_data_or_table_keeps_metatable_methods() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "test.lua",
            r#"
            Glide = Glide or {}
            Glide.WeaponRegistry = Glide.WeaponRegistry or {}

            local BaseWeapon = {}
            function BaseWeapon:Initialize() end
            function BaseWeapon:Fire() end

            Glide.WeaponRegistry["base"] = BaseWeapon

            function Glide.CreateVehicleWeapon(className, data)
                local class = Glide.WeaponRegistry[className]
                assert(class)
                return setmetatable(data or {}, { __index = class })
            end

            local weapon = Glide.CreateVehicleWeapon("base")
            weapon:Initialize()
            weapon:Fire()
            A = weapon
            "#,
        );

        let return_ty = signature_return_type(&ws, file_id, "CreateVehicleWeapon");
        assert!(
            matches!(&return_ty, LuaType::Instance(_)),
            "expected CreateVehicleWeapon to keep a metatable-backed instance return type, got {return_ty:?}"
        );
        let return_ty_desc = ws.humanize_type(return_ty);
        let initialize_member_ty = ws.expr_ty("A.Initialize");
        let fire_member_ty = ws.expr_ty("A.Fire");
        assert!(
            matches!(
                initialize_member_ty,
                LuaType::Signature(_) | LuaType::DocFunction(_)
            ),
            "expected CreateVehicleWeapon return type ({return_ty_desc}) to expose Initialize via metatable, got {initialize_member_ty:?}"
        );
        assert!(
            matches!(
                fire_member_ty,
                LuaType::Signature(_) | LuaType::DocFunction(_)
            ),
            "expected CreateVehicleWeapon return type ({return_ty_desc}) to expose Fire via metatable, got {fire_member_ty:?}"
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();

        assert!(
            undefined_field_diags.is_empty(),
            "unexpected UndefinedField diagnostics for metatable-backed weapon methods: {undefined_field_diags:?}"
        );
    }

    #[test]
    fn test_setmetatable_return_signature_uses_index_type_not_table() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "test.lua",
            r#"
            Glide = Glide or {}
            Glide.WeaponRegistry = Glide.WeaponRegistry or {}

            VSWEP = {}
            function VSWEP:Initialize() end
            function VSWEP:Fire() end

            local function Register(className)
                Glide.WeaponRegistry[className] = VSWEP
            end

            Register("base")

            function Glide.CreateVehicleWeapon(className, data)
                local class = Glide.WeaponRegistry[className]
                assert(class, "Tried to create invalid weapon class: " .. className)

                return setmetatable(data or {}, { __index = class })
            end

            local weapon = Glide.CreateVehicleWeapon("base")
            A = weapon.Initialize
            "#,
        );

        let return_ty = signature_return_type(&ws, file_id, "CreateVehicleWeapon");
        assert!(
            matches!(&return_ty, LuaType::Instance(_)),
            "setmetatable return should be a metatable-backed instance, got {return_ty:?}"
        );

        let initialize_member_ty = ws.expr_ty("A");
        assert!(
            matches!(
                initialize_member_ty,
                LuaType::Signature(_) | LuaType::DocFunction(_)
            ),
            "expected returned weapon to expose Initialize from __index, got {initialize_member_ty:?}"
        );
    }

    #[test]
    fn test_in_place_setmetatable_name_argument_uses_table_backing_range() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "test.lua",
            r#"
            local base = {}
            function base:Init() end

            local obj = {}
            setmetatable(obj, { __index = base })

            obj:Init()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let undefined_field_diags: Vec<_> = diagnostics
            .iter()
            .filter(|diag| diag.code == undefined_field_code)
            .collect();

        assert!(
            undefined_field_diags.is_empty(),
            "unexpected UndefinedField diagnostics for in-place setmetatable: {undefined_field_diags:?}"
        );
    }

    #[test]
    fn test_helix_character_keeps_meta_methods_through_return_and_map() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "annotations/core.lua",
            r#"
            ---@meta
            ---@class Entity
            ---@class Player : Entity

            ---@generic T : table
            ---@param metaName `T`
            ---@return (definition) T
            function FindMetaTable(metaName) end

            ---@return any
            function Entity:GetNetVar(key) end
            "#,
        );
        ws.def_file(
            "gamemodes/helix/gamemode/core/meta/sh_character.lua",
            r#"
            ix = ix or {}
            ix.meta = ix.meta or {}
            ix.char = ix.char or {}
            ix.char.loaded = ix.char.loaded or {}

            local CHAR = ix.meta.character or {}
            CHAR.__index = CHAR
            ---@return integer
            function CHAR:GetID() return self.id end
            ---@return string
            function CHAR:GetInventory() return self.inv end
            ix.meta.character = CHAR
            "#,
        );
        ws.def_file(
            "gamemodes/helix/gamemode/core/libs/sh_character.lua",
            r#"
            function ix.char.New(data, id)
                local character = setmetatable({vars = {}}, ix.meta.character)
                character.id = id
                return character
            end

            function ix.char.Load(data, id)
                ix.char.loaded[id] = ix.char.New(data, id)
            end

            do
                local playerMeta = FindMetaTable("Player")
                function playerMeta:GetCharacter()
                    return ix.char.loaded[self:GetNetVar("char")]
                end
            end
            "#,
        );
        let probe = ws.def_file(
            "gamemodes/ixhl2rp/schema/sh_probe.lua",
            r#"
            ---@type Player
            local p
            local returned_id = ix.char.New({}, 1):GetID()
            local mapped_inventory = p:GetCharacter():GetInventory()
            "#,
        );

        assert_eq!(ws.local_ty(probe, "returned_id"), LuaType::Integer);
        assert_eq!(ws.local_ty(probe, "mapped_inventory"), LuaType::String);
    }

    #[test]
    fn test_mutual_anonymous_metatable_index_cycle_does_not_overflow() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "test.lua",
            r#"
            local mtA = {}
            local mtB = {}
            local a = setmetatable({}, mtA)
            local b = setmetatable({}, mtB)

            mtA.__index = b
            mtB.__index = a

            local value = a.missingField
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diag| diag.code == undefined_field_code),
            "expected UndefinedField diagnostic for missing member through mutual __index cycle, got {diagnostics:?}"
        );
    }

    /// Each table's type holds the other's, which leads back to its own.
    #[test]
    fn test_tables_indexing_each_other_across_files_read_both_their_fields() {
        let mut ws = VirtualWorkspace::new();
        ws.def_files(vec![
            (
                "lua/autorun/a_registry.lua",
                "Registry = { left = {}, right = {} }",
            ),
            (
                "lua/autorun/b_left.lua",
                "Registry.left = setmetatable({ width = 1 }, { __index = Registry.right })",
            ),
            (
                "lua/autorun/c_right.lua",
                "Registry.right = setmetatable({ height = 2 }, { __index = Registry.left })",
            ),
        ]);

        assert_eq!(ws.expr_ty("Registry.right.width"), LuaType::IntegerConst(1));
        assert_eq!(ws.expr_ty("Registry.left.height"), LuaType::IntegerConst(2));
    }

    #[test]
    fn test_composite_anonymous_metatable_index_cycle_does_not_overflow() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedField);

        let file_id = ws.def_file(
            "test.lua",
            r#"
            local mtA = {}
            local mtB = {}
            local a = setmetatable({}, mtA)
            local b = setmetatable({}, mtB)

            local function pick(flag)
                if flag then
                    return a
                end

                return b
            end

            local cycle = pick(MAYBE_FLAG)
            mtA.__index = cycle
            mtB.__index = cycle

            local value = a.missingField
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_field_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .any(|diag| diag.code == undefined_field_code),
            "expected UndefinedField diagnostic for missing member through composite __index cycle, got {diagnostics:?}"
        );
    }

    #[test]
    fn test_setmetatable_factory_fields_transfer_to_class_owner() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def_file(
            "test.lua",
            r#"
            local Animation = {}
            Animation.__index = Animation

            function MakeAnimation()
                local anim = {}
                anim.Func = function() end
                anim.Panel = "panel"
                return setmetatable(anim, Animation)
            end
            "#,
        );

        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let root = semantic_model.get_root();
        let animation_range = root
            .descendants::<glua_parser::LuaLocalStat>()
            .find_map(|stat| {
                let names = stat.get_local_name_list().collect::<Vec<_>>();
                let values = stat.get_value_exprs().collect::<Vec<_>>();
                let idx = names
                    .iter()
                    .position(|name| name.get_text() == "Animation")?;
                match values.get(idx)? {
                    LuaExpr::TableExpr(table) => Some(table.get_range()),
                    _ => None,
                }
            })
            .expect("expected Animation table literal");
        let owner = LuaMemberOwner::Element(InFiled::new(file_id, animation_range));
        let members = semantic_model
            .get_db()
            .get_member_index()
            .get_members(&owner)
            .expect("expected class owner members");

        assert!(
            members
                .iter()
                .any(|member| member.get_key() == &LuaMemberKey::name("Func")),
            "expected Func to be transferred to class owner, got {members:#?}"
        );
        assert!(
            members
                .iter()
                .any(|member| member.get_key() == &LuaMemberKey::name("Panel")),
            "expected Panel to be transferred to class owner, got {members:#?}"
        );
    }

    #[test]
    fn test_callable_table_parameter_resolves_as_instance_metatable() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Setting = {
                __index = {
                    apply = function(self)
                        return self.value
                    end,
                    update = function(self, value)
                        self.value = value
                        return self:apply()
                    end,
                    convert = function(self, value)
                        return value
                    end,
                },
                __call = function(class)
                    local self = setmetatable({}, class)
                    self:convert("initial")
                    local callback = function(value)
                        self:update(value)
                    end
                    callback("changed")
                    return self
                end,
            }

            setmetatable(Setting, Setting)
            "#,
        ));
    }

    #[test]
    fn test_callable_self_metatable_constructor_preserves_raw_and_index_members() {
        const SOURCE: &str = r#"
            local pending
            local function runLater(callback)
                pending = callback
            end

            local Parent = {}
            function Parent:Inherited() end
            function Parent:unregister() end

            local Methods = {}
            function Methods:Own() end
            setmetatable(Methods, { __index = Parent })

            local Constructor = {
                __index = Methods,
                __call = function(p)
                    local t = {
                        bass = true,
                        fadeStart = 0,
                        fadeEnd = 1,
                    }
                    runLater(function()
                        t.rate = 1
                        t.max = 10
                        t:Own()
                        t:Inherited()
                        t:unregister()
                    end)
                    return setmetatable(t, p)
                end,
            }
            setmetatable(Constructor, Constructor)

            local value = Constructor()
            pending()
            print(value.bass, value.fadeStart, value.fadeEnd, value.rate, value.max)
            value:Own()
            value:Inherited()
            value:unregister()
            Result = value
        "#;

        let mut inspection = VirtualWorkspace::new();
        inspection.def(SOURCE);
        let result_type = inspection.expr_ty("Result");
        assert!(
            matches!(result_type, LuaType::Instance(_)),
            "callable constructor must return an instance retaining raw backing members, got {result_type:?}"
        );

        let mut fields = VirtualWorkspace::new();
        assert!(
            fields.check_code_for(DiagnosticCode::UndefinedField, SOURCE),
            "callable self-metatable constructor must retain raw and captured dynamic fields"
        );

        let mut methods = VirtualWorkspace::new();
        assert!(
            methods.check_code_for(DiagnosticCode::UndefinedMethod, SOURCE),
            "callable self-metatable constructor must retain direct and inherited __index methods"
        );
    }

    #[test]
    fn test_callable_render_stack_product_keeps_materialized_index_methods() {
        const SOURCE: &str = r#"
            local RenderStack = {
                __index = {
                    create = function(self, data)
                        return setmetatable({
                            run = self.runDirty,
                            data = data,
                        }, self.objindex)
                    end,
                    runDirty = function(self, flags) end,
                    makeDirty = function(self) end,
                },
                __call = function(p, maincode, properties)
                    local ret = setmetatable({
                        maincode = maincode,
                        properties = properties,
                    }, p)
                    ret.objindex = { __index = ret }
                    return ret
                end,
            }
            setmetatable(RenderStack, RenderStack)

            local HoloRenderStack = RenderStack({}, {})
            local entity = {}
            entity.renderstack = HoloRenderStack:create(entity)
            entity.renderstack:makeDirty()
        "#;

        let mut inspection = VirtualWorkspace::new();
        let file_id = inspection.def(SOURCE);
        let create_id = table_field_closure_signatures(&inspection, file_id, "create")[0];
        let db = inspection.analysis.compilation.get_db();
        let create_self = db
            .get_call_site_param_index()
            .get_inferred_param(&create_id, 0);
        assert!(
            matches!(create_self, Some(LuaType::Instance(_))),
            "create self must retain the callable product instance, got {create_self:?}"
        );
        let semantic_model = inspection
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let setmetatable_return = semantic_model
            .get_root()
            .descendants::<LuaCallExpr>()
            .find(|call| {
                matches!(
                    call.get_prefix_expr(),
                    Some(LuaExpr::NameExpr(name))
                        if name.get_name_text().as_deref() == Some("setmetatable")
                ) && call
                    .get_args_list()
                    .is_some_and(|args| args.get_args().count() == 2)
            })
            .and_then(|call| semantic_model.infer_expr(LuaExpr::CallExpr(call)).ok())
            .expect("expected inferred create setmetatable return");
        assert!(
            matches!(setmetatable_return, LuaType::Instance(_)),
            "fresh inference must retain the self.objindex metatable, got {setmetatable_return:?}"
        );
        let create_return = db
            .get_signature_index()
            .get(&create_id)
            .expect("expected create signature")
            .get_return_type();
        assert!(
            matches!(create_return, LuaType::Instance(_)),
            "create must return the self.objindex-backed instance, got {create_return:?}"
        );

        let mut methods = VirtualWorkspace::new();
        assert!(methods.check_code_for(DiagnosticCode::UndefinedMethod, SOURCE));
    }

    #[test]
    fn test_cross_file_global_render_stack_product_keeps_materialized_index_methods() {
        let mut inspection = VirtualWorkspace::new();
        inspection.def_file("lua/autorun/client/init.lua", "SF = {}");
        inspection.def_file("lua/autorun/server/init.lua", "SF = {}");
        let source_id = inspection.def_file(
            "lua/starfall/sflib.lua",
            r#"
            SF.RenderStack = {
                __index = {
                    create = function(self, data)
                        return setmetatable({
                            run = self.runDirty,
                            data = data,
                        }, self.objindex)
                    end,
                    runDirty = function(self, flags) end,
                    makeDirty = function(self) end,
                },
                __call = function(p, maincode, properties)
                    local ret = setmetatable({
                        maincode = maincode,
                        properties = properties,
                    }, p)
                    ret.objindex = { __index = ret }
                    return ret
                end,
            }
            setmetatable(SF.RenderStack, SF.RenderStack)
            "#,
        );
        let consumer_id = inspection.def_file(
            "lua/entities/starfall_hologram/cl_init.lua",
            r#"
            local HoloRenderStack = SF.RenderStack({}, {})
            local entity = {}
            entity.renderstack = HoloRenderStack:create(entity)
            entity.renderstack:makeDirty()
            "#,
        );

        let create_id = table_field_closure_signatures(&inspection, source_id, "create")[0];
        let db = inspection.analysis.compilation.get_db();
        let create_self = db
            .get_call_site_param_index()
            .get_inferred_param(&create_id, 0);
        assert!(
            matches!(create_self, Some(LuaType::Instance(_))),
            "cross-file create self must retain the callable product instance, got {create_self:?}"
        );
        let create_return = db
            .get_signature_index()
            .get(&create_id)
            .expect("expected create signature")
            .get_return_type();
        assert!(
            matches!(create_return, LuaType::Instance(_)),
            "cross-file create must return the self.objindex-backed instance, got {create_return:?}"
        );
        let semantic_model = inspection
            .analysis
            .compilation
            .get_semantic_model(consumer_id)
            .expect("expected consumer semantic model");
        let holo_local = semantic_model
            .get_root()
            .descendants::<LuaLocalName>()
            .find(|name| name.get_text() == "HoloRenderStack")
            .expect("expected HoloRenderStack local");
        let holo_type = semantic_model
            .get_semantic_info(
                holo_local
                    .get_name_token()
                    .expect("expected HoloRenderStack name token")
                    .syntax()
                    .clone()
                    .into(),
            )
            .expect("expected HoloRenderStack semantic info")
            .display_typ()
            .clone();
        assert!(
            matches!(holo_type, LuaType::Instance(_)),
            "cross-file callable product local must retain its instance, got {holo_type:?}"
        );
        inspection
            .analysis
            .diagnostic
            .enable_only(DiagnosticCode::UndefinedMethod);
        let diagnostics = inspection
            .analysis
            .diagnose_file(consumer_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diagnostic| {
                diagnostic.code
                    != Some(NumberOrString::String(
                        DiagnosticCode::UndefinedMethod.get_name().to_string(),
                    ))
            }),
            "cross-file materialized product must expose makeDirty, got {diagnostics:?}"
        );
    }

    #[test]
    fn test_callable_ent_manager_return_keeps_derived_and_inherited_methods() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local LimitObject = {
                __index = {
                    inherited = function(self) end,
                },
                __call = function(p)
                    return setmetatable({ count = 0 }, p)
                end,
            }
            setmetatable(LimitObject, LimitObject)

            local EntManager = {
                __index = {
                    unregister = function(self) end,
                },
                __call = function(p)
                    local t = LimitObject()
                    t.removeCb = function() end
                    return setmetatable(t, p)
                end,
            }
            setmetatable(EntManager, EntManager)
            setmetatable(EntManager.__index, LimitObject)

            local manager = EntManager()
            manager.removeCb()
            manager:unregister()
            manager:inherited()
            "#,
        ));
    }

    #[test]
    fn test_setmetatable_does_not_expose_derived_method_before_call() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Base = {
                __index = {},
                __call = function(p)
                    return setmetatable({ value = true }, p)
                end,
            }
            setmetatable(Base, Base)

            local Derived = {
                __index = {
                    DerivedOnly = function(self) end,
                },
            }
            setmetatable(Derived, Derived)
            setmetatable(Derived.__index, Base)

            local function build()
                local t = Base()
                t:DerivedOnly()
                return setmetatable(t, Derived)
            end

            build()
            "#,
        ));
    }

    #[test]
    fn test_colon_receiver_contribution_requires_leading_self_name_leaves_methods_open() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Class = {
                __index = {
                    create = function(receiver)
                        return setmetatable({ value = true }, receiver.objindex)
                    end,
                    makeDirty = function(self) end,
                },
                __call = function(p)
                    local ret = setmetatable({}, p)
                    ret.objindex = { __index = ret }
                    return ret
                end,
            }
            setmetatable(Class, Class)

            Class():create():makeDirty()
            local probe = Class():create().makeDirty
            "#,
        );
        assert!(!is_function_type(&ws.local_ty(file_id, "probe")));
    }

    #[test]
    fn test_colon_receiver_contribution_rejects_nonleading_self_leaves_methods_open() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Class = {
                __index = {
                    create = function(prefix, self)
                        return setmetatable({ value = true }, self.objindex)
                    end,
                    makeDirty = function(self) end,
                },
                __call = function(p)
                    local ret = setmetatable({}, p)
                    ret.objindex = { __index = ret }
                    return ret
                end,
            }
            setmetatable(Class, Class)

            Class():create(nil):makeDirty()
            local probe = Class():create(nil).makeDirty
            "#,
        );
        assert!(!is_function_type(&ws.local_ty(file_id, "probe")));
    }

    #[test]
    fn test_colon_receiver_contribution_rejects_mutated_self_leaves_methods_open() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Class = {
                __index = {
                    create = function(self)
                        self = {}
                        return setmetatable({ value = true }, self.objindex)
                    end,
                    makeDirty = function(self) end,
                },
                __call = function(p)
                    local ret = setmetatable({}, p)
                    ret.objindex = { __index = ret }
                    return ret
                end,
            }
            setmetatable(Class, Class)

            Class():create():makeDirty()
            local probe = Class():create().makeDirty
            "#,
        );
        assert!(!is_function_type(&ws.local_ty(file_id, "probe")));
    }

    #[test]
    fn test_colon_receiver_contribution_rejects_ambiguous_method_signature() {
        const SOURCE: &str = r#"
            local MethodsA = {
                create = function(self)
                    return setmetatable({ value = true }, self.objindex)
                end,
            }
            local MethodsB = {
                create = function(self)
                    return setmetatable({ value = true }, self.objindex)
                end,
            }
            local function selectMethods()
                if unknownCondition then
                    return MethodsA
                end
                return MethodsB
            end
            local receiver = selectMethods()

            receiver:create():makeDirty()
        "#;

        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(SOURCE);
        let signature_ids = table_field_closure_signatures(&ws, file_id, "create");
        let call_site_params = ws.analysis.compilation.get_db().get_call_site_param_index();
        assert!(
            signature_ids.len() == 2
                && signature_ids.iter().all(|signature_id| call_site_params
                    .get_inferred_param(signature_id, 0)
                    .is_none()),
            "ambiguous receiver member signatures must not receive an exact self contribution"
        );
    }

    #[test]
    fn test_materialized_metatable_instance_missing_members_remain_visible() {
        const SOURCE: &str = r#"
            local Methods = {}
            local Constructor = {
                __index = Methods,
                __call = function(p)
                    return setmetatable({ shared = true }, p)
                end,
            }
            setmetatable(Constructor, Constructor)

            local first = Constructor()
            local second = Constructor()
            print(first.shared, second.shared, second.missingField)
            second:Missing()
        "#;

        let mut fields = VirtualWorkspace::new();
        assert!(
            !fields.check_code_for(DiagnosticCode::UndefinedField, SOURCE),
            "genuinely missing fields must remain diagnosable"
        );

        let mut methods = VirtualWorkspace::new();
        assert!(
            !methods.check_code_for(DiagnosticCode::UndefinedMethod, SOURCE),
            "genuinely missing methods must remain diagnosable"
        );
    }

    #[test]
    fn test_mutated_callable_table_parameter_is_not_used_as_instance_metatable() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Setting = {
                __index = {
                    known = function(self) end,
                },
                __call = function(class)
                    class = {}
                    local self = setmetatable({}, class)
                    self:known()
                end,
            }

            setmetatable(Setting, Setting)
            "#,
        ));
    }

    #[test]
    fn test_callable_table_nonreceiver_parameter_leaves_instance_methods_open_but_unattributed() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Setting = {
                __index = {
                    known = function(self) end,
                },
                __call = function(class, metatable)
                    local self = setmetatable({}, metatable)
                    self:known()
                    local probe = self.known
                end,
            }

            setmetatable(Setting, Setting)
            "#,
        );
        assert!(!is_function_type(&ws.local_ty(file_id, "probe")));
    }

    #[test]
    fn test_named_metatable_factory_exposes_later_method() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/autorun/server/init.lua",
            "SF = {}\ninclude(\"starfall/sflib.lua\")\n",
        );
        ws.def_file(
            "lua/autorun/client/init.lua",
            "SF = {}\ninclude(\"starfall/sflib.lua\")\n",
        );
        ws.def_file("lua/starfall/sflib.lua", "include(\"instance.lua\")\n");
        let file_id = ws.def_file(
            "lua/starfall/instance.lua",
            r#"
            SF.Instance = {}
            SF.Instance.__index = SF.Instance

            function SF.Instance.make()
                local instance = setmetatable({}, SF.Instance)
                instance.value = true
                instance:later()
                return instance
            end

            function SF.Instance:later() end
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_method_code),
            "unexpected UndefinedMethod diagnostics: {diagnostics:?}"
        );
    }

    #[test]
    fn test_colon_factory_receiver_resolves_exact_metatable_owner() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local manager = {}
            local requestClass = {}
            requestClass.__index = requestClass
            manager.requestClass = requestClass

            function requestClass:new(sender, receiver, amount, message, expiry, instance, callbackSuccess, callbackFailure)
                return setmetatable({
                    sender = sender,
                    receiver = receiver,
                    amount = amount,
                    message = message,
                    expiry = expiry,
                    instance = instance,
                    callbackSuccess = callbackSuccess,
                    callbackFailure = callbackFailure
                }, self)
            end

            if SERVER then
                function requestClass:send() end
                manager.requests = {}
                function manager:add(sender, receiver, amount, message, instance, callbackSuccess, callbackFailure)
                    local requestsForSender = self.requests[sender]
                    if not requestsForSender then
                        requestsForSender = {}
                        self.requests[sender] = requestsForSender
                    end
                    local expiry = CurTime() + 10
                    local request = requestClass:new(sender, receiver, amount, message, expiry, instance, callbackSuccess, callbackFailure)
                    requestsForSender[receiver] = request
                    request:send()
                end
            end
            "#,
        ));
    }

    /// Superseded negative: a factory passed a resolved class binds the actual
    /// call argument, so `make(Class).known` is that class's method while
    /// `make(Other).known` stays absent. (An untyped caller parameter with no
    /// resolved argument remains open — session 13's boundary, not this one.)
    #[test]
    fn test_arbitrary_factory_parameter_makes_an_instance_of_each_argument() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Class = {}
            Class.__index = Class
            function Class:known() end
            local Other = {}
            Other.__index = Other

            local function make(metatable)
                return setmetatable({}, metatable)
            end

            make(Class):known()
            local probe = make(Class).known
            local other = make(Other).known
            "#,
        );
        assert!(is_function_type(&ws.local_ty(file_id, "probe")));
        assert!(!is_function_type(&ws.local_ty(file_id, "other")));
    }

    #[test]
    fn test_mutated_colon_self_is_not_used_as_metatable_owner() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Class = {}
            Class.__index = Class
            function Class:known() end

            local Other = {}
            function Class:new()
                self = Other
                return setmetatable({}, self)
            end

            Class:new():known()
            "#,
        ));
    }

    #[test]
    fn test_cross_file_callable_class_preserves_nested_index_methods() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/autorun/server/init.lua",
            "SF = {}\ninclude(\"starfall/sflib.lua\")\n",
        );
        ws.def_file(
            "lua/autorun/client/init.lua",
            "SF = {}\ninclude(\"starfall/sflib.lua\")\n",
        );
        ws.def_file(
            "lua/starfall/sflib.lua",
            r#"
            SF.BurstObject = {
                __index = {
                    use = function(self) end,
                    check = function(self) end,
                },
                __call = function(meta, name, limit, rate, max, rate_help, max_help, scale)
                    local instance = {
                        name = "burst",
                        objects = {},
                    }
                    register(function(value)
                        instance.rate = value
                    end)
                    register(function(value)
                        instance.max = value
                    end)
                    return setmetatable(instance, meta)
                end,
            }
            setmetatable(SF.BurstObject, SF.BurstObject)
            include("libs_sh/game.lua")
            "#,
        );
        let consumer = ws.def_file(
            "lua/starfall/libs_sh/game.lua",
            r#"
            local instance = SERVER and SF.BurstObject("name", "limit", 1, 2, "rate", "max", 1)
            if SERVER then
                instance:use()
                instance:check()
            end
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(consumer, CancellationToken::new())
            .unwrap_or_default();
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));

        assert!(
            diagnostics
                .iter()
                .all(|diag| diag.code != undefined_method_code),
            "unexpected UndefinedMethod diagnostics: {diagnostics:?}"
        );
    }

    #[test]
    fn test_literal_index_later_function_overwrite_leaves_methods_open() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Class = {}
            function Class:known() end

            local Meta = { __index = Class }
            Meta.__index = function(_, key)
                return rawget(Class, key)
            end

            local value = setmetatable({}, Meta)
            value:known()
            "#,
        ));
    }

    #[test]
    fn rawget_reads_an_object_and_not_its_metatable() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let file = ws.def_file(
            "lua/autorun/sh_rawget.lua",
            r#"
            local object = setmetatable({ own = 1 }, { __index = { inherited = "x" } })
            local own = rawget(object, "own")
            local inherited = rawget(object, "inherited")
            local read = object.inherited
            "#,
        );
        let shown = ["own", "inherited", "read"].map(|name| {
            let typ = ws.local_ty(file, name);
            ws.humanize_type(typ)
        });
        assert_eq!(shown, ["1", "unknown", "\"x\""]);
    }

    #[test]
    fn test_literal_index_later_dynamic_overwrite_rejects_factory_recovery() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Class = {}
            function Class:known() end

            local dynamic_index = unknown_provider()
            local Meta = { __index = Class }
            Meta.__index = dynamic_index

            local value = setmetatable({}, Meta)
            A = value.known
            "#,
        );
        let known_type = ws.expr_ty("A");
        assert!(
            !matches!(known_type, LuaType::Signature(_) | LuaType::DocFunction(_)),
            "dynamic overwrite must not recover Class.known, got {known_type:?}"
        );
    }

    #[test]
    fn test_literal_index_supported_later_overwrite_wins() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Other = {}
            local Class = {}
            function Class:known() end

            local Meta = { __index = Other }
            Meta.__index = Class

            local value = setmetatable({}, Meta)
            value:known()
            "#,
        ));
    }

    #[test]
    fn test_duplicate_inline_index_uses_last_field() {
        let mut supported_last = VirtualWorkspace::new();
        supported_last.def(
            r#"
            local Class = {}
            function Class:known() end

            local value = setmetatable({}, {
                __index = function() end,
                __index = Class,
            })
            A = value.known
            "#,
        );
        let supported_type = supported_last.expr_ty("A");
        assert!(
            matches!(
                supported_type,
                LuaType::Signature(_) | LuaType::DocFunction(_)
            ),
            "last supported __index field must expose Class.known, got {supported_type:?}"
        );

        let mut unsupported_last = VirtualWorkspace::new();
        unsupported_last.def(
            r#"
            local Class = {}
            function Class:known() end

            local value = setmetatable({}, {
                __index = Class,
                __index = function() end,
            })
            A = value.known
            "#,
        );
        let unsupported_type = unsupported_last.expr_ty("A");
        assert!(
            !matches!(
                unsupported_type,
                LuaType::Signature(_) | LuaType::DocFunction(_)
            ),
            "last unsupported __index field must not expose Class.known, got {unsupported_type:?}"
        );
    }

    #[test]
    fn test_realm_conflicting_literal_index_owners_remain_conservative() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/autorun/server/init.lua",
            r#"
            RealmIndex = {}
            function RealmIndex:known() end
            RealmMeta = { __index = RealmIndex }
            include("literal_realm_factory.lua")
            "#,
        );
        ws.def_file(
            "lua/autorun/client/init.lua",
            r#"
            RealmMeta = {
                __index = function(_, key)
                    return rawget(RealmMeta, key)
                end,
            }
            include("literal_realm_factory.lua")
            "#,
        );
        let shared_file_id = ws.def_file(
            "lua/literal_realm_factory.lua",
            r#"
            local value = setmetatable({}, RealmMeta)
            value:known()
            "#,
        );
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let diagnostics = ws
            .analysis
            .diagnose_file(shared_file_id, CancellationToken::new())
            .unwrap_or_default();

        assert!(
            diagnostics
                .iter()
                .any(|diag| diag.code == undefined_method_code),
            "expected conflicting literal realm __index owners to preserve UndefinedMethod, got {diagnostics:?}"
        );
    }

    #[test]
    fn test_literal_index_overwrite_refreshes_across_edit_delete_and_reopen() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/literal_metatable_lifecycle.lua");
        let supported_content = r#"
            local Other = {}
            local Class = {}
            function Class:known() end
            local Meta = { __index = Other }
            Meta.__index = Class
            local value = setmetatable({}, Meta)
            value:known()
        "#;
        let unsupported_content = r#"
            local Other = {}
            local Class = {}
            function Class:known() end
            local Meta = { __index = Other }
            local value = setmetatable({}, Meta)
            value:known()
        "#;
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let has_undefined_method = |ws: &VirtualWorkspace, file_id| {
            ws.analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default()
                .iter()
                .any(|diag| diag.code == undefined_method_code)
        };

        let initial_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(unsupported_content.to_string()))
            .map(|(id, _)| id)
            .expect("literal metatable lifecycle file must be created");
        assert!(has_undefined_method(&ws, initial_file_id));

        let edited_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(supported_content.to_string()))
            .map(|(id, _)| id)
            .expect("literal metatable lifecycle file must be updated");
        assert!(!has_undefined_method(&ws, edited_file_id));

        ws.analysis
            .remove_file_by_uri(&uri)
            .0
            .expect("literal metatable lifecycle file must be removed");
        let reopened_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(unsupported_content.to_string()))
            .map(|(id, _)| id)
            .expect("literal metatable lifecycle file must reopen");
        assert!(has_undefined_method(&ws, reopened_file_id));

        let restored_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(supported_content.to_string()))
            .map(|(id, _)| id)
            .expect("literal metatable lifecycle file must be restored");
        assert!(!has_undefined_method(&ws, restored_file_id));
    }

    #[test]
    fn test_metatable_receiver_ranges_refresh_across_edit_delete_and_reopen() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/metatable_lifecycle.lua");
        let self_index_content = r#"
            local Class = {}
            Class.__index = Class
            function Class:known() end
            function Class:new()
                return setmetatable({}, self)
            end

            Class:new():known()
        "#;
        let other_index_content = r#"
            local Other = {}
            local Class = {}
            Class.__index = Other
            function Class:known() end
            function Class:new()
                return setmetatable({}, self)
            end

            Class:new():known()
        "#;
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let has_undefined_method = |ws: &VirtualWorkspace, file_id| {
            ws.analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default()
                .iter()
                .any(|diag| diag.code == undefined_method_code)
        };

        let initial_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(self_index_content.to_string()))
            .map(|(id, _)| id)
            .expect("metatable lifecycle file must be created");
        assert!(!has_undefined_method(&ws, initial_file_id));

        let edited_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(other_index_content.to_string()))
            .map(|(id, _)| id)
            .expect("metatable lifecycle file must be updated");
        assert!(has_undefined_method(&ws, edited_file_id));

        ws.analysis
            .remove_file_by_uri(&uri)
            .0
            .expect("metatable lifecycle file must be removed");
        let reopened_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(other_index_content.to_string()))
            .map(|(id, _)| id)
            .expect("metatable lifecycle file must reopen");
        assert!(has_undefined_method(&ws, reopened_file_id));

        let restored_file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(self_index_content.to_string()))
            .map(|(id, _)| id)
            .expect("metatable lifecycle file must be restored");
        assert!(!has_undefined_method(&ws, restored_file_id));
    }

    #[test]
    fn test_realm_conflicting_index_owners_remain_conservative() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/autorun/server/init.lua",
            r#"
            RealmClass = {}
            RealmClass.__index = RealmClass
            function RealmClass:known() end
            include("realm_factory.lua")
            "#,
        );
        ws.def_file(
            "lua/autorun/client/init.lua",
            r#"
            local Other = {}
            RealmClass = {}
            RealmClass.__index = Other
            include("realm_factory.lua")
            "#,
        );
        let shared_file_id = ws.def_file(
            "lua/realm_factory.lua",
            r#"
            function RealmClass:new()
                return setmetatable({}, self)
            end

            RealmClass:new():known()
            "#,
        );
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let diagnostics = ws
            .analysis
            .diagnose_file(shared_file_id, CancellationToken::new())
            .unwrap_or_default();

        assert!(
            diagnostics
                .iter()
                .any(|diag| diag.code == undefined_method_code),
            "expected conflicting realm __index owners to preserve UndefinedMethod, got {diagnostics:?}"
        );
    }

    #[test]
    fn test_realm_mixed_table_and_function_index_remains_conservative() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/autorun/server/init.lua",
            r#"
            RealmClass = {}
            RealmClass.__index = RealmClass
            function RealmClass:known() end
            include("realm_function_index.lua")
            "#,
        );
        ws.def_file(
            "lua/autorun/client/init.lua",
            r#"
            RealmClass = {}
            RealmClass.__index = function(_, key)
                return rawget(RealmClass, key)
            end
            include("realm_function_index.lua")
            "#,
        );
        let shared_file_id = ws.def_file(
            "lua/realm_function_index.lua",
            r#"
            function RealmClass:new()
                return setmetatable({}, self)
            end

            RealmClass:new():known()
            "#,
        );
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let diagnostics = ws
            .analysis
            .diagnose_file(shared_file_id, CancellationToken::new())
            .unwrap_or_default();

        assert!(
            diagnostics
                .iter()
                .any(|diag| diag.code == undefined_method_code),
            "expected mixed table/function __index owners to preserve UndefinedMethod, got {diagnostics:?}"
        );
    }

    #[test]
    fn test_union_table_and_function_index_remains_conservative() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            ---@class UnionIndexClass
            local Class = {}
            ---@type UnionIndexClass|fun(self: table, key: string): unknown
            local index = Class
            Class.__index = index
            function Class:known() end

            function Class:new()
                return setmetatable({}, self)
            end

            Class:new():missing()
            "#,
        ));
    }

    #[test]
    fn test_metatable_factory_missing_method_still_diagnoses() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Class = {}
            Class.__index = Class
            function Class:new()
                return setmetatable({}, self)
            end

            Class:new():missing()
            "#,
        ));
    }

    #[test]
    fn test_non_self_index_does_not_expose_class_method() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Class = {}
            local Other = {}
            Class.__index = Other
            function Class:known() end
            function Class:new()
                return setmetatable({}, self)
            end

            Class:new():known()
            "#,
        ));
    }

    #[test]
    fn concrete_inferred_returns_follow_late_member_types_to_a_fixpoint() {
        let mut ws = VirtualWorkspace::new();
        let player_path = "lua/a_player.lua";
        let player_source = r#"
            Player = Player or {}

            function Player:GetGender()
                return self._Gender or GENDER_NEUTRAL
            end

            local genders = Config.gender
            function Player:GetTitle()
                return genders[self:GetGender()].title
            end

            function Player:GetLabel()
                return self:GetTitle()
            end
        "#;
        ws.def_files(vec![
            (player_path, player_source),
            ("lua/b_male_write.lua", "Player._Gender = GENDER_MALE"),
            ("lua/c_female_write.lua", "Player._Gender = GENDER_FEMALE"),
            (
                "lua/d_config.lua",
                r#"
                Config = { gender = {
                    [GENDER_NEUTRAL] = { title = "neutral" },
                    [GENDER_MALE] = { title = "male" },
                    [GENDER_FEMALE] = { title = "female" },
                } }
                "#,
            ),
            (
                "lua/e_enums.lua",
                "GENDER_NEUTRAL = \"Neutral\"\nGENDER_MALE = \"Male\"\nGENDER_FEMALE = \"Female\"",
            ),
        ]);

        let player_uri = ws.virtual_url_generator.new_uri(player_path);
        let player_file = ws
            .analysis
            .get_file_id(&player_uri)
            .expect("expected player file");
        let title_return = signature_return_type(&ws, player_file, "GetTitle");
        let label_return = signature_return_type(&ws, player_file, "GetLabel");
        let cold = (
            ws.humanize_type_detailed(title_return),
            ws.humanize_type_detailed(label_return),
        );
        let expected = (
            "(\"female\"|\"male\"|\"neutral\")".to_string(),
            "(\"female\"|\"male\"|\"neutral\")".to_string(),
        );
        assert_eq!(cold, expected);

        ws.analysis
            .update_file_text_only(&player_uri, format!("{player_source}\n"));
        ws.analysis.reindex_files(vec![player_file]);

        let title_return = signature_return_type(&ws, player_file, "GetTitle");
        let label_return = signature_return_type(&ws, player_file, "GetLabel");
        let warm = (
            ws.humanize_type_detailed(title_return),
            ws.humanize_type_detailed(label_return),
        );
        assert_eq!(warm, expected);
    }

    #[test]
    fn inferred_returns_follow_late_settled_dynamic_fields_to_a_fixpoint() {
        // The writer's `Ranks[rank]` prefix only resolves once the
        // `pairs(Ranks)` loop variables settle, so `iconMat` lands after the
        // returner's `.iconMat` read was taken. Sorting the returner first
        // forces that late publication on a cold build.
        let mut ws = VirtualWorkspace::new();
        let returner_path = "lua/a_returner.lua";
        let returner_source = r#"
            ---@class IMaterial
            ---@return IMaterial
            function Material(path) end

            function GetRankData(rank)
                return Ranks[rank]
            end

            function GetRankIconMaterial(rank)
                return GetRankData(rank).iconMat
            end

            function GetRankMissing(rank)
                return GetRankData(rank).nope
            end
        "#;
        ws.def_files(vec![
            (returner_path, returner_source),
            (
                "lua/b_ranks.lua",
                r#"
                Ranks = {
                    admin = { title = "Admin" },
                    user = { title = "User" },
                }

                for rank, data in pairs(Ranks) do
                    Ranks[rank].iconMat = Material("icon.vmt")
                end
                "#,
            ),
        ]);

        let returner_uri = ws.virtual_url_generator.new_uri(returner_path);
        let returner_file = ws
            .analysis
            .get_file_id(&returner_uri)
            .expect("expected returner file");
        let cold_icon = ws.humanize_type_detailed(signature_return_type(
            &ws,
            returner_file,
            "GetRankIconMaterial",
        ));
        let cold_missing =
            ws.humanize_type_detailed(signature_return_type(&ws, returner_file, "GetRankMissing"));
        assert_eq!(cold_icon, "IMaterial");
        assert_eq!(cold_missing, "nil");

        ws.analysis
            .update_file_text_only(&returner_uri, format!("{returner_source}\n"));
        ws.analysis.reindex_files(vec![returner_file]);

        let warm_icon = ws.humanize_type_detailed(signature_return_type(
            &ws,
            returner_file,
            "GetRankIconMaterial",
        ));
        let warm_missing =
            ws.humanize_type_detailed(signature_return_type(&ws, returner_file, "GetRankMissing"));
        assert_eq!(warm_icon, "IMaterial");
        assert_eq!(warm_missing, "nil");
    }

    #[test]
    fn test_class_annotated_metatable_keeps_methods_after_in_place_setmetatable() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local settings = {}

            ---@class Convar
            local meta = {}
            meta.__index = meta

            function meta:GetValue()
                return self.value
            end

            local function Add(name)
                local t = {}
                setmetatable(t, meta)
                t:GetValue()
                settings[name] = t
                return t
            end

            local obj = settings["a"]
            obj:GetValue()
            "#,
        ));
    }

    #[test]
    fn test_accessor_func_on_unannotated_metatable_table_keeps_accessors() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local meta = {}
            meta.__index = meta
            AccessorFunc(meta, "iMat", "Material")

            local function Create()
                local t = {}
                setmetatable(t, meta)
                t:SetMaterial("a")
                return t:GetMaterial()
            end
            "#,
        ));
    }

    #[test]
    fn test_class_annotated_metatable_factory_fields_are_class_fields() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedField,
            r#"
            ---@class Weather
            local meta = {}
            meta.__index = meta

            ---@return Weather
            function Create(name)
                local t = {}
                t.Name = name
                setmetatable(t, meta)
                return t
            end

            local w = Create("rain")
            print(w.Name)
            "#,
        ));
    }

    #[test]
    fn test_metatable_factory_constructor_fields_are_instance_fields() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedField,
            r#"
            local meta = {}
            meta.__index = meta

            function meta:Describe()
                return self.name, self[1]
            end

            local function create(name, first)
                local t = { first, name = name }
                setmetatable(t, meta)
                return t
            end
            "#,
        ));
    }

    #[test]
    fn test_metatable_factory_positional_constructor_fields_are_instance_fields() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedField,
            r#"
            local meta = {}
            meta.__index = meta

            function meta:First()
                return self[1], self[2]
            end

            local function create(ent, center)
                local t = { ent, center }
                setmetatable(t, meta)
                return t
            end
            "#,
        ));
    }

    #[test]
    fn test_metatable_factory_positional_constructor_does_not_open_other_indices() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedField,
            r#"
            local meta = {}
            meta.__index = meta

            function meta:Third()
                return self[3]
            end

            local function create(ent, center)
                local t = { ent, center }
                setmetatable(t, meta)
                return t
            end
            "#,
        ));
    }

    #[test]
    fn test_metatable_index_taken_from_a_function_defined_elsewhere_leaves_methods_open() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local methods = {}
            function methods:Known() end

            local shared = {
                __index = function(_, key)
                    return methods[key]
                end,
            }

            local object = setmetatable({}, { __index = shared.__index })
            object:Known()
            "#,
        ));
    }

    #[test]
    fn test_named_metatable_index_taken_from_a_function_defined_elsewhere_leaves_methods_open() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local methods = {}
            function methods:Known() end

            local shared = {
                __index = function(_, key)
                    return methods[key]
                end,
            }

            local metatable = { __index = shared.__index }
            local object = setmetatable({}, metatable)
            object:Known()
            "#,
        ));
    }

    #[test]
    fn test_metatable_without_index_still_reports_undefined_methods() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local shared = { __call = function() end }
            local object = setmetatable({}, { __call = shared.__call })
            object:Known()
            "#,
        ));
    }

    #[test]
    fn test_statement_setmetatable_narrows_param_in_flow() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = {}
            function Proto:Ping() return 7 end

            local function init(tbl)
                setmetatable(tbl, { __index = Proto })
                return tbl:Ping()
            end
            res = init({})
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "res"), "7");
    }

    #[test]
    fn test_subexpression_setmetatable_does_not_narrow_the_local() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedField);
        let file_id = ws.def(
            r#"
            local META = {}
            META.__index = META

            local function make_template(name)
                local builder
                if name then
                    builder = {}
                else
                    builder = { PART = {} }
                    builder.PART.Builder = builder
                end
                return setmetatable(builder, META), builder.PART
            end

            local _, part = make_template("x")
            function part:SetBone(val)
                self.Bone = val
            end
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diag| {
                diag.code
                    != Some(NumberOrString::String(
                        DiagnosticCode::UndefinedField.get_name().to_string(),
                    ))
            }),
            "value-position setmetatable must not narrow builder to one literal: {diagnostics:?}"
        );
    }

    #[test]
    fn test_statement_setmetatable_keeps_assigned_literal_members() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedField);
        let file_id = ws.def(
            r#"
            local AnimStack
            AnimStack = {
                __index = {
                    push = function(self, part) end,
                },
                __call = function(meta)
                    return setmetatable({ stack = {} }, meta)
                end,
                get = function(ent) return AnimStack() end,
            }
            setmetatable(AnimStack, AnimStack)

            local stack = AnimStack.get(nil)
            stack:push(nil)
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diag| {
                diag.code
                    != Some(NumberOrString::String(
                        DiagnosticCode::UndefinedField.get_name().to_string(),
                    ))
            }),
            "the target's own literal members must survive statement narrowing: {diagnostics:?}"
        );
    }

    #[test]
    fn test_statement_setmetatable_does_not_apply_before_the_statement() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = {}
            function Proto:Ping() return 7 end

            local function init(tbl)
                before = tbl:Ping()
                setmetatable(tbl, { __index = Proto })
                return tbl:Ping()
            end
            after = init({})
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "after"), "7");
        assert_ne!(
            humanized_expr(&mut ws, "before"),
            "7",
            "a read before the statement must not inherit through it"
        );
    }

    #[test]
    fn test_statement_setmetatable_removal_stops_inheritance() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = {}
            function Proto:Ping() return 7 end

            local function init(tbl)
                setmetatable(tbl, { __index = Proto })
                bound = tbl:Ping()
                setmetatable(tbl, nil)
                return tbl:Ping()
            end
            removed = init({})
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "bound"), "7");
        assert_ne!(
            humanized_expr(&mut ws, "removed"),
            "7",
            "a read after removing the metatable must not inherit through it"
        );
    }

    #[test]
    fn test_statement_setmetatable_does_not_narrow_another_table_or_shadow() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = {}
            function Proto:Ping() return 7 end

            local function init(tbl, other)
                setmetatable(tbl, { __index = Proto })
                other_res = other:Ping()
                do
                    local tbl = {}
                    shadow_res = tbl:Ping()
                end
                return tbl:Ping()
            end
            outer_res = init({}, {})
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "outer_res"), "7");
        assert_ne!(
            humanized_expr(&mut ws, "other_res"),
            "7",
            "binding one parameter must not narrow another"
        );
        assert_ne!(
            humanized_expr(&mut ws, "shadow_res"),
            "7",
            "a shadowed local must not inherit through the outer binding"
        );
    }

    #[test]
    fn test_statement_setmetatable_respects_realm() {
        let mut ws = VirtualWorkspace::new();
        let server_file = ws.def_file(
            "lua/autorun/server/realm_proto.lua",
            r#"
            ServerRealmProto = {}
            function ServerRealmProto:Ping() return 7 end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_realm_proto.lua",
            r#"
            SharedRealmProto = {}
            function SharedRealmProto:Ping() return 9 end
            "#,
        );
        let client_file = ws.def_file(
            "lua/autorun/client/realm_probe.lua",
            r#"
            local function from_server(tbl)
                setmetatable(tbl, { __index = ServerRealmProto })
                return tbl:Ping()
            end
            local function from_shared(tbl)
                setmetatable(tbl, { __index = SharedRealmProto })
                return tbl:Ping()
            end
            cl_server_res = from_server({})
            cl_shared_res = from_shared({})
            "#,
        );
        let realms = ws.analysis.compilation.get_db().get_gmod_infer_index();
        assert_eq!(
            realms.get_realm_at_offset(&server_file, 100.into()),
            crate::GmodRealm::Server
        );
        assert_eq!(
            realms.get_realm_at_offset(&client_file, 100.into()),
            crate::GmodRealm::Client
        );
        assert_eq!(humanized_expr(&mut ws, "cl_shared_res"), "9");
        assert_ne!(
            humanized_expr(&mut ws, "cl_server_res"),
            "7",
            "a client read must not inherit a server-only method"
        );
    }

    #[test]
    fn test_union_metatable_index_resolves_both_branches() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local A = { a = 1 }
            local B = { b = "hi" }
            ---@type boolean
            local flag
            local chosen = flag and A or B
            local obj = setmetatable({}, { __index = chosen })
            val_a = obj.a
            val_b = obj.b
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "val_a"), "1?");
        assert_eq!(humanized_expr(&mut ws, "val_b"), "\"hi\"?");
    }

    #[test]
    fn test_union_metatable_index_inline_binary_resolves_both_arms() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local A = { a = 1 }
            local B = { b = "hi" }
            ---@type boolean
            local flag
            local obj = setmetatable({}, { __index = flag and A or B })
            val_a = obj.a
            val_b = obj.b
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "val_a"), "1?");
        assert_eq!(humanized_expr(&mut ws, "val_b"), "\"hi\"?");
    }

    #[test]
    fn test_union_metatable_index_missing_arm_matches_plain_union_read() {
        // The nil arm of `chosen` is dropped by plain union reads on main, so
        // the metatable read must agree with the plain read arm for arm
        // rather than inventing its own nullability.
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local A = { a = 1 }
            ---@type boolean
            local flag
            local chosen
            if flag then
                chosen = A
            end
            local obj = setmetatable({}, { __index = chosen })
            val_a = obj.a
            plain_a = chosen.a
            "#,
        );
        assert_eq!(
            humanized_expr(&mut ws, "val_a"),
            humanized_expr(&mut ws, "plain_a")
        );
        assert!(humanized_expr(&mut ws, "val_a").contains('1'));
    }

    #[test]
    fn test_statement_union_metatable_index_narrows_to_both_arms() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local A = { a = 1 }
            local B = { b = "hi" }
            ---@type boolean
            local flag
            local function init(tbl)
                setmetatable(tbl, { __index = flag and A or B })
                return tbl.a, tbl.b
            end
            stmt_a, stmt_b = init({})
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "stmt_a"), "1?");
        assert_eq!(humanized_expr(&mut ws, "stmt_b"), "\"hi\"?");
    }

    #[test]
    fn test_opaque_metatable_index_never_inherits() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local A = { a = 1 }
            local function opaque() end
            local obj = setmetatable({}, { __index = opaque() })
            val_a = obj.a
            local named = setmetatable({}, { __index = some_unknown_index })
            named_a = named.a
            "#,
        );
        assert!(
            !humanized_expr(&mut ws, "val_a").contains('1'),
            "opaque __index must not inherit A's field, got {}",
            humanized_expr(&mut ws, "val_a")
        );
        assert!(
            !humanized_expr(&mut ws, "named_a").contains('1'),
            "unknown __index must not inherit A's field, got {}",
            humanized_expr(&mut ws, "named_a")
        );
    }

    #[test]
    fn test_phase2_include_and_wrapper_load_return_value() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/mylib/mod.lua",
            r#"
            return { value = 123 }
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_loader.lua",
            r#"
            function MyInclude(path)
                return include(path)
            end
            local direct = include("mylib/mod.lua")
            local wrapped = MyInclude("mylib/mod.lua")
            local compiled = CompileFile("mylib/mod.lua")()
            out_direct = direct.value
            out_wrapped = wrapped.value
            out_compiled = compiled.value
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_direct"), "123");
        assert_eq!(humanized_expr(&mut ws, "out_wrapped"), "123");
        assert_eq!(humanized_expr(&mut ws, "out_compiled"), "123");
    }

    #[test]
    fn forwarded_load_only_claims_unchanged_parameters() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        let target = ws.def_file("lua/autorun/settings.lua", "return { value = 123 }");
        ws.def_file("lua/configs/settings.lua", "return { value = 456 }");
        let loader = ws.def_file(
            "lua/autorun/sh_loader.lua",
            r#"
            function Passthrough(path)
                return include(path)
            end
            function Rebased(path)
                path = "configs/" .. path
                return include(path)
            end
            function Shadowed(path)
                local path = "configs/settings.lua"
                return include(path)
            end
            out_unchanged = Passthrough("settings.lua").value
            local rebased = Rebased("settings.lua")
            local shadowed = Shadowed("settings.lua")
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_unchanged"), "123");
        let sites = ws
            .get_db_mut()
            .get_file_dependencies_index()
            .get_dependency_sites(&loader)
            .unwrap();
        assert!(sites.iter().any(|site| {
            site.target_file_id == Some(target) && site.original_expr.starts_with("Passthrough(")
        }));
        assert!(
            !sites.iter().any(|site| {
                site.target_file_id == Some(target)
                    && (site.original_expr.starts_with("Rebased(")
                        || site.original_expr.starts_with("Shadowed("))
            }),
            "the caller's path does not identify the file actually loaded: {sites:?}"
        );
    }

    #[test]
    fn file_scoped_loader_does_not_claim_getter_of_same_named_upvalue() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/addon/sh_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New() return _G.META end
            function exmeta.LoadFile(path)
                NAME = nil
                META = {}
                include(path)
            end
            "#,
        );
        ws.def_file(
            "lua/addon/sh_other.lua",
            r#"
            local META = { unrelated = "other" }
            Other = {}
            function Other.Get() return META end
            "#,
        );
        ws.def_file(
            "lua/addon/meta/base.lua",
            r#"
            NAME = "LoadedPrototype"
            local prototype = exmeta.New()
            prototype.loaded = 3
            local state = Other.Get()
            state.foreign = "state"
            out_unrelated = state.unrelated
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("addon/sh_loader.lua")
            include("addon/sh_other.lua")
            exmeta.LoadFile("addon/meta/base.lua")
            out_loaded = LoadedPrototype.loaded
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_loaded"), "3");
        assert_eq!(humanized_expr(&mut ws, "out_unrelated"), "\"other\"");
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("LoadedPrototype"));
        let members = ws
            .get_db_mut()
            .get_member_index()
            .get_members(&owner)
            .unwrap();
        assert!(
            !members
                .iter()
                .any(|member| member.get_key() == &LuaMemberKey::name("foreign"))
        );
    }

    #[test]
    fn forwarded_load_resolves_relative_to_the_primitive_call_file() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        let target = ws.def_file("lua/lib/settings.lua", "return { value = 123 }");
        let decoy = ws.def_file("lua/autorun/settings.lua", "return { value = 789 }");
        ws.def_file("lua/outer/settings.lua", "return { value = 456 }");
        ws.def_file(
            "lua/lib/loader.lua",
            r#"
            function LoadSettings(path)
                if SERVER then AddCSLuaFile(path) end
                return include(path)
            end
            "#,
        );
        ws.def_file(
            "lua/outer/wrapper.lua",
            "function LoadWrapped(path) return LoadSettings(path) end",
        );
        let caller = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("lib/loader.lua")
            include("outer/wrapper.lua")
            out_settings = LoadWrapped("settings.lua").value
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_settings"), "123");
        let db = ws.get_db_mut();
        let deps = db.get_file_dependencies_index();
        let kinds = deps.get_dependency_kinds(&caller, &target).unwrap();
        assert!(kinds.contains(&crate::LuaDependencyKind::Include));
        assert!(kinds.contains(&crate::LuaDependencyKind::AddCSLuaFile));
        assert!(deps.get_dependency_kinds(&caller, &decoy).is_none());
        let loads = db.get_gmod_load_index();
        let loaded = loads.get_file_info(&target).unwrap();
        assert!(
            loaded
                .incoming_edges
                .iter()
                .any(|edge| edge.source_file_id == caller)
        );
        assert!(
            !loads
                .get_file_info(&decoy)
                .unwrap()
                .incoming_edges
                .iter()
                .any(|edge| edge.source_file_id == caller)
        );

        ws.def_file("lua/lib/settings.lua", "return { value = 234 }");
        assert_eq!(humanized_expr(&mut ws, "out_settings"), "234");
    }

    #[test]
    fn test_phase2_realm_narrowed_wrapper_load_skips_other_realm_caller() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/mylib/mod.lua",
            r#"
            return { value = 123 }
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_loader.lua",
            r#"
            function MyInclude(path)
                if SERVER then
                    return include(path)
                end
            end
            "#,
        );
        ws.def_file(
            "lua/sv_init.lua",
            r#"
            include("autorun/sh_loader.lua")
            local v = MyInclude("mylib/mod.lua")
            out_server = v.value
            "#,
        );
        ws.def_file(
            "lua/cl_init.lua",
            r#"
            include("autorun/sh_loader.lua")
            local v = MyInclude("mylib/mod.lua")
            out_client = v and v.value
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_server"), "123");
        assert_eq!(humanized_expr(&mut ws, "out_client"), "nil");
    }

    #[test]
    fn review118_forwarded_load_does_not_treat_local_realm_names_as_globals() {
        use crate::{GmodStateMask, LuaDependencyKind};

        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        let target = ws.def_file("lua/lib/settings.lua", "return { value = 123 }");
        ws.def_file(
            "lua/lib/sh_loader.lua",
            r#"
            function ParameterGate(path, CLIENT)
                if CLIENT then return include(path) end
            end
            function LocalGate(path, enabled)
                local SERVER = enabled
                if not (SERVER) then return end
                return include(path)
            end
            function GlobalGate(path)
                if SERVER then return include(path) end
            end
            "#,
        );
        let caller = ws.def_file(
            "lua/autorun/sv_init.lua",
            r#"
            include("lib/sh_loader.lua")
            local param = ParameterGate("settings.lua", true)
            local local_gate = LocalGate("settings.lua", true)
            out_global = GlobalGate("settings.lua").value
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_global"), "123");
        let db = ws.get_db_mut();
        let deps = db.get_file_dependencies_index();
        let sites = deps.get_dependency_sites(&caller).unwrap();
        for name in ["ParameterGate(", "LocalGate("] {
            let site = sites
                .iter()
                .find(|site| {
                    site.target_file_id == Some(target) && site.original_expr.starts_with(name)
                })
                .expect("conditional literal path should still link to the load target");
            assert_eq!(site.kind, LuaDependencyKind::Dispatched, "{name}: {site:?}");
            assert_eq!(site.realms, None, "{name}: {site:?}");
        }
        let site = sites
            .iter()
            .find(|site| {
                site.target_file_id == Some(target) && site.original_expr.starts_with("GlobalGate(")
            })
            .unwrap();
        assert_eq!(site.kind, LuaDependencyKind::Include);
        assert_eq!(site.realms, Some(GmodStateMask::SERVER));
    }

    #[test]
    fn review118_scoped_class_loader_requires_real_global_resets() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/addon/sh_loader.lua",
            r#"
            function RealLoader(path)
                NAME = nil
                META = {}
                include(path)
            end
            do
                local META
                function PrivateSlotLoader(path)
                    NAME = nil
                    META = {}
                    include(path)
                end
            end
            do
                local NAME
                function PrivateNameLoader(path)
                    NAME, BASE = nil, nil
                    META = {}
                    include(path)
                end
            end
            do
                local _G = {}
                function PrivateGlobalLoader(path)
                    NAME = nil
                    _G.META = {}
                    include(path)
                end
            end
            do
                local _ENV = {}
                function PrivateEnvironmentLoader(path)
                    NAME = nil
                    _ENV["META"] = {}
                    include(path)
                end
            end
            "#,
        );
        let positive = ws.def_file("lua/addon/meta/real.lua", r#"NAME = "RealPrototype""#);
        let negatives = [
            ("lua/addon/meta/slot.lua", "PrivateSlotPrototype"),
            ("lua/addon/meta/name.lua", "PrivateNamePrototype"),
            ("lua/addon/meta/global.lua", "PrivateGlobalPrototype"),
            ("lua/addon/meta/env.lua", "PrivateEnvironmentPrototype"),
        ]
        .map(|(path, name)| {
            let content = format!("NAME = \"{name}\"\nBASE = \"ActualBase\"");
            (ws.def_file(path, &content), name)
        });
        ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("addon/sh_loader.lua")
            RealLoader("addon/meta/real.lua")
            PrivateSlotLoader("addon/meta/slot.lua")
            PrivateNameLoader("addon/meta/name.lua")
            PrivateGlobalLoader("addon/meta/global.lua")
            PrivateEnvironmentLoader("addon/meta/env.lua")
            "#,
        );
        let db = ws.get_db_mut();
        let inference = db.get_gmod_infer_index();
        assert_eq!(
            inference.loader_binding_for_slot(positive, "META", 0.into()),
            Some(&LuaTypeDeclId::global("RealPrototype"))
        );
        for (target, name) in negatives {
            assert_eq!(
                inference.loader_binding_for_slot(target, "META", 0.into()),
                None,
                "{name} was synthesized from private state"
            );
        }
    }

    #[test]
    fn a_loaded_file_that_replaces_the_loader_slot_leaves_the_class_there() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/addon/sh_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New() return _G["META"] end
            function exmeta.LoadFile(filename)
                NAME = nil
                _G["META"] = {}
                include(filename)
            end
            "#,
        );
        let path = "lua/addon/meta/widget.lua";
        let source = r#"
            NAME = "Widget"
            META = META or {}
            META = _G.META or {}
            META = rawget(_G, "META") or {}
            local original = META
            function original:Kept() end
            META = ({ base = META })
            local replacement = META
            function replacement:Stray() end
            function META:AlsoStray() end
            local fetched = exmeta.New()
            function META:__call() end
        "#;
        let file = ws.def_file(path, source);
        ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("addon/sh_loader.lua")
            exmeta.LoadFile("addon/meta/widget.lua")
            "#,
        );
        let class = LuaType::Def(LuaTypeDeclId::global("Widget"));
        let members = |ws: &mut VirtualWorkspace| {
            let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("Widget"));
            let mut names = ws
                .get_db_mut()
                .get_member_index()
                .get_members(&owner)
                .into_iter()
                .flatten()
                .map(|member| member.get_key().to_path())
                .collect::<Vec<_>>();
            names.sort_unstable();
            names
        };
        assert_eq!(ws.local_ty(file, "original"), class);
        assert_ne!(ws.local_ty(file, "replacement"), class);
        assert_ne!(ws.local_ty(file, "fetched"), class);
        assert_eq!(members(&mut ws), ["Kept"]);

        ws.def_file(path, &source.replace("META = ({ base = META })", ""));
        assert_eq!(ws.local_ty(file, "replacement"), class);
        assert_eq!(ws.local_ty(file, "fetched"), class);
        assert_eq!(members(&mut ws), ["AlsoStray", "Kept", "Stray", "__call"]);

        ws.def_file(path, source);
        assert_ne!(ws.local_ty(file, "replacement"), class);
        assert_eq!(members(&mut ws), ["Kept"]);
    }

    #[test]
    fn test_phase2_file_scoped_class_loader_synthesizes_classes_and_inheritance() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/myaddon/sh_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New()
                return _G["META"]
            end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
            "#,
        );
        ws.def_file(
            "lua/myaddon/meta/base_el.lua",
            r#"
            NAME = "BaseElement"
            local El = exmeta.New()
            El.Speed = 10
            function El:GetSpeed()
                return self.Speed
            end
            "#,
        );
        let child_file = ws.def_file(
            "lua/myaddon/meta/sub_el.lua",
            r#"
            NAME = "SubElement"
            BASE = "BaseElement"
            local Sub = exmeta.New()
            Sub.Width = 5
            function Sub:Compute()
                return self:GetSpeed() + self.Width
            end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("myaddon/sh_loader.lua")
            exmeta.LoadFile("myaddon/meta/base_el.lua")
            exmeta.LoadFile("myaddon/meta/sub_el.lua")
            out_global = SubElement:Compute()
            "#,
        );

        let diagnostics = ws
            .analysis
            .diagnose_file(child_file, CancellationToken::new())
            .unwrap_or_default();
        let undef_method = Some(lsp_types::NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let undef_field = Some(lsp_types::NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == undef_method || d.code == undef_field),
            "expected no undefined method/field in loaded class file, got {diagnostics:?}"
        );
        assert_eq!(humanized_expr(&mut ws, "out_global"), "integer");
    }

    #[test]
    fn test_phase2_file_scoped_class_loader_tracks_registration_edits() {
        use DiagnosticCode::{UndefinedGlobal, UndefinedMethod};

        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        let loader = "lua/myaddon/sh_loader.lua";
        let getter = "lua/myaddon/sh_getter.lua";
        let load = r#"
            exmeta = {}
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
        "#;
        let get = r#"function exmeta.New() return _G["META"] end"#;
        let item = r#"
            NAME = "LoadedItem"
            local Item = exmeta.New()
            function Item:Compute() return 1 end
        "#;
        ws.def_files(vec![
            (loader, load),
            (getter, get),
            ("lua/myaddon/meta/item.lua", item),
        ]);
        let caller = ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("myaddon/sh_loader.lua")
            include("myaddon/sh_getter.lua")
            exmeta.LoadFile("myaddon/meta/item.lua")
            out = LoadedItem:Compute()
            "#,
        );
        let unrelated = ws.def_file(
            "lua/autorun/sh_other.lua",
            r#"include("myaddon/sh_getter.lua")"#,
        );
        for (file, original, edited, code) in [
            (getter, get, get.replace("META", "ELSE"), UndefinedMethod),
            (loader, load, load.replace("NAME", "KIND"), UndefinedGlobal),
            (
                loader,
                load,
                load.replace("NAME, BASE = nil, nil", ""),
                UndefinedGlobal,
            ),
        ] {
            let expected = Some(NumberOrString::String(code.get_name().to_string()));
            let reports = |ws: &VirtualWorkspace| {
                ws.analysis
                    .diagnose_file(caller, CancellationToken::new())
                    .unwrap_or_default()
                    .iter()
                    .any(|d| d.code == expected)
            };
            assert!(!reports(&ws));
            let uri = ws.virtual_url_generator.new_uri(file);
            for (text, missing) in [(edited, true), (original.to_owned(), false)] {
                let (_, affected) = ws.analysis.update_file_by_uri(&uri, Some(text)).unwrap();
                assert!(affected.contains(&caller), "{file}: {affected:?}");
                assert_eq!(reports(&ws), missing, "{file}: {code:?}");
                let evaluated = ws.analysis.compilation.last_evaluated_files();
                assert!(!evaluated.contains(&unrelated), "{file}: {evaluated:?}");
            }
        }
    }

    #[test]
    fn test_file_scoped_class_loader_uses_lexical_getters_and_keeps_unchanged_targets_local() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/myaddon/sh_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New() return _G["META"] end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
            "#,
        );

        let real = ws.def_file(
            "lua/myaddon/meta/real.lua",
            r#"
            NAME = "ScopedReal"
            local Obj = exmeta.New()
            function Obj:OnlyOnReal() return 3 end
            do
                local exmeta = { New = function() return {} end }
                local Obj = exmeta.New()
                function Obj:OnlyOnShadow() return "shadow" end
                out_shadow = Obj:OnlyOnShadow()
                Obj:OnlyOnReal()
            end
            out_real = Obj:OnlyOnReal()
            Obj:OnlyOnShadow()
            "#,
        );
        let sibling = ws.def_file(
            "lua/myaddon/meta/sibling.lua",
            r#"
            NAME = "ScopedSibling"
            ---@type ScopedSibling
            local Obj = exmeta.New()
            function Obj:OnlyOnSibling() return "sibling" end
            ---@param template? ScopedSibling
            function Obj:UseTemplate(template)
                return template and template:OnlyOnSibling()
            end
            out_sibling = Obj:OnlyOnSibling()

            ---@type ScopedSibling
            local instance = {}
            function instance:OnlyOnInstance() return "instance" end

            ---@type ScopedReal
            local wrong = exmeta.New()
            function wrong:WrongDeclaredType() return false end

            ---@type ScopedSibling
            local reassigned = exmeta.New()
            reassigned = {}
            function reassigned:WrongReassigned() return false end

            local function deferred()
                local late = exmeta.New()
                function late:NotAtLoadTime() return false end
                function META:SlotNotAtLoadTime() return false end
            end
            "#,
        );
        let unrelated = ws.def_file("lua/autorun/sh_orthogonal.lua", "orthogonal = 'safe'");
        let source = "lua/autorun/sh_init.lua";
        let calls = r#"
            include("myaddon/sh_loader.lua")
            exmeta.LoadFile("myaddon/meta/real.lua")
            exmeta.LoadFile("myaddon/meta/sibling.lua")
            "#;
        let caller = ws.def_file(source, calls);
        let uri = ws.virtual_url_generator.new_uri(source);
        let errors = |ws: &VirtualWorkspace| {
            ws.analysis
                .diagnose_file(real, CancellationToken::new())
                .unwrap_or_default()
                .into_iter()
                .filter(|d| {
                    d.code
                        == Some(NumberOrString::String(
                            DiagnosticCode::UndefinedMethod.get_name().to_string(),
                        ))
                })
                .map(|d| d.message)
                .collect::<Vec<_>>()
        };
        let baseline = errors(&ws);
        assert_eq!(
            baseline.len(),
            2,
            "only cross-scope calls should fail: {baseline:?}"
        );
        assert!(baseline.iter().any(|d| d.contains("OnlyOnReal")));
        assert!(baseline.iter().any(|d| d.contains("OnlyOnShadow")));
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("ScopedSibling"));
        let members = ws
            .get_db_mut()
            .get_member_index()
            .get_members(&owner)
            .unwrap();
        let has = |key| {
            members.iter().any(|member| {
                member.get_key() == &LuaMemberKey::name(key) && member.get_file_id() == sibling
            })
        };
        assert!(
            has("OnlyOnSibling"),
            "typed getter must author actual nominal members"
        );
        assert!(has("UseTemplate"));
        assert!(
            !has("OnlyOnInstance"),
            "a normal annotated instance cannot author class members"
        );
        assert!(!has("WrongDeclaredType"));
        assert!(!has("WrongReassigned"));
        assert!(!has("NotAtLoadTime"));
        assert!(!has("SlotNotAtLoadTime"));

        let assert_local = |ws: &VirtualWorkspace, stage: &str| {
            let evaluated = ws.analysis.compilation.last_evaluated_files();
            assert!(
                !evaluated.contains(&real),
                "{stage}: unchanged target was re-evaluated: {evaluated:?}"
            );
            assert!(
                !evaluated.contains(&unrelated),
                "{stage}: unrelated file was re-evaluated: {evaluated:?}"
            );
            assert!(
                evaluated.iter().all(|file| *file == caller),
                "{stage}: {evaluated:?}"
            );
            assert!(
                !evaluated.contains(&sibling),
                "{stage}: unchanged second loaded target was re-evaluated: {evaluated:?}"
            );
            assert_eq!(errors(ws), baseline, "{stage}");
        };
        // The public same-text update short-circuits before reanalysis; the
        // last reanalysis's trace is not evidence about this request.
        let (same_file, affected) = ws
            .analysis
            .update_file_by_uri(&uri, Some(calls.to_string()))
            .unwrap();
        assert_eq!(same_file, caller);
        assert!(affected.is_empty());
        assert_eq!(errors(&ws), baseline);

        // As in determinism's noop stage, force an identical source reindex.
        // This must not evaluate any unchanged target or sibling.
        ws.analysis.reindex_files(vec![caller]);
        assert_local(&ws, "forced-noop");

        for (stage, text) in [
            (
                "shift",
                format!("-- Move the loader calls without changing their meaning.\n{calls}"),
            ),
            ("revert", calls.to_string()),
        ] {
            ws.analysis.update_file_by_uri(&uri, Some(text)).unwrap();
            assert_local(&ws, stage);
        }

        let real_uri = ws
            .virtual_url_generator
            .new_uri("lua/myaddon/meta/real.lua");
        let original = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_content(&real)
            .expect("loaded target source")
            .clone();
        let changed = original.replace("return 3 end", "return 4 end");
        assert_ne!(changed, original);
        ws.analysis
            .update_file_by_uri(&real_uri, Some(changed))
            .expect("edit first target");
        assert!(
            !ws.analysis
                .compilation
                .last_evaluated_files()
                .contains(&sibling),
            "editing one loaded file must not evaluate a separate loaded sibling"
        );
        assert_eq!(humanized_expr(&mut ws, "out_sibling"), "\"sibling\"");

        // The loader text stays unchanged while the target is actually removed
        // and opened again. The new target id must receive the published plan.
        let removed = ws
            .analysis
            .remove_file_by_uri(&real_uri)
            .0
            .expect("delete target");
        assert_eq!(removed, real);
        let (restored, _) = ws
            .analysis
            .update_file_by_uri(&real_uri, Some(original))
            .expect("recreate target without editing loader");
        assert_ne!(restored, removed, "this must exercise new-id relinking");
        assert_eq!(humanized_expr(&mut ws, "out_real"), "3");
        assert_eq!(humanized_expr(&mut ws, "out_sibling"), "\"sibling\"");
    }

    #[test]
    fn test_file_scoped_loader_observes_source_roles_realms_and_explicit_casts() {
        let helper = r#"
            exmeta = {}
            function exmeta.New() return _G["META"] end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
        "#;
        let target = r#"
            NAME = "RealmScopedLoader"
            local Object = exmeta.New()
            local ExplicitCast = exmeta.New() --[[@as string]]
            function Object:Read() return "loader member" end
        "#;
        let caller = r#"
            include("myaddon/sh_loader.lua")
            function LoadServerClasses()
                exmeta.LoadFile("myaddon/meta/sv_owner.lua")
                exmeta.LoadFile("myaddon/meta/sh_maybe.lua")
            end
            if SERVER then LoadServerClasses() end
            exmeta.LoadFile("myaddon/meta/sh_wrongslot.lua", "WRONG")
        "#;
        let shared = r#"
            NAME = "SharedScopedLoader"
            local Explicit = exmeta.New() --[[@as number]]
        "#;
        let wrong_slot = r#"
            NAME = "WrongSlotScopedLoader"
            local Object = exmeta.New()
        "#;
        let ws_with_files = |reverse| {
            let mut ws = VirtualWorkspace::new_with_init_std_lib();
            let mut config = Emmyrc::default();
            config.gmod.enabled = true;
            ws.update_emmyrc(config);
            ws.def_gmod_call_arg_builtins();
            let mut files = vec![
                ("lua/myaddon/meta/sv_owner.lua", target),
                ("lua/myaddon/meta/sh_maybe.lua", shared),
                ("lua/myaddon/meta/sh_wrongslot.lua", wrong_slot),
                ("lua/autorun/sh_init.lua", caller),
                ("lua/myaddon/sh_loader.lua", helper),
            ];
            if reverse {
                files.reverse();
            }
            ws.def_files(files);
            ws
        };
        for reverse in [false, true] {
            let mut ws = ws_with_files(reverse);
            let file = |ws: &VirtualWorkspace, name: &str| {
                ws.analysis
                    .get_file_id(&ws.virtual_url_generator.new_uri(name))
                    .unwrap()
            };
            let loader_file = file(&ws, "lua/myaddon/meta/sv_owner.lua");
            let shared_file = file(&ws, "lua/myaddon/meta/sh_maybe.lua");
            let wrong_slot_file = file(&ws, "lua/myaddon/meta/sh_wrongslot.lua");
            let loader_id = LuaTypeDeclId::global("RealmScopedLoader");
            let shared_id = LuaTypeDeclId::global("SharedScopedLoader");
            let wrong_slot_id = LuaTypeDeclId::global("WrongSlotScopedLoader");
            assert_eq!(
                ws.local_ty(loader_file, "Object"),
                LuaType::Def(loader_id.clone())
            );
            assert_eq!(ws.local_ty(loader_file, "ExplicitCast"), LuaType::String);

            let class_exists = |ws: &VirtualWorkspace, id: &LuaTypeDeclId| {
                ws.analysis
                    .compilation
                    .get_db()
                    .get_type_index()
                    .get_type_decl(id)
                    .is_some()
            };
            assert!(class_exists(&ws, &loader_id));
            assert!(
                !class_exists(&ws, &shared_id),
                "server-only source must not assert common shared binding"
            );
            assert!(
                !class_exists(&ws, &wrong_slot_id),
                "different literal slot must not be treated as default"
            );

            let path = "lua/autorun/sh_init.lua";
            let uri = ws.virtual_url_generator.new_uri(path);
            let change = format!(
                "{caller}\nif CLIENT then hook.Add(\"Initialize\", \"loader-fixture\", LoadServerClasses) end"
            );
            ws.analysis.update_file_by_uri(&uri, Some(change)).unwrap();
            assert!(
                class_exists(&ws, &shared_id),
                "matching server and client plans combine"
            );
            assert_eq!(ws.local_ty(shared_file, "Explicit"), LuaType::Number);
            assert_eq!(
                ws.local_ty(loader_file, "Object"),
                LuaType::Def(loader_id.clone())
            );
            assert_ne!(
                ws.local_ty(wrong_slot_file, "Object"),
                LuaType::Def(wrong_slot_id.clone())
            );

            ws.analysis
                .update_file_by_uri(&uri, Some(caller.to_string()))
                .unwrap();
            assert!(
                !class_exists(&ws, &shared_id),
                "realm rollback must withdraw derived class"
            );
        }
    }

    #[test]
    fn test_early_method_owner_uses_receiver_reassignment_after_edit() {
        let mut ws = VirtualWorkspace::new();
        let file = "lua/early_rebound_prototype.lua";
        let original = r#"
            ---@class EarlyReboundPrototype
            local receiver = {}
            function receiver:BeforeWrite() return 1 end
            function receiver:LaterMethod() return 2 end
        "#;
        let changed = original.replace(
            "            function receiver:LaterMethod()",
            "            receiver = {}\n            function receiver:LaterMethod()",
        );
        assert_ne!(changed, original);
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("EarlyReboundPrototype"));
        let has = |ws: &mut VirtualWorkspace, name| {
            ws.get_db_mut()
                .get_member_index()
                .get_members(&owner)
                .is_some_and(|members| {
                    members
                        .iter()
                        .any(|member| member.get_key() == &LuaMemberKey::name(name))
                })
        };
        let file_id = ws.def_file(file, original);
        assert!(has(&mut ws, "BeforeWrite"));
        assert!(has(&mut ws, "LaterMethod"));
        assert_eq!(ws.def_file(file, &changed), file_id);
        assert!(has(&mut ws, "BeforeWrite"));
        assert!(!has(&mut ws, "LaterMethod"));
        assert_eq!(ws.def_file(file, original), file_id);
        assert!(has(&mut ws, "BeforeWrite"));
        assert!(has(&mut ws, "LaterMethod"));
    }

    #[test]
    fn test_phase2_file_scoped_class_loader_preserves_authored_prototype_name() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/myaddon/sh_alias_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New() return _G["META"] end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
            "#,
        );
        ws.def_file(
            "lua/myaddon/meta/authored.lua",
            r#"
            NAME = "_RegistryAlias"
            ---@class AuthoredPrototype
            local proto = exmeta.New()
            function proto.New() return "runtime prototype" end
            "#,
        );
        ws.def_file(
            "lua/myaddon/meta/conflict.lua",
            r#"
            NAME = "AlreadyDeclaredRegistryName"
            ---@class UnrelatedSourcePrototype
            local proto = exmeta.New()
            function proto.New() return false end
            "#,
        );
        let runtime_base_file = ws.def_file(
            "lua/myaddon/meta/runtime_base.lua",
            r#"
            NAME = "_RuntimeBaseAlias"
            if SERVER then BASE = ChooseBaseAtRuntime() end
            ---@class RuntimeBaseAuthoredPrototype
            local proto = exmeta.New()
            function proto.New() return false end
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_alias_init.lua",
            r#"
            ---@class AlreadyDeclaredRegistryName
            ---@field OnlyRegistry string

            include("myaddon/sh_alias_loader.lua")
            exmeta.LoadFile("myaddon/meta/authored.lua")
            exmeta.LoadFile("myaddon/meta/conflict.lua")
            exmeta.LoadFile("myaddon/meta/runtime_base.lua")
            function AuthoredPrototype() return "distinct global function" end
            registry_alias_answer = _RegistryAlias.New()
            same_spelling_function = AuthoredPrototype()
            "#,
        );
        assert_eq!(
            humanized_expr(&mut ws, "registry_alias_answer"),
            "\"runtime prototype\""
        );
        assert_eq!(
            humanized_expr(&mut ws, "same_spelling_function"),
            "\"distinct global function\""
        );
        assert_eq!(
            ws.get_db_mut()
                .get_gmod_infer_index()
                .loader_binding_for_slot(runtime_base_file, "META", 0.into()),
            Some(&LuaTypeDeclId::global("_RuntimeBaseAlias")),
        );
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("AlreadyDeclaredRegistryName"));
        let index = ws.get_db_mut().get_member_index();
        assert!(
            !index
                .get_members(&owner)
                .unwrap()
                .iter()
                .any(|m| m.get_key() == &LuaMemberKey::name("New"))
        );
    }

    #[test]
    fn test_phase2_file_scoped_class_loader_name_variable_keeps_its_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        let loader_file = ws.def_file(
            "lua/myaddon/sh_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New()
                return _G["META"]
            end
            ---@param name string
            function UseName(name)
                out_name = name
            end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
                UseName(NAME)
            end
            "#,
        );
        ws.def_file(
            "lua/myaddon/meta/probe.lua",
            r#"
            NAME = "ProbeA"
            local M = exmeta.New()
            function M:GetValue()
                return 1
            end
            "#,
        );
        let reader_file = ws.def_file(
            "lua/myaddon/other.lua",
            r#"
            ---@type string
            local as_string = NAME
            ---@type number
            local as_number = NAME
            out_len = #as_string
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("myaddon/sh_loader.lua")
            exmeta.LoadFile("myaddon/meta/probe.lua")
            out_global = ProbeA:GetValue()
            "#,
        );

        let type_mismatch = Some(lsp_types::NumberOrString::String(
            DiagnosticCode::ParamTypeMismatch.get_name().to_string(),
        ));
        let assign_mismatch = Some(lsp_types::NumberOrString::String(
            DiagnosticCode::AssignTypeMismatch.get_name().to_string(),
        ));
        let loader_diagnostics = ws
            .analysis
            .diagnose_file(loader_file, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            !loader_diagnostics.iter().any(|d| d.code == type_mismatch),
            "the loader's `NAME` argument must keep its string type, got {loader_diagnostics:?}"
        );
        assert_eq!(humanized_expr(&mut ws, "out_name"), "string");
        assert_eq!(humanized_expr(&mut ws, "out_global"), "1");
        let reader_diagnostics = ws
            .analysis
            .diagnose_file(reader_file, CancellationToken::new())
            .unwrap_or_default();
        let mismatched = reader_diagnostics
            .iter()
            .filter(|d| d.code == assign_mismatch)
            .count();
        assert_eq!(
            mismatched, 1,
            "reading `NAME` as a number must still be reported, got {reader_diagnostics:?}"
        );
    }

    #[test]
    fn test_own_member_shadows_metatable_index() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local A = { a = 1, b = 2 }
            local obj = setmetatable({ a = "own" }, { __index = A })
            val_a = obj.a
            val_b = obj.b
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "val_a"), "\"own\"");
        assert_eq!(humanized_expr(&mut ws, "val_b"), "2");
    }

    #[test]
    fn test_nullable_own_member_reads_through_metatable_index() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = { name = "default" }
            ---@param maybe string?
            local function make(maybe)
                local obj = setmetatable({ name = maybe }, { __index = Proto })
                return obj.name, obj["name"]
            end
            dot_read, bracket_read = make(nil)
            "#,
        );
        assert_eq!(ws.expr_ty("dot_read"), ws.ty("string"));
        assert_eq!(ws.expr_ty("bracket_read"), ws.ty("string"));
    }

    #[test]
    fn test_exact_nullable_metatable_own_and_fallback_value_arms() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@param direct_own number?
            ---@param direct_fallback string?
            function InspectDirect(direct_own, direct_fallback)
                local proto = { onlyDirect = direct_fallback }
                local object = setmetatable({ onlyDirect = direct_own }, { __index = proto })
                DirectResult = object.onlyDirect
                DirectBracket = object["onlyDirect"]
            end

            ---@param statement_own number?
            ---@param statement_fallback string?
            function InspectStatement(statement_own, statement_fallback)
                local proto = { onlyStatement = statement_fallback }
                local object = { onlyStatement = statement_own }
                setmetatable(object, { __index = proto })
                StatementResult = object.onlyStatement
                StatementBracket = object["onlyStatement"]
            end

            ---@param all_nil_fallback string?
            function InspectNil(all_nil_fallback)
                local proto = { whenAbsent = all_nil_fallback }
                local object = setmetatable({ whenAbsent = nil }, { __index = proto })
                UnconditionallyAbsent = object.whenAbsent
            end

            function InspectOwn()
                local proto = { ownWins = "other value" }
                local object = setmetatable({ ownWins = 99 }, { __index = proto })
                OwnMustWin = object.ownWins
            end

            ---@param own_without number?
            function InspectNoFallback(own_without)
                local object = setmetatable({ noTable = own_without }, {})
                OwnEvenWithout = object.noTable
            end

            ---@param shared_fallback string?
            ---@param isolated_own number?
            function InspectUnrelated(shared_fallback, isolated_own)
                local prototype = { shareCase = shared_fallback }
                local target = setmetatable({ shareCase = isolated_own }, { __index = prototype })
                local unrelated = setmetatable({}, { __index = prototype })
                InstanceOwnOut = target.shareCase
                PrototypeUnchanged = prototype.shareCase
                SiblingUnchanged = unrelated.shareCase
                MissingIsMissing = target.notAFieldAtAll
            end
            "#,
        );
        fn arms(ty: &LuaType) -> u8 {
            match ty {
                LuaType::Nil => 1,
                LuaType::Number => 2,
                LuaType::String => 4,
                LuaType::Union(u) => u.types().fold(0, |set, arm| set | arms(arm)),
                other => panic!("unexpected mixed metatable value arm: {other:?}"),
            }
        }
        // A type read through either spelling, and when bound either way,
        // observes both valid values and the real nil possibility.
        for expr in [
            "DirectResult",
            "DirectBracket",
            "StatementResult",
            "StatementBracket",
            "InstanceOwnOut",
        ] {
            assert_eq!(arms(&ws.expr_ty(expr)), 7, "both arms and nil: {expr}");
        }
        assert_eq!(arms(&ws.expr_ty("UnconditionallyAbsent")), 5);
        assert_eq!(ws.expr_ty("OwnMustWin"), LuaType::IntegerConst(99));
        assert_eq!(arms(&ws.expr_ty("OwnEvenWithout")), 3);
        assert_eq!(arms(&ws.expr_ty("PrototypeUnchanged")), 5);
        assert_eq!(arms(&ws.expr_ty("SiblingUnchanged")), 5);
        assert_eq!(ws.expr_ty("MissingIsMissing"), LuaType::Nil);
    }

    #[test]
    fn test_find_members_on_table_const_follows_statement_setmetatable() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = {}
            function Proto:Greet() return "hi" end

            local obj = { own = true }
            setmetatable(obj, { __index = Proto })
            result = obj
            "#,
        );
        let obj_ty = ws.expr_ty("result");
        let members = crate::semantic::find_members(ws.analysis.compilation.get_db(), &obj_ty)
            .expect("members");
        assert!(
            members
                .iter()
                .any(|m| m.key == crate::LuaMemberKey::name("Greet")),
            "expected Greet from __index in TableConst members: {members:?}"
        );
    }

    #[test]
    fn test_find_members_statement_setmetatable_definition_and_no_leak() {
        let mut ws = VirtualWorkspace::new();
        let code = r#"
            local Proto = {}
            function Proto:Greet() return "hi" end

            local obj = { own = true }
            setmetatable(obj, { __index = Proto })
            result = obj
            unrelated = {}
            "#;
        ws.def(code);
        let obj_ty = ws.expr_ty("result");
        let greet_member = crate::semantic::find_members(ws.analysis.compilation.get_db(), &obj_ty)
            .expect("members")
            .into_iter()
            .find(|m| m.key == crate::LuaMemberKey::name("Greet"))
            .expect("Greet listed through the statement-bound metatable");
        let greet_offset = code.find("Greet").expect("Greet in source");
        let owner_id = greet_member
            .property_owner_id
            .expect("Greet carries its declaring member id");
        let crate::LuaSemanticDeclId::Member(member_id) = owner_id else {
            panic!("expected a member owner id, got {owner_id:?}");
        };
        let member_range = member_id.get_syntax_id().get_range();
        assert!(
            member_range.start() <= rowan::TextSize::from(greet_offset as u32)
                && rowan::TextSize::from(greet_offset as u32) <= member_range.end(),
            "definition must point at the declaring Greet member, got {member_id:?}"
        );

        let unrelated_ty = ws.expr_ty("unrelated");
        let unrelated_members =
            crate::semantic::find_members(ws.analysis.compilation.get_db(), &unrelated_ty)
                .expect("members");
        assert!(
            !unrelated_members
                .iter()
                .any(|m| m.key == crate::LuaMemberKey::name("Greet")),
            "an unrelated table must not list Greet: {unrelated_members:?}"
        );
    }

    #[test]
    fn test_statement_setmetatable_deleted_member_leaves_value_listing_and_diagnostics() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/statement_index_lifecycle.lua");
        let with_greet = r#"
            local Proto = {}
            function Proto:Greet() return "hi" end
            local obj = { own = true }
            setmetatable(obj, { __index = Proto })
            greet_value = obj.Greet
            result = obj
            obj:Greet()
            "#;
        let without_greet = r#"
            local Proto = {}
            local obj = { own = true }
            setmetatable(obj, { __index = Proto })
            greet_value = obj.Greet
            result = obj
            obj:Greet()
            "#;
        let undefined_method_code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let has_undefined_method = |ws: &VirtualWorkspace, file_id| {
            ws.analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default()
                .iter()
                .any(|diag| diag.code == undefined_method_code)
        };
        let lists_greet = |ws: &mut VirtualWorkspace| {
            let obj_ty = ws.expr_ty("result");
            crate::semantic::find_members(ws.analysis.compilation.get_db(), &obj_ty)
                .expect("members")
                .iter()
                .any(|m| m.key == crate::LuaMemberKey::name("Greet"))
        };

        let file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(with_greet.to_string()))
            .map(|(id, _)| id)
            .expect("lifecycle file must be created");
        assert!(lists_greet(&mut ws));
        assert!(is_function_type(&ws.expr_ty("greet_value")));
        assert!(!has_undefined_method(&ws, file_id));

        let file_id = ws
            .analysis
            .update_file_by_uri(&uri, Some(without_greet.to_string()))
            .map(|(id, _)| id)
            .expect("lifecycle file must be updated");
        assert!(
            !lists_greet(&mut ws),
            "deleted member must leave the listing"
        );
        assert!(
            !is_function_type(&ws.expr_ty("greet_value")),
            "deleted member must leave the value read, got {}",
            humanized_expr(&mut ws, "greet_value")
        );
        assert!(
            has_undefined_method(&ws, file_id),
            "deleted member must reappear as an undefined-method diagnostic"
        );
    }

    #[test]
    fn test_phase2_declared_class_stays_closed_with_index_fn() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedField,
            r#"
            ---@class ClosedWithIndexFn
            ---@field known integer
            local C = {}
            function C:__index(key)
                return 1
            end
            ---@type ClosedWithIndexFn
            local x
            local _ = x.missing_field
            "#,
        ));
    }

    #[test]
    fn test_phase2_indexed_constructor_and_subclass_isolation() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Base = {}
            Base.__index = Base
            function Base:new()
                return setmetatable({}, self)
            end
            function Base:create()
                return self:new()
            end
            function Base:from_base()
                return 1
            end

            local Sub = setmetatable({}, Base)
            Sub.__index = Sub
            function Sub:from_sub()
                return "sub"
            end

            local b = Base:new()
            local s = Sub:create()
            base_ok = b:from_base()
            sub_base = s:from_base()
            sub_own = s:from_sub()
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "base_ok"), "1");
        assert_eq!(humanized_expr(&mut ws, "sub_base"), "1");
        assert_eq!(humanized_expr(&mut ws, "sub_own"), "\"sub\"");
        assert!(!ws.check_code_for(
            DiagnosticCode::UndefinedMethod,
            r#"
            local Base = {}
            Base.__index = Base
            function Base:new() return setmetatable({}, self) end
            local Sub = setmetatable({}, Base)
            Sub.__index = Sub
            function Sub:only_sub() end
            Base:new():only_sub()
            "#,
        ));
    }

    #[test]
    fn test_made_instance_writes_do_not_leak_to_siblings() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            ---@class SiblingBase
            local Base = {}
            Base.__index = Base
            function Base:new(label)
                return setmetatable({ label = label }, self)
            end

            local first = Base:new("a")
            local second = Base:new("b")
            first.extra = "one"
            first_seen = first.extra
            second_seen = second.extra
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "first_seen"), "\"one\"");
        assert_ne!(
            humanized_expr(&mut ws, "second_seen"),
            "\"one\"",
            "a write on one made instance must not appear on its sibling"
        );
    }

    #[test]
    fn test_subclass_made_write_does_not_mutate_parent_member() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Base = { tag = "base" }
            Base.__index = Base
            function Base:new()
                return setmetatable({}, self)
            end

            local Sub = setmetatable({}, Base)
            Sub.__index = Sub

            local sub_inst = Sub:new()
            sub_inst.tag = 123
            sub_seen = sub_inst.tag
            base_seen = Base.tag
            local base_inst = Base:new()
            base_inst_seen = base_inst.tag
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "sub_seen"), "123");
        assert_eq!(humanized_expr(&mut ws, "base_seen"), "\"base\"");
        assert_eq!(
            humanized_expr(&mut ws, "base_inst_seen"),
            "\"base\"",
            "a subclass instance write must not rewrite the parent's member"
        );
    }

    #[test]
    fn test_shared_prototype_redefinition_is_seen_through_instances() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = { tag = "v1" }
            Proto.__index = Proto
            function Proto:new()
                return setmetatable({}, self)
            end

            local inst = Proto:new()
            before = inst.tag
            Proto.tag = "v2"
            after = inst.tag
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "before"), "\"v1\"");
        assert_eq!(
            humanized_expr(&mut ws, "after"),
            "\"v2\"",
            "a deliberately shared prototype stays shared: redefining its member shows through instances"
        );
    }

    #[test]
    fn test_made_instance_listing_excludes_sibling_writes() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            ---@class ListingBase
            local Base = {}
            Base.__index = Base
            function Base:new(label)
                return setmetatable({ label = label }, self)
            end
            function Base:greet() return "hi" end

            local first = Base:new("a")
            local second = Base:new("b")
            first.extra = "one"
            "#,
        );
        let keys_of = |ws: &VirtualWorkspace, name: &str| {
            let ty = ws.local_ty(file_id, name);
            crate::semantic::find_members(ws.analysis.compilation.get_db(), &ty)
                .expect("members")
                .iter()
                .map(|m| format!("{:?}", m.key))
                .collect::<Vec<_>>()
        };
        let first_keys = keys_of(&ws, "first");
        let second_keys = keys_of(&ws, "second");
        assert!(
            first_keys.iter().any(|k| k.contains("extra")),
            "the made instance lists its own write: {first_keys:?}"
        );
        assert!(
            first_keys.iter().any(|k| k.contains("label")),
            "the made instance lists its constructor fields: {first_keys:?}"
        );
        assert!(
            first_keys.iter().any(|k| k.contains("greet")),
            "the made instance lists through its class: {first_keys:?}"
        );
        assert!(
            !second_keys.iter().any(|k| k.contains("extra")),
            "a sibling's write must not list on this instance: {second_keys:?}"
        );
        assert!(
            second_keys.iter().any(|k| k.contains("greet")),
            "the sibling still lists through its class: {second_keys:?}"
        );
    }

    #[test]
    fn test_phase2_constructor_field_params_indexed() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {}
            Box.__index = Box
            function Box:new(label, count)
                return setmetatable({ label = label, count = count }, self)
            end

            local item = Box:new("alpha", 42)
            out_label = item.label
            out_count = item.count
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_label"), "\"alpha\"");
        assert_eq!(humanized_expr(&mut ws, "out_count"), "42");
    }

    #[test]
    fn test_constructor_field_params_flow_through_delegated_wrapper() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {}
            Box.__index = Box
            function Box:new(label)
                return setmetatable({ label = label }, self)
            end
            function Box:make(label)
                return self:new(label)
            end

            local item = Box:make("wrapped")
            out_label = item.label
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_label"), "\"wrapped\"");
    }

    #[test]
    fn test_constructor_field_params_do_not_union_across_calls() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {}
            Box.__index = Box
            function Box:new(value)
                return setmetatable({ value = value }, self)
            end

            local text_item = Box:new("text")
            local num_item = Box:new(42)
            text_value = text_item.value
            num_value = num_item.value
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "text_value"), "\"text\"");
        assert_eq!(humanized_expr(&mut ws, "num_value"), "42");
    }

    #[test]
    fn test_constructor_field_params_unknown_caller_stays_conservative() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {}
            Box.__index = Box
            function Box:new(label)
                return setmetatable({ label = label }, self)
            end

            local function make(label)
                return Box:new(label)
            end
            local known = Box:new("known")
            local unknown_item = make(some_external_value)
            known_label = known.label
            unknown_label = unknown_item.label
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "known_label"), "\"known\"");
        assert_ne!(
            humanized_expr(&mut ws, "unknown_label"),
            "\"known\"",
            "an unknown caller argument must not inherit another call's field type"
        );
    }

    #[test]
    fn test_constructor_field_params_follow_caller_edit_and_revert() {
        let mut ws = VirtualWorkspace::new();
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/field_params_lifecycle.lua");
        let before = r#"
            local Box = {}
            Box.__index = Box
            function Box:new(label)
                return setmetatable({ label = label }, self)
            end
            local item = Box:new("alpha")
            out_label = item.label
            "#;
        let after = before.replace("\"alpha\"", "\"beta\"");
        ws.analysis
            .update_file_by_uri(&uri, Some(before.to_string()))
            .expect("lifecycle file must be created");
        assert_eq!(humanized_expr(&mut ws, "out_label"), "\"alpha\"");
        ws.analysis
            .update_file_by_uri(&uri, Some(after.to_string()))
            .expect("lifecycle file must be updated");
        assert_eq!(humanized_expr(&mut ws, "out_label"), "\"beta\"");
        ws.analysis
            .update_file_by_uri(&uri, Some(before.to_string()))
            .expect("lifecycle file must revert");
        assert_eq!(humanized_expr(&mut ws, "out_label"), "\"alpha\"");
    }

    #[test]
    fn test_phase2_index_function_summary_delegation_and_parent_walk() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Grand = { gp = "grand" }
            local Parent = { Parent = Grand, p = 10 }
            local Child = { Parent = Parent }
            setmetatable(Child, {
                __index = function(self, key)
                    local meta = self.Parent
                    while meta do
                        local v = rawget(meta, key)
                        if v ~= nil then return v end
                        meta = rawget(meta, "Parent")
                    end
                end
            })
            out_p = Child.p
            out_gp = Child.gp

            local Extra = { a = "hi" }
            local WithFallback = setmetatable({}, {
                __index = function(t, k)
                    if k == "special" then return 99 end
                    return Extra[k]
                end
            })
            out_a = WithFallback.a
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out_p"), "integer");
        assert_eq!(humanized_expr(&mut ws, "out_gp"), "string");
        assert!(
            humanized_expr(&mut ws, "out_a").contains("string"),
            "expected string in WithFallback.a, got {}",
            humanized_expr(&mut ws, "out_a")
        );
    }

    #[test]
    fn test_index_function_parent_cycle_terminates_without_inventing_fields() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local A = { Parent = nil }
            A.Parent = A
            setmetatable(A, {
                __index = function(self, key)
                    local meta = self.Parent
                    while meta do
                        local v = rawget(meta, key)
                        if v ~= nil then return v end
                        meta = rawget(meta, "Parent")
                    end
                end
            })
            cyclic_read = A.missing_anywhere
            "#,
        );
        assert_ne!(
            humanized_expr(&mut ws, "cyclic_read"),
            "integer",
            "a cyclic parent walk must terminate without inventing a field type"
        );
    }

    #[test]
    fn test_index_function_unknown_target_never_inherits() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Extra = { a = "hi" }
            local function opaque_index(t, k)
                return some_unknown_lookup(k)
            end
            local obj = setmetatable({}, { __index = opaque_index })
            val_a = obj.a
            "#,
        );
        assert!(
            !humanized_expr(&mut ws, "val_a").contains("\"hi\""),
            "an unknown __index function must not inherit Extra's fields, got {}",
            humanized_expr(&mut ws, "val_a")
        );
    }

    /// Counts distinct paths through a type, shared subtrees counted once.
    /// `budget` guards the walk itself: an exhausted budget means the type is
    /// too big to count, which is the failure this detects.
    fn count_paths(typ: &LuaType, seen: &mut Vec<usize>, budget: &mut u64) -> u64 {
        if *budget == 0 {
            return 0;
        }
        *budget -= 1;
        match typ {
            LuaType::Instance(instance) => {
                let ptr = std::sync::Arc::as_ptr(instance) as *const _ as usize;
                if seen.contains(&ptr) {
                    return 1;
                }
                seen.push(ptr);
                1 + count_paths(instance.get_base(), seen, budget)
            }
            LuaType::Union(union) => {
                let ptr = std::sync::Arc::as_ptr(union) as *const _ as usize;
                if seen.contains(&ptr) {
                    return 1;
                }
                seen.push(ptr);
                1 + union
                    .types()
                    .map(|arm| count_paths(arm, seen, budget))
                    .sum::<u64>()
            }
            _ => 1,
        }
    }

    fn ladder_source(layers: usize, own_members: bool) -> String {
        let own = |level: usize| {
            if own_members {
                format!(" own{level} = {level}")
            } else {
                String::new()
            }
        };
        let mut source = String::from(
            "local fallback0 = {}\nsetmetatable(fallback0, { __index = { foo = \"yes\" } })\n",
        );
        for level in 1..=layers {
            source.push_str(&format!(
                "local left{level}, right{level} = {{{}}}, {{{}}}\n",
                own(level),
                own(level)
            ));
            source.push_str(&format!(
                "setmetatable(left{level}, {{ __index = fallback{} }})\n",
                level - 1
            ));
            source.push_str(&format!(
                "setmetatable(right{level}, {{ __index = fallback{} }})\n",
                level - 1
            ));
            source.push_str(&format!(
                "local fallback{level} = math.random() > 0.5 and left{level} or right{level}\n"
            ));
        }
        source.push_str(&format!(
            "local value = {{{}}}\nsetmetatable(value, {{ __index = fallback{layers} }})\nprobe = value.foo\nownprobe = value.own0\n",
            own(0)
        ));
        source
    }

    fn count_probe_paths(ws: &mut VirtualWorkspace, file_id: crate::FileId, name: &str) -> u64 {
        let probe_ty = ws.local_ty(file_id, name);
        let mut budget = 1_000_000u64;
        let paths = count_paths(&probe_ty, &mut Vec::new(), &mut budget);
        assert!(budget > 0, "type of {name} exhausted the path-count budget");
        paths
    }

    /// The type a statement-bound ladder produces must stay linear in layers:
    /// counting distinct paths through it (shared subtrees counted once) must
    /// not explode even though table-walk counts stay bounded.
    #[test]
    fn test_statement_ladder_type_size_stays_linear() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(&ladder_source(24, false));
        assert_eq!(humanized_expr(&mut ws, "probe"), "\"yes\"");
        let paths = count_probe_paths(&mut ws, file_id, "value");
        assert!(
            paths < 10_000,
            "statement ladder type paths must stay linear, got {paths}"
        );
        // Growth, not an absolute: doubling the layers must not multiply the
        // path count beyond a small factor.
        let paths12 = count_probe_paths(&mut ws, file_id, "left12");
        let paths24 = count_probe_paths(&mut ws, file_id, "left24");
        assert!(
            paths24 <= 3 * paths12.max(1),
            "path count must not scale super-linearly: 12 layers {paths12}, 24 layers {paths24}"
        );
    }

    /// The same ladder with an own member on every level keeps the deep
    /// wrapper at each level; its type must stay linear too.
    #[test]
    fn test_own_member_statement_ladder_type_size_stays_linear() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(&ladder_source(24, true));
        assert_eq!(humanized_expr(&mut ws, "probe"), "\"yes\"");
        // Own members survive the deep wrapper, inherited members resolve.
        assert_eq!(humanized_expr(&mut ws, "ownprobe"), "0");
        let paths12 = count_probe_paths(&mut ws, file_id, "left12");
        let paths24 = count_probe_paths(&mut ws, file_id, "left24");
        assert!(
            paths24 <= 3 * paths12.max(1),
            "own-member ladder path count must not scale super-linearly: 12 layers {paths12}, 24 layers {paths24}"
        );
        let paths = count_probe_paths(&mut ws, file_id, "value");
        assert!(
            paths < 10_000,
            "own-member ladder paths must stay linear, got {paths}"
        );
    }

    #[test]
    fn a_class_lists_each_inherited_method_once_however_deep_its_parents_go() {
        let mut source = "local Class0 = {}\nfunction Class0:Base() end\n".to_string();
        for level in 1..=12 {
            source.push_str(&format!(
                "local Class{level} = setmetatable({{}}, {{ __index = Class{} }})\nfunction Class{level}:Own{level}() end\n",
                level - 1
            ));
        }
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(&source);
        let class = ws.local_ty(file_id, "Class12");
        let members = crate::semantic::find_members(ws.analysis.compilation.get_db(), &class)
            .expect("members");
        let base = LuaMemberKey::name("Base");
        let listed = members.iter().filter(|member| member.key == base).count();
        assert_eq!(listed, 1);
    }

    /// A statement-bound instance whose `__index` is itself an instance
    /// (deep) keeps its own members, but the metatable's own fields are
    /// metamethod sources — they must never answer member reads, with or
    /// without own members on the target, inline or named.
    #[test]
    fn test_deep_statement_instance_does_not_expose_metatable_fields() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedField);
        let file_id = ws.def(
            r#"
            local base = {}
            setmetatable(base, { __index = { foo = 1 } })
            local plain = {}
            setmetatable(plain, { __index = base, extra = 5 })
            local owned = { tag = 1 }
            setmetatable(owned, { __index = base, extra = 5 })
            local named_mt = { __index = base, extra = 5 }
            local named = { tag = 1 }
            setmetatable(named, named_mt)
            local a = plain.extra
            local b = owned.extra
            local c = named.extra
            local d = owned.foo
            local e = named.tag
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let undefined_extras: Vec<_> = diagnostics
            .iter()
            .filter(|diag| {
                diag.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedField.get_name().to_string(),
                    ))
            })
            .collect();
        assert_eq!(
            undefined_extras.len(),
            3,
            "metatable fields must not answer member reads in any form (plain/owned/named), got {diagnostics:?}"
        );
        assert!(
            undefined_extras
                .iter()
                .all(|diag| diag.message.contains("`extra`")),
            "only the metatable field reads may report, got {undefined_extras:?}"
        );
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "d")), "1");
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "e")), "1");
    }

    /// The self-referential class idiom (`mt.__index = mt`): the metatable's
    /// declared fields are reachable through `__index`, so they stay member
    /// answers — the metatable filter must not apply to it.
    #[test]
    fn test_self_referential_class_metatable_fields_stay_members() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Vec2C = {}
            Vec2C.__index = Vec2C
            Vec2C.x = 0
            Vec2C.y = 0
            local v = {}
            setmetatable(v, Vec2C)
            local px = v.x
            local py = v.y
            "#,
        );
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "px")), "0");
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "py")), "0");
    }

    #[test]
    fn test_constructor_instance_survives_escape_through_a_table() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/autorun/sh_industry.lua",
            r#"
            Industry = Industry or {}
            Industry.__index = Industry
            function Industry:new(name, materials)
                if not name or not materials then return false end
                local newIndustry = { name = name, materials = materials }
                setmetatable(newIndustry, Industry)
                return newIndustry
            end
            function Industry:Simulate() return 1 end
            setmetatable(Industry, { __call = Industry.new })
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/sh_plugin_probe.lua",
            r#"
            cityrp = cityrp or {}
            cityrp.deco = cityrp.deco or {}
            cityrp.deco.industry = {}
            local function add(name)
                cityrp.deco.industry[name] = Industry(name, {})
                timer_create(function()
                    cityrp.deco.industry[name]:Simulate()
                end)
            end
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().all(|diag| {
                diag.code
                    != Some(NumberOrString::String(
                        DiagnosticCode::UndefinedMethod.get_name().to_string(),
                    ))
            }),
            "a constructor instance filed through a table write keeps its methods: {diagnostics:?}"
        );
    }

    #[test]
    fn test_missing_method_through_table_write_still_reports() {
        let mut ws = VirtualWorkspace::new();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.def_file(
            "lua/autorun/sh_industry.lua",
            r#"
            Industry = Industry or {}
            Industry.__index = Industry
            function Industry:new(name, materials)
                if not name or not materials then return false end
                local newIndustry = { name = name, materials = materials }
                setmetatable(newIndustry, Industry)
                return newIndustry
            end
            setmetatable(Industry, { __call = Industry.new })
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/sh_plugin_probe.lua",
            r#"
            cityrp = cityrp or {}
            cityrp.deco = cityrp.deco or {}
            cityrp.deco.industry = {}
            local function add(name)
                cityrp.deco.industry[name] = Industry(name, {})
                timer_create(function()
                    cityrp.deco.industry[name]:Simulate()
                end)
            end
            "#,
        );
        let diagnostics = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            diagnostics.iter().any(|diag| {
                diag.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedMethod.get_name().to_string(),
                    ))
            }),
            "a genuinely missing method must still be reported: {diagnostics:?}"
        );
    }

    #[test]
    fn test_index_function_deep_paren_return_still_summarized() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Extra = { a = "hi" }
            local obj = setmetatable({}, {
                __index = function(t, k)
                    return ((((((((Extra[k]))))))))
                end
            })
            out_a = obj.a
            "#,
        );
        assert!(
            humanized_expr(&mut ws, "out_a").contains("string"),
            "a return nested deeper than the old summary cap must still resolve, got {}",
            humanized_expr(&mut ws, "out_a")
        );
    }

    #[test]
    fn test_index_function_parent_walk_beyond_sixteen_links() {
        let mut ws = VirtualWorkspace::new();
        let mut source = String::from("local P20 = { gp = \"deep\" }\n");
        for i in (1..20).rev() {
            source.push_str(&format!("local P{i} = {{ Parent = P{} }}\n", i + 1));
        }
        source.push_str(
            r#"
            local Child = { Parent = P1 }
            setmetatable(Child, {
                __index = function(self, key)
                    local meta = self.Parent
                    while meta do
                        local v = rawget(meta, key)
                        if v ~= nil then return v end
                        meta = rawget(meta, "Parent")
                    end
                end
            })
            out_gp = Child.gp
            "#,
        );
        ws.def(&source);
        assert_eq!(humanized_expr(&mut ws, "out_gp"), "string");
    }

    #[test]
    fn test_index_function_finite_summary_still_reports_missing_field() {
        // Value level: a key no summary source provides does not resolve
        // through the declared return type. (The checker still treats
        // __index-function tables as dynamic maps for field diagnostics —
        // intentional open semantics, unchanged.)
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Extra = { a = "hi" }
            local C = {}
            setmetatable(C, {
                __index = function(t, k)
                    return Extra[k]
                end
            })
            local known_read = C.a
            local missing_read = C.not_there_anywhere
            "#,
        );
        assert!(
            ws.humanize_type(ws.local_ty(file_id, "known_read"))
                .contains("string"),
            "a provided key resolves through the summary"
        );
        assert_ne!(
            ws.humanize_type(ws.local_ty(file_id, "missing_read")),
            "string",
            "a key no finite summary source provides must not resolve through the declared return"
        );
    }

    #[test]
    fn test_debug_setmetatable_and_getmetatable_respect_vs_bypass_metatable_field() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local base = { value = 42 }
            local mt = { __index = base, __metatable = "locked" }
            local obj = {}
            debug.setmetatable(obj, mt)

            inherited = obj.value
            public_mt = getmetatable(obj)
            raw_mt = debug.getmetatable(obj)
            raw_index = raw_mt.__index
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "inherited"), "42");
        assert_eq!(humanized_expr(&mut ws, "public_mt"), "\"locked\"");
        assert_eq!(humanized_expr(&mut ws, "raw_index.value"), "42");
    }

    #[test]
    fn test_debug_setmetatable_nil_removes_binding() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local base = { value = 42 }
            local obj = {}
            debug.setmetatable(obj, { __index = base })
            before = obj.value
            debug.setmetatable(obj, nil)
            after = obj.value
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "before"), "42");
        assert_ne!(
            humanized_expr(&mut ws, "after"),
            "42",
            "a nil metatable must remove the binding"
        );
    }

    #[test]
    fn test_getmetatable_on_instance_exposes_index() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = { tag = "proto" }
            local obj = setmetatable({ own = 1 }, { __index = Proto })
            local mt = getmetatable(obj)
            idx_tag = mt.__index.tag
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "idx_tag"), "\"proto\"");
    }

    #[test]
    fn test_raw_metamethod_call_and_operators_and_plain_table_guard() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local Color = {}
            ---@param r integer
            function Color:__call(r)
                return { r = r }
            end
            setmetatable(Color, Color)
            made = Color(255)

            local Vec = {}
            Vec.__index = Vec
            function Vec.__add(a, b)
                return "sum"
            end
            function Vec.__unm(a)
                return "neg"
            end
            function Vec.__len(a)
                return "len"
            end
            local v1 = setmetatable({ x = 1 }, Vec)
            local v2 = setmetatable({ x = 2 }, Vec)
            added = v1 + v2
            negated = -v1
            length = #v1

            local plain = { __add = function() return "nope" end }
            plain_sum = plain + 1

            local not_callable = { __call = function() return "nope" end }
            made_plain = not_callable()
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "made.r"), "integer");
        assert_eq!(humanized_expr(&mut ws, "added"), "\"sum\"");
        assert_eq!(humanized_expr(&mut ws, "negated"), "\"neg\"");
        assert_eq!(humanized_expr(&mut ws, "length"), "\"len\"");
        assert_ne!(
            humanized_expr(&mut ws, "plain_sum"),
            "\"nope\"",
            "plain unattached table must not invoke its own __add"
        );
        assert_ne!(
            humanized_expr(&mut ws, "made_plain"),
            "\"nope\"",
            "a plain field named __call must not make its table callable"
        );
    }

    #[test]
    fn test_register_metatable_synthesizes_class() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "addons/test/lua/autorun/sh_meta.lua",
            r#"
            local META = {}
            META.__index = META
            function META:GetValue()
                return 99
            end
            RegisterMetaTable("MyCustomMeta", META)

            local found = FindMetaTable("MyCustomMeta")
            val = found:GetValue()
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "val"), "99");
    }

    #[test]
    fn test_register_metatable_identity_across_realms_and_files() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "addons/test/lua/autorun/sh_meta.lua",
            r#"
            local META = {}
            META.__index = META
            function META:GetValue()
                return 99
            end
            RegisterMetaTable("MyCustomMeta", META)
            "#,
        );
        ws.def_file(
            "addons/test/lua/autorun/client/cl_use.lua",
            r#"
            local found = FindMetaTable("MyCustomMeta")
            local again = FindMetaTable("MyCustomMeta")
            val = found:GetValue()
            same = again:GetValue()
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "val"), "99");
        assert_eq!(humanized_expr(&mut ws, "same"), "99");
    }

    #[test]
    fn test_register_metatable_removal_stops_resolution() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        let uri = ws
            .virtual_url_generator
            .new_uri("addons/test/lua/autorun/sh_meta.lua");
        let file_id = ws.def_file(
            "addons/test/lua/autorun/sh_meta.lua",
            r#"
            local META = {}
            META.__index = META
            function META:GetValue()
                return 99
            end
            RegisterMetaTable("MyCustomMeta", META)

            local found = FindMetaTable("MyCustomMeta")
            val = found:GetValue()
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "val"), "99");

        ws.analysis.update_file_by_uri(
            &uri,
            Some(
                r#"
            local META = {}
            META.__index = META
            function META:GetValue()
                return 99
            end

            local found = FindMetaTable("MyCustomMeta")
            val = found:GetValue()
            "#
                .to_string(),
            ),
        );
        assert_ne!(
            humanized_expr(&mut ws, "val"),
            "99",
            "removing the registration must stop the lookup"
        );
        let _ = file_id;
    }

    #[test]
    fn test_newproxy_metatable_and_sharing() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local Proto = { label = "ok" }
            local p1 = newproxy(true)
            getmetatable(p1).__index = Proto
            local p2 = newproxy(p1)
            local p3 = newproxy(true)

            a = p1.label
            b = p2.label
            other = p3.label
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "a"), "\"ok\"");
        assert_eq!(humanized_expr(&mut ws, "b"), "\"ok\"");
        assert_ne!(
            humanized_expr(&mut ws, "other"),
            "\"ok\"",
            "an unrelated proxy must not share the metatable"
        );
    }

    #[test]
    fn test_newproxy_write_stays_off_the_shared_index_table() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let file_id = ws.def_file(
            "addons/test/lua/sh_proxy_write.lua",
            r#"
            local Proto = { a = 1 }
            local p = newproxy(true)
            getmetatable(p).__index = Proto
            p.b = "only-on-p"

            local q = setmetatable({}, { __index = Proto })
            local leaked = q.b

            local p2 = newproxy(p)
            local shared = p2.a
            "#,
        );
        assert_eq!(ws.humanize_type(ws.local_ty(file_id, "shared")), "1");
        let undefined_field = Some(NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        let messages = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == undefined_field)
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert_eq!(
            messages,
            vec!["Undefined field `b`. ".to_string()],
            "a write through the proxy must stay on the proxy: q.b is still undefined and the shared table is untouched: {messages:?}"
        );
        let _ = file_id;
    }

    #[test]
    fn test_nullable_field_and_exact_bracket_key_read_through_metatable() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Proto = { name = "default" }
            ---@param maybe string?
            local function make(maybe)
                local obj = setmetatable({ name = maybe }, { __index = Proto })
                return obj.name, obj["name"]
            end
            dot_read, bracket_read = make(nil)
            "#,
        );
        assert_eq!(ws.expr_ty("dot_read"), ws.ty("string"));
        assert_eq!(ws.expr_ty("bracket_read"), ws.ty("string"));
    }

    #[test]
    fn test_table_self_index_humanizes_as_self() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local M = {}
            M.__index = M
            res = M
            "#,
        );
        let ty = ws.expr_ty("res");
        let rendered = crate::humanize_type(
            ws.analysis.compilation.get_db(),
            &ty,
            crate::RenderLevel::Detailed,
        );
        assert!(
            rendered.contains("__index: self"),
            "expected __index: self in {rendered}"
        );
    }

    #[test]
    fn test_debug_setmetatable_incremental_edit_and_delete() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let uri = ws
            .virtual_url_generator
            .new_uri("addons/test/lua/sh_inc.lua");
        let file_id = ws.def_file(
            "addons/test/lua/sh_inc.lua",
            r#"
            local Base = { x = 1 }
            local T = {}
            debug.setmetatable(T, { __index = Base })
            out = T.x
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "out"), "1");

        ws.analysis.update_file_by_uri(
            &uri,
            Some(
                r#"
            local Base = { x = "updated" }
            local T = {}
            debug.setmetatable(T, { __index = Base })
            out = T.x
            "#
                .to_string(),
            ),
        );
        assert_eq!(humanized_expr(&mut ws, "out"), "\"updated\"");

        ws.analysis.remove_file_by_uri(&uri);
        assert!(
            ws.analysis
                .compilation
                .get_db()
                .get_vfs()
                .get_document(&file_id)
                .is_none()
        );
    }

    #[test]
    fn test_raw_call_checks_declared_metamethod_params() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let file_id = ws.def_file(
            "addons/test/lua/sh_callable.lua",
            r#"
            ---@class PhotonLikeColor
            local PhotonLikeColor = {}
            ---@param data number
            function PhotonLikeColor:__call(data)
                data = data or 0
                return data
            end
            setmetatable(PhotonLikeColor, PhotonLikeColor)
            local made = PhotonLikeColor()
            local ok = PhotonLikeColor(1)
            "#,
        );
        let missing_parameter = Some(NumberOrString::String(
            DiagnosticCode::MissingParameter.get_name().to_string(),
        ));
        let messages = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == missing_parameter)
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert!(
            messages.iter().any(|message| message.contains("data")),
            "the 0-arg call must check the declared __call params: {messages:?}"
        );
        assert_eq!(ws.local_ty(file_id, "ok"), LuaType::Number);
    }

    #[test]
    fn test_attached_metamethod_receiver_types_as_the_attached_target() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let file_id = ws.def_file(
            "addons/test/lua/sh_receiver.lua",
            r#"
            local META = {}
            function META:GetClass()
                return "c"
            end

            local class = setmetatable({}, {
                __index = META,
                __call = function(self)
                    local recv = self
                    return recv:GetClass()
                end,
            })

            local made = class()
            "#,
        );
        let recv_ty = ws.local_ty(file_id, "recv");
        assert!(
            matches!(recv_ty, LuaType::TableConst(_)),
            "the receiver of an attached metamethod types as the attached target table: {recv_ty:?}"
        );
        let undefined_method = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let messages = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == undefined_method)
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert!(
            messages.is_empty(),
            "members of the attached target resolve on the receiver: {messages:?}"
        );
    }

    #[test]
    fn test_unattached_metamethod_literal_is_not_its_own_receiver() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let file_id = ws.def_file(
            "addons/test/lua/sh_pac3_shape.lua",
            r#"
            local META = {}
            function META:GetClass()
                return "c"
            end

            local META_TABLE = {
                __index = function(self, key)
                    return META[key]
                end,
                __call = function(self)
                    local recv = self
                    return recv:GetClass()
                end,
            }

            local obj = setmetatable({}, {
                __index = META_TABLE.__index,
                __call = META_TABLE.__call,
            })

            local made = obj()
            "#,
        );
        let recv_ty = ws.local_ty(file_id, "recv");
        assert!(
            !matches!(recv_ty, LuaType::TableConst(_) | LuaType::Instance(_)),
            "an unattached metamethod literal must not type as its own receiver: {recv_ty:?}"
        );
        let undefined_method = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let messages = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == undefined_method)
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert!(
            messages.is_empty(),
            "GetClass is reachable only through the function __index; the receiver must stay untyped rather than flagged: {messages:?}"
        );
    }

    #[test]
    fn test_registered_metatable_receiver_types_as_the_registered_class() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        let file_id = ws.def_file(
            "addons/test/lua/autorun/sh_reg_receiver.lua",
            r#"
            RegisterMetaTable("ReceiverReg", {
                Declared = function(self)
                    return 7
                end,
                __call = function(self)
                    local recv = self
                    return recv:Declared()
                end,
            })

            local found = FindMetaTable("ReceiverReg")
            local val = found()
            "#,
        );
        let recv_ty = ws.local_ty(file_id, "recv");
        assert!(
            matches!(recv_ty, LuaType::Ref(_) | LuaType::Def(_)),
            "the receiver inside a registered metatable literal types as the registered class: {recv_ty:?}"
        );
        let undefined_method = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let messages = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default()
            .into_iter()
            .filter(|diagnostic| diagnostic.code == undefined_method)
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>();
        assert!(
            messages.is_empty(),
            "declared members resolve on the registered receiver: {messages:?}"
        );
    }

    #[test]
    fn test_metatable_review_registration_keeps_value_identity_and_declared_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        let file = ws.def_file(
            "addons/review/lua/autorun/sh_registration.lua",
            r#"
            local noResult = RegisterMetaTable("ReviewInline", ({ Actual = 23 }))
            local actual = FindMetaTable("ReviewInline").Actual

            local function make(config) return { Produced = config.Config } end
            RegisterMetaTable("ReviewBuilt", make({ Config = 71 }))
            local phantom = FindMetaTable("ReviewBuilt").Config

            ---@class ReviewDocumented
            ---@field Authored integer
            local declaration = {}

            ---@type ReviewDocumented
            local typed = { Runtime = true }
            RegisterMetaTable("ReviewRuntime", typed)
            local authored = typed.Authored
            local physical = FindMetaTable("ReviewRuntime").Runtime
            "#,
        );
        assert_eq!(ws.local_ty(file, "actual"), LuaType::IntegerConst(23));
        assert!(!matches!(
            ws.local_ty(file, "noResult"),
            LuaType::Def(_) | LuaType::Ref(_)
        ));
        assert_ne!(ws.local_ty(file, "phantom"), LuaType::IntegerConst(71));
        assert_eq!(ws.local_ty(file, "authored"), LuaType::Integer);
        assert_eq!(ws.local_ty(file, "physical"), LuaType::BooleanConst(true));
    }

    #[test]
    fn test_metatable_review_registry_does_not_replace_library_type() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_gmod_call_arg_builtins();
        let library = ws.virtual_url_generator.base.join("library");
        ws.analysis.add_library_workspace(library);
        ws.def_file(
            "library/Entity.lua",
            r#"
            ---@class ReviewEngineEntity
            ---@field Builtin integer
            local EngineEntity = {}
        "#,
        );
        let file = ws.def_file(
            "addons/review/lua/autorun/sh_collision.lua",
            r#"
            RegisterMetaTable("ReviewEngineEntity", { CollisionOnly = 71 })
            local existing = FindMetaTable("ReviewEngineEntity").Builtin
            local phantom = FindMetaTable("ReviewEngineEntity").CollisionOnly
            "#,
        );
        assert_eq!(ws.local_ty(file, "existing"), LuaType::Integer);
        assert_ne!(ws.local_ty(file, "phantom"), LuaType::IntegerConst(71));
    }

    #[test]
    fn test_metatable_review_getmetatable_reads_raw_presence_at_use() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local inherited = { __metatable = "not a real lock" }
            local mt = { Marker = "first" }
            setmetatable(mt, { __index = inherited })
            local obj = {}
            before_create = getmetatable(obj)
            debug.setmetatable(obj, mt)
            prior_marker = getmetatable(obj).Marker
            debug.setmetatable(obj, { Marker = "second" })
            after_marker = getmetatable(obj).Marker
            debug.setmetatable(obj, nil)
            after_remove = getmetatable(obj)

            local locked = setmetatable({}, { __metatable = false, Marker = 17 })
            false_lock = getmetatable(locked)
            raw_marker = debug.getmetatable(locked).Marker

            ---@type string?
            local optional
            local guarded = setmetatable({}, { __metatable = optional, Marker = 19 })
            optional_lock = getmetatable(guarded)

            local debug = { setmetatable = function() end, getmetatable = function() return 29 end }
            local shadow = {}
            debug.setmetatable(shadow, {__index = { Phantom = 88 }})
            shadow_field = shadow.Phantom
            shadow_result = debug.getmetatable(shadow)
        "#,
        );
        assert_eq!(humanized_expr(&mut ws, "before_create"), "nil");
        assert_eq!(humanized_expr(&mut ws, "prior_marker"), "\"first\"");
        assert_eq!(humanized_expr(&mut ws, "after_marker"), "\"second\"");
        assert_eq!(humanized_expr(&mut ws, "after_remove"), "nil");
        assert_eq!(humanized_expr(&mut ws, "false_lock"), "false");
        assert_eq!(humanized_expr(&mut ws, "raw_marker"), "17");
        let optional = ws.expr_ty("optional_lock");
        assert!(
            matches!(&optional, LuaType::Union(arms)
                if arms.types().any(|arm| arm == &LuaType::String)
                    && arms.types().any(|arm| matches!(arm, LuaType::TableConst(_)))
                    && arms.types().all(|arm| !arm.is_nil())),
            "{optional:?}"
        );
        assert_ne!(humanized_expr(&mut ws, "shadow_field"), "88");
        assert_eq!(humanized_expr(&mut ws, "shadow_result"), "29");
    }

    #[test]
    fn test_metatable_review_operator_and_call_use_current_raw_writer() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local first = {}
            function first.__add() return "original" end
            function first.__call() return 31 end
            local obj = {}
            debug.setmetatable(obj, first)
            original_add = obj + 1
            original_call = obj()
            first.__add = function() return "new writer" end
            first.__call = function() return 32 end
            new_add = obj + 1
            new_call = obj()
            debug.setmetatable(obj, { __add = function() return "second table" end })
            second_add = obj + 1
            debug.setmetatable(obj, nil)
            no_add = obj + 1
        "#,
        );
        let actual = [
            "original_add",
            "original_call",
            "new_add",
            "new_call",
            "second_add",
        ]
        .map(|name| humanized_expr(&mut ws, name));
        assert_eq!(
            actual,
            [
                "\"original\"",
                "31",
                "\"new writer\"",
                "32",
                "\"second table\""
            ]
        );
        assert_ne!(humanized_expr(&mut ws, "no_add"), "\"second table\"");
    }

    #[test]
    fn test_metatable_review_proxy_reassignment_and_named_receiver() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local p = newproxy(true)
            debug.getmetatable(p).Tag = "old proxy"
            local q = newproxy(p)
            valid_share = debug.getmetatable(q).Tag
            p = newproxy(false)
            stale = debug.getmetatable(p).Tag

            local mt = { NotOnObject = 22 }
            function mt.__call(receiver)
                through_receiver = receiver.InstanceProof
                not_on_receiver = receiver.NotOnObject
            end
            local actual = setmetatable({ InstanceProof = 15 }, mt)
            actual()
        "#,
        );
        // A later assignment may conservatively disable special proxy alias
        // inference, but it must never make the stale constructor reach here.
        assert_ne!(humanized_expr(&mut ws, "stale"), "\"old proxy\"");
        assert_eq!(humanized_expr(&mut ws, "through_receiver"), "15");
        assert_ne!(humanized_expr(&mut ws, "not_on_receiver"), "22");
    }

    #[test]
    fn test_phase2_file_scoped_class_loader_call_operator_dot_form_matches_colon() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/myaddon/sh_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New()
                return _G["META"]
            end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
            "#,
        );
        let colon_file = ws.def_file(
            "lua/myaddon/meta/colon_light.lua",
            r#"
            NAME = "ColonLight"
            do
                local exmeta = { New = function() return {} end }
                local M = exmeta.New()
                ---@param data number
                function M:__call(data) return data end
            end
            local reassigned = exmeta.New()
            reassigned = {}
            ---@param data boolean
            function reassigned:__call(data) return data end
            local M = exmeta.New()
            M.Tint = "red"
            ---@param data string
            function M:__call(data)
                local tint = self.Tint
                return tint
            end
            "#,
        );
        let dot_file = ws.def_file(
            "lua/myaddon/meta/dot_light.lua",
            r#"
            NAME = "DotLight"
            local M = exmeta.New()
            M.Tint = "blue"
            ---@param data string
            function M.__call(self, data)
                local tint = self.Tint
                return tint
            end
            "#,
        );
        ws.def_file(
            "lua/myaddon/meta/plain_light.lua",
            r#"
            NAME = "PlainLight"
            local M = exmeta.New()
            M.Watts = 60
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("myaddon/sh_loader.lua")
            exmeta.LoadFile("myaddon/meta/colon_light.lua")
            exmeta.LoadFile("myaddon/meta/dot_light.lua")
            exmeta.LoadFile("myaddon/meta/plain_light.lua")

            out_colon_tint = ColonLight().Tint
            out_dot_tint = DotLight().Tint
            out_plain_watts = PlainLight.Watts
            local with_colon = ColonLight("warm")
            local with_dot = DotLight("warm")
            out_colon_arg = with_colon.Tint
            out_dot_arg = with_dot.Tint
            "#,
        );

        assert_eq!(humanized_expr(&mut ws, "out_colon_tint"), "\"red\"");
        assert_eq!(humanized_expr(&mut ws, "out_dot_tint"), "\"blue\"");
        assert_eq!(humanized_expr(&mut ws, "out_colon_arg"), "\"red\"");
        assert_eq!(humanized_expr(&mut ws, "out_dot_arg"), "\"blue\"");
        assert_eq!(humanized_expr(&mut ws, "out_plain_watts"), "60");

        let consumer_file = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_file_id(&ws.virtual_url_generator.new_uri("lua/autorun/sh_init.lua"))
            .expect("consumer file");
        let diagnostics = ws
            .analysis
            .diagnose_file(consumer_file, CancellationToken::new())
            .unwrap_or_default();
        let code_of =
            |code: DiagnosticCode| Some(NumberOrString::String(code.get_name().to_string()));
        let missing: Vec<_> = diagnostics
            .iter()
            .filter(|d| d.code == code_of(DiagnosticCode::MissingParameter))
            .collect();
        assert_eq!(
            missing.len(),
            2,
            "only the argument-less calls may report a missing parameter, got {diagnostics:?}"
        );
        for diagnostic in &missing {
            assert!(
                diagnostic.message.contains("data"),
                "the missing parameter must be the declared one, not the dot form's explicit self: {}",
                diagnostic.message
            );
        }

        for (file_id, name) in [(colon_file, "colon"), (dot_file, "dot")] {
            let diagnostics = ws
                .analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default();
            let nil_checks = diagnostics
                .iter()
                .filter(|d| d.code == code_of(DiagnosticCode::NeedCheckNil))
                .count();
            assert_eq!(
                nil_checks, 0,
                "the {name} form's self member reads must not be flagged, got {diagnostics:?}"
            );
        }
    }

    #[test]
    fn test_phase2_file_scoped_class_loader_does_not_leak_between_files() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        ws.def_gmod_call_arg_builtins();
        ws.def_file(
            "lua/myaddon/sh_loader.lua",
            r#"
            exmeta = {}
            function exmeta.New()
                return _G["META"]
            end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
            "#,
        );
        let alpha_file = ws.def_file(
            "lua/myaddon/meta/alpha.lua",
            r#"
            NAME = "Alpha"
            local Obj = exmeta.New()
            Obj.AlphaOnly = 1
            function Obj:GetAlpha()
                return self.AlphaOnly
            end
            "#,
        );
        let beta_file = ws.def_file(
            "lua/myaddon/meta/beta.lua",
            r#"
            NAME = "Beta"
            local Obj = exmeta.New()
            Obj.BetaOnly = 2
            function Obj:GetBeta()
                return self.BetaOnly
            end
            "#,
        );
        let gamma_file = ws.def_file(
            "lua/myaddon/meta/gamma.lua",
            r#"
            NAME = "Gamma"
            local Obj = exmeta.New()
            Obj:GetBeta()
            local _ = Obj.BetaOnly
            "#,
        );
        ws.def_file(
            "lua/autorun/sh_init.lua",
            r#"
            include("myaddon/sh_loader.lua")
            exmeta.LoadFile("myaddon/meta/alpha.lua")
            exmeta.LoadFile("myaddon/meta/beta.lua")
            exmeta.LoadFile("myaddon/meta/gamma.lua")
            out_alpha = Alpha:GetAlpha()
            out_beta = Beta:GetBeta()
            "#,
        );
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        ws.enable_check(DiagnosticCode::UndefinedField);
        let control_file = ws.def_file("lua/autorun/sh_control.lua", "local t = {}\nt:Missing()\n");

        let undef_method = Some(lsp_types::NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().to_string(),
        ));
        let undef_field = Some(lsp_types::NumberOrString::String(
            DiagnosticCode::UndefinedField.get_name().to_string(),
        ));
        for (file_id, clean) in [
            (control_file, false),
            (alpha_file, true),
            (beta_file, true),
            (gamma_file, false),
        ] {
            let diagnostics = ws
                .analysis
                .diagnose_file(file_id, CancellationToken::new())
                .unwrap_or_default();
            let reported = diagnostics
                .iter()
                .any(|d| d.code == undef_method || d.code == undef_field);
            assert_eq!(
                reported, !clean,
                "unexpected undefined member diagnostics in {file_id:?}: {diagnostics:?}"
            );
        }
        assert_eq!(humanized_expr(&mut ws, "out_alpha"), "1");
        assert_eq!(humanized_expr(&mut ws, "out_beta"), "2");
    }

    #[test]
    fn loader_prototype_default_keeps_runtime_ref_alternatives() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let mut config = Emmyrc::default();
        config.gmod.enabled = true;
        config.gmod.infer_dynamic_fields = true;
        config.gmod.dynamic_fields_global = true;
        ws.update_emmyrc(config);
        ws.def_gmod_call_arg_builtins();
        ws.enable_check(DiagnosticCode::UndefinedMethod);
        let loader = r#"
            exmeta = {}
            function exmeta.New() return _G["META"] end
            function exmeta.LoadFile(filename, tableName)
                tableName = tableName or "META"
                NAME, BASE = nil, nil
                _G[tableName] = {}
                include(filename)
            end
        "#;
        let docs = r#"
            ---@class ScopedMaterial
            ---@class ScopedTexture
            ---@class ChangedScopedTexture
            ---@class ScopeAuthorityProperties
            ---@field Shape? string|ScopedMaterial
            ---@field Texture? string
            ---@class ScopeAuthorityExample: ScopeAuthorityProperties
            ---@field MustRemainString string
            ---@return ScopedMaterial
            function MakeScopedMaterial() end
            ---@return ScopedTexture
            function MakeScopedTexture() end
            ---@return ChangedScopedTexture
            function ChangeScopedTexture() end
        "#;
        let loaded = r#"
            NAME = "ScopeAuthorityExample"
            ---@type ScopeAuthorityExample
            local Proto = exmeta.New()
            Proto.Shape = "blank"
            Proto.Texture = "default"
            Proto.ScalarOnly = "literal"
            Proto.MustRemainString = 7

            function Proto:Initialize()
                ---@type ScopeAuthorityExample
                local base = getmetatable(self).__index
                if isstring(base.Shape) then
                    base.Shape = MakeScopedMaterial()
                end
                if self.HasTexture then
                    self.Texture = MakeScopedTexture()
                end
            end

            function Proto:LoaderOnlyMember() return "method" end
        "#;
        let caller = r#"
            include("myaddon/sh_loader.lua")
            exmeta.LoadFile("myaddon/meta/example.lua")
        "#;
        let observer = r#"
            ---@param value ScopeAuthorityExample
            function observe_authority(value)
                local observed_shape = value.Shape
                local observed_texture = value.Texture
                local observed_default = value.ScalarOnly
                local observed_method = value:LoaderOnlyMember()
                value:NotOnThisClass()
            end
        "#;
        let files = [
            ("lua/myaddon/sh_loader.lua", loader),
            ("lua/myaddon/meta/example.lua", loaded),
            ("lua/autorun/sh_docs.lua", docs),
            ("lua/autorun/sh_init.lua", caller),
            ("lua/autorun/sh_observer.lua", observer),
        ];
        ws.def_files(files.to_vec());
        let observed_uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/sh_observer.lua");
        let observed_file = ws
            .analysis
            .get_file_id(&observed_uri)
            .expect("observer file");
        let loaded_uri = ws
            .virtual_url_generator
            .new_uri("lua/myaddon/meta/example.lua");
        let loaded_file = ws.analysis.get_file_id(&loaded_uri).expect("loader target");
        let display =
            |ws: &VirtualWorkspace, name: &str| ws.humanize_type(ws.local_ty(observed_file, name));
        let assert_type = |ws: &VirtualWorkspace, name: &str, parts: [&str; 2]| {
            let t = display(ws, name);
            assert!(
                parts.into_iter().all(|part| t.contains(part)),
                "{name}: {t}"
            );
        };
        assert_type(&ws, "observed_shape", ["blank", "ScopedMaterial"]);
        assert_type(&ws, "observed_texture", ["default", "ScopedTexture"]);
        assert_eq!(display(&ws, "observed_default"), "\"literal\"");
        assert_eq!(display(&ws, "observed_method"), "\"method\"");
        let code = Some(NumberOrString::String(
            DiagnosticCode::UndefinedMethod.get_name().into(),
        ));
        let errors = ws
            .analysis
            .diagnose_file(observed_file, CancellationToken::new())
            .unwrap_or_default();
        let errors: Vec<_> = errors.iter().filter(|d| d.code == code).collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(errors[0].message.contains("NotOnThisClass"));
        let owner = LuaMemberOwner::Type(LuaTypeDeclId::global("ScopeAuthorityExample"));
        let members = ws
            .get_db_mut()
            .get_member_index()
            .get_members(&owner)
            .unwrap();
        for key in ["Shape", "Texture"] {
            assert!(
                members
                    .iter()
                    .any(|m| m.get_key() == &LuaMemberKey::name(key)
                        && m.get_file_id() == loaded_file
                        && m.is_loader_default())
            );
        }
        assert!(
            members
                .iter()
                .any(|m| m.get_key() == &LuaMemberKey::name("ScalarOnly")
                    && m.get_file_id() == loaded_file
                    && !m.is_loader_default())
        );

        let shifted = format!("-- Shift without changing the loader role.\n{loaded}");
        ws.analysis
            .update_file_by_uri(&loaded_uri, Some(shifted))
            .expect("shift target");
        assert_type(&ws, "observed_texture", ["default", "ScopedTexture"]);
        let actual_edit = loaded.replace(
            "self.Texture = MakeScopedTexture()",
            "self.Texture = ChangeScopedTexture()",
        );
        assert_ne!(actual_edit, loaded);
        ws.analysis
            .update_file_by_uri(&loaded_uri, Some(actual_edit))
            .expect("change runtime writer");
        assert_type(&ws, "observed_texture", ["default", "ChangedScopedTexture"]);
        assert!(!display(&ws, "observed_texture").contains("|ScopedTexture"));
        ws.analysis
            .update_file_by_uri(&loaded_uri, Some(loaded.to_owned()))
            .expect("revert target");
        assert_type(&ws, "observed_texture", ["default", "ScopedTexture"]);
        assert!(!display(&ws, "observed_texture").contains("ChangedScopedTexture"));
    }

    #[test]
    fn test_metatable_review_captured_constructor_survives_unrelated_branch() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def(
            r#"
            local Constructor = {
                __index = { Remove = function() return 43 end },
                __call = function(t)
                    return setmetatable({ Own = 17 }, t)
                end,
            }
            setmetatable(Constructor, Constructor)

            local function construct(toggle)
                local value
                if toggle then value = 1 else value = 2 end
                local made = Constructor()
                return made
            end
            local item = construct(false)
            captured_own = item.Own
            captured_remove = item:Remove()
            "#,
        );
        assert_eq!(humanized_expr(&mut ws, "captured_own"), "17");
        assert_eq!(humanized_expr(&mut ws, "captured_remove"), "43");
    }

    #[test]
    fn review_116_reassigned_constructor_table_does_not_keep_discarded_fields() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {}
            Box.__index = Box
            function Box:new(label)
                local t = { label = label }
                t = { retained = true }
                return setmetatable(t, self)
            end
            local object = Box:new("discarded")
            discarded_label = object.label
        "#,
        );
        assert_ne!(humanized_expr(&mut ws, "discarded_label"), "\"discarded\"");
    }

    #[test]
    fn review_116_constructor_field_overwrite_does_not_use_original_argument() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {}
            Box.__index = Box
            function Box:new(label)
                local t = { label = label }
                t.label = 42
                return setmetatable(t, self)
            end
            local object = Box:new("discarded")
            overwritten_label = object.label
        "#,
        );
        assert!(!humanized_expr(&mut ws, "overwritten_label").contains("discarded"));
    }

    #[test]
    fn review_116_constructor_uses_default_for_missing_or_nil_argument() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local Methods = { label = "default" }
            local Box = { __index = Methods }
            function Box:new(label)
                return setmetatable({ label = label }, self)
            end
            local omitted = Box:new()
            local nil_arg = Box:new(nil)
            local false_arg = Box:new(false)
            local omitted_label = omitted.label
            local explicit_nil_label = nil_arg.label
            local explicit_false_label = false_arg.label
        "#,
        );
        for field in ["omitted_label", "explicit_nil_label"] {
            let ty = ws.local_ty(file_id, field);
            let string = |ty: &LuaType| matches!(ty, LuaType::String | LuaType::StringConst(_));
            let has_default =
                string(&ty) || matches!(&ty, LuaType::Union(union) if union.types().any(string));
            assert!(has_default && !ty.is_nullable(), "{field}: {ty:?}");
        }
        assert_eq!(
            ws.humanize_type(ws.local_ty(file_id, "explicit_false_label")),
            "false"
        );
    }

    #[test]
    fn review_116_callable_constructor_skips_the_implicit_receiver_only_when_called_as_a_table() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {
                __call = function(class, label)
                    return setmetatable({ label = label }, class)
                end,
            }
            Box.__index = Box
            setmetatable(Box, Box)
            local implicit = Box("implicit")
            local direct = Box.__call(Box, "direct")
            implicit_label = implicit.label
            direct_label = direct.label
        "#,
        );
        assert_eq!(humanized_expr(&mut ws, "implicit_label"), "\"implicit\"");
        assert_eq!(humanized_expr(&mut ws, "direct_label"), "\"direct\"");
    }

    #[test]
    fn review_116_constructor_wrapper_does_not_mistake_wrapper_argument_for_forwarded_one() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Box = {}
            Box.__index = Box
            function Box:new(label)
                return setmetatable({ label = label }, self)
            end
            function Box:make(unused, label)
                return self:new(label)
            end
            local object = Box:make(123, "wrapped")
            wrapper_label = object.label
        "#,
        );
        assert_ne!(humanized_expr(&mut ws, "wrapper_label"), "123");
    }

    #[test]
    fn review_116_function_index_claims_absence_only_for_complete_sources() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(r#"
            local methods = { known = true }
            local backed = setmetatable({}, { __index = function(_, k) return methods[k] end })
            local function extra() return { fallback = 3 } end
            local mixed = setmetatable({}, { __index = function(_, k) return methods[k] or extra()[k] end })
            local delegated = setmetatable({}, { __index = function(_, k) return backed[k] end })
            ---@type table<string, integer>
            local dictionary = { }
            local keyed = setmetatable({}, { __index = function(_, k) return dictionary[k] end })
            local finite = setmetatable({}, { __index = function(_, k) return methods[k] end })
            delegated_known = delegated.known
            dictionary_known = keyed.anything
            partly_known = mixed.fallback
            finite_missing = finite.nonexistent
        "#);
        let diags = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let field_diags: Vec<_> = diags
            .iter()
            .filter(|d| {
                d.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedField.get_name().into(),
                    ))
            })
            .collect();
        assert!(
            field_diags
                .iter()
                .all(|diag| diag.message.contains("nonexistent")),
            "{field_diags:?}"
        );
        assert_ne!(humanized_expr(&mut ws, "finite_missing"), "boolean");
        assert_eq!(humanized_expr(&mut ws, "delegated_known"), "boolean");
        assert_eq!(humanized_expr(&mut ws, "dictionary_known"), "integer");
    }

    #[test]
    fn review_116_function_index_does_not_prove_absence_with_a_rebound_or_shadowed_key() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local methods = { known = 1 }
            local rebound = setmetatable({}, { __index = function(_, k)
                k = "known"
                return methods[k]
            end })
            local shadowed = setmetatable({}, { __index = function(_, k)
                local k = "known"
                return methods[k]
            end })
            rebound_result = rebound.other
            shadowed_result = shadowed.other
        "#,
        );
        let signatures = table_field_closure_signatures(&ws, file_id, "__index");
        let index = ws.analysis.compilation.get_db().get_signature_index();
        assert_eq!(signatures.len(), 2);
        for signature in signatures {
            assert!(
                index
                    .get(&signature)
                    .expect("index closure signature")
                    .index_function_summary()
                    .is_none_or(|summary| summary.sources.is_empty())
            );
        }
        let diags = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        assert!(
            !diags.iter().any(|d| {
                d.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::UndefinedField.get_name().into(),
                    ))
            }),
            "{diags:?}"
        );
    }

    #[test]
    fn review_116_function_index_rawget_does_not_inherit_and_plain_lookup_does() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local base = { inherited = 42 }
            local methods = { present = "yes" }
            setmetatable(methods, { __index = base })
            local raw = setmetatable({}, { __index = function(_, k) return rawget(methods, k) end })
            local regular = setmetatable({}, { __index = function(_, k) return methods[k] end })
            raw_own = raw.present
            raw_inherited = raw.inherited
            regular_inherited = regular.inherited
        "#,
        );
        assert_eq!(humanized_expr(&mut ws, "raw_own"), "string");
        assert_ne!(humanized_expr(&mut ws, "raw_inherited"), "integer");
        assert_eq!(humanized_expr(&mut ws, "regular_inherited"), "integer");
    }

    #[test]
    fn review_116_parent_walk_ignores_assignment_in_nested_closure() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local Parent = { bogus = 42 }
            local Start = { Parent = Parent, own = true }
            local object = setmetatable({}, { __index = function(_, k)
                local node = Start
                local function unused() node = node.Parent end
                return node[k]
            end })
            unreachable_parent_field = object.bogus
        "#,
        );
        assert_ne!(
            humanized_expr(&mut ws, "unreachable_parent_field"),
            "integer"
        );
    }

    #[test]
    fn review_116_removing_metatable_preserves_the_assigned_table_shape() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
            local proto = { inherited = 2 }
            ---@param t table
            local function change(t)
                t = { present = 1 }
                setmetatable(t, { __index = proto })
                before_removal = t.inherited
                setmetatable(t, nil)
                kept = t.present
                removed = t.inherited
            end
            change({})
        "#,
        );
        assert_eq!(humanized_expr(&mut ws, "before_removal"), "2");
        assert_eq!(humanized_expr(&mut ws, "kept"), "1");
        assert_ne!(humanized_expr(&mut ws, "removed"), "2");
    }

    #[test]
    fn review_116_structural_check_keeps_inherited_and_own_fields() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
            local proto = { inherited = 1, shadowed = 2 }
            local value = setmetatable({ own = true, shadowed = false }, { __index = proto })
            ---@param object { inherited: integer, own: boolean, shadowed: boolean }
            local function consume(object) end
            consume(value)
            consume({ own = true, shadowed = false })
        "#,
        );
        let diags = ws
            .analysis
            .diagnose_file(file_id, CancellationToken::new())
            .unwrap_or_default();
        let checks: Vec<_> = diags
            .iter()
            .filter(|d| {
                d.code
                    == Some(NumberOrString::String(
                        DiagnosticCode::ParamTypeMismatch.get_name().into(),
                    ))
            })
            .collect();
        assert_eq!(checks.len(), 1, "{checks:?}");
        assert_eq!(checks[0].range.start.line, 6, "{checks:?}");
    }

    fn humanized_expr(ws: &mut VirtualWorkspace, expr: &str) -> String {
        let ty = ws.expr_ty(expr);
        ws.humanize_type(ty)
    }

    fn is_function_type(typ: &LuaType) -> bool {
        matches!(typ, LuaType::Signature(_) | LuaType::DocFunction(_))
    }
}
