#[cfg(test)]
mod test {
    use glua_parser::{
        LuaAssignStat, LuaAstNode, LuaAstToken, LuaFuncStat, LuaNameExpr, LuaVarExpr,
    };
    use googletest::prelude::*;
    use rowan::TextSize;

    use crate::{DiagnosticCode, Emmyrc, FileId, LuaDecl, LuaType, VirtualWorkspace};

    #[test]
    fn unknown_local_stabilizes_from_anchored_usage_for_every_raw_query() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "annotations/context.lua",
            r#"
            ---@meta
            ---@class Vector
            ---@class HullTrace
            ---@field start Vector
            util = {}
            ---@param trace HullTrace
            function util.TraceHull(trace) end
            ---@return unknown
            function unknown_source() end
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/context.lua",
            r#"
            local value = unknown_source()
            local before = value
            util.TraceHull({ start = value })
            local after = value
            "#,
        );
        let model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let root = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("syntax tree")
            .get_chunk_node();
        let types = root
            .descendants::<LuaNameExpr>()
            .filter(|name| name.get_name_text().as_deref() == Some("value"))
            .map(|name| {
                model
                    .infer_expr(LuaVarExpr::NameExpr(name).into())
                    .expect("value type")
            })
            .collect::<Vec<_>>();

        assert_eq!(
            types,
            vec![LuaType::Ref(crate::LuaTypeDeclId::global("Vector")); 3]
        );
    }

    #[test]
    fn assignment_inference_preserves_missing_values_without_disabling_unknown_results() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "annotations/assignment-context.lua",
            r#"
            ---@meta
            ---@param name string
            function takes_name(name) end

            ---@return integer
            ---@return string
            function known_pair() end

            ---@return unknown
            function unknown_result() end
            "#,
        );

        for (assignment, expected) in [
            ("a, value = 1", LuaType::Nil),
            ("a, b, value = known_pair()", LuaType::Nil),
            ("a, value = known_pair()", LuaType::String),
            ("a, value = unknown_result()", LuaType::String),
            ("a, value = (unknown_result())", LuaType::Nil),
        ] {
            let file_id = ws.def_file(
                "lua/autorun/assignment-context.lua",
                &format!("local a, b, value = 0, 0, 0\n{assignment}\ntakes_name(value)"),
            );
            let model = ws
                .analysis
                .compilation
                .get_semantic_model(file_id)
                .expect("semantic model");
            let root = model
                .get_db()
                .get_vfs()
                .get_syntax_tree(&file_id)
                .expect("syntax tree")
                .get_chunk_node();
            let read = root
                .descendants::<LuaNameExpr>()
                .filter(|name| name.get_name_text().as_deref() == Some("value"))
                .last()
                .expect("argument read");
            let token = read
                .get_name_token()
                .expect("argument name")
                .syntax()
                .clone();
            assert_eq!(
                model.infer_expr(LuaVarExpr::NameExpr(read).into()).unwrap(),
                expected,
                "{assignment}"
            );
            assert_eq!(
                model
                    .get_semantic_info(token.into())
                    .expect("hover semantic info")
                    .display_typ(),
                &expected,
                "{assignment}"
            );
        }
    }

    #[test]
    fn assignment_missing_value_still_reports_nil_access_after_use() {
        let mut ws = VirtualWorkspace::new();
        assert!(!ws.check_code_for(
            DiagnosticCode::NeedCheckNil,
            r#"
            ---@class Payload
            ---@field count integer

            ---@param payload Payload
            local function consume(payload) end

            local result, payload = 0, {}
            result, payload = 1
            consume(payload)
            print(payload.count)
            "#,
        ));
    }

    /// An unknown-from-field initializer followed by a call assignment must land
    /// the call's type whether the call resolves eagerly or defers to the
    /// unresolve pass — the two write paths apply different acceptance rules, so
    /// the assignment is routed through the deferred one either way.
    #[test]
    fn decl_assignment_from_call_narrows_unknown_initializer() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "annotations/narrowing-call.lua",
            r#"
            ---@meta
            ---@return string
            function narrowing_localise() end
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/narrowing-call.lua",
            r#"
            local function register(item)
                local name = item.name
                if name then
                    name = narrowing_localise()
                end
            end
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let root = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("syntax tree")
            .get_chunk_node();
        let name_decl = root
            .descendants::<LuaNameExpr>()
            .find(|name| name.get_name_text().as_deref() == Some("name"))
            .expect("decl name expr");
        let decl_id = db
            .get_reference_index()
            .get_local_reference(&file_id)
            .and_then(|refs| refs.get_decl_id(&name_decl.get_range()))
            .expect("local decl");

        assert_eq!(
            db.get_type_index()
                .get_type_cache(&crate::LuaTypeOwner::Decl(decl_id))
                .map(|cache| cache.as_type().clone()),
            Some(LuaType::String)
        );
    }

    /// The counterpart shape: an assignment that reads a field *out of the
    /// decl it assigns* must not claim the decl's cache. Both writes are
    /// deferred, the slot is empty until one resolves, and `bind_type` has
    /// no acceptance rule for an empty slot — so the field read froze
    /// `limit` at `integer` and made the read that produced it an
    /// `undefined-field`.
    #[gtest]
    fn decl_assignment_from_its_own_field_keeps_the_initializer_type() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "lua/autorun/self-narrow-config.lua",
            r#"
            selfnarrow = {}
            selfnarrow.configuration = {}
            selfnarrow.configuration["Group"] = {}
            selfnarrow.configuration["Group"]["item"] = { maximum = 2, maximumPlus = 4 }
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/self-narrow-use.lua",
            r#"
            local function selfnarrow_use(flag)
                local limit = selfnarrow.configuration["Group"]["item"]
                if flag then
                    limit = limit.maximumPlus
                else
                    limit = limit.maximum
                end
                return limit
            end
            "#,
        );

        let db = ws.analysis.compilation.get_db();
        let root = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("syntax tree")
            .get_chunk_node();
        let limit_decl = root
            .descendants::<LuaNameExpr>()
            .find(|name| name.get_name_text().as_deref() == Some("limit"))
            .expect("decl name expr");
        let decl_id = db
            .get_reference_index()
            .get_local_reference(&file_id)
            .and_then(|refs| refs.get_decl_id(&limit_decl.get_range()))
            .expect("local decl");
        let cached = db
            .get_type_index()
            .get_type_cache(&crate::LuaTypeOwner::Decl(decl_id))
            .map(|cache| cache.as_type().clone());

        assert!(
            !matches!(
                cached,
                Some(LuaType::Integer | LuaType::IntegerConst(_) | LuaType::Number)
            ),
            "`limit` must not take the type of a field read out of itself, got {cached:?}"
        );
    }

    #[test]
    fn stabilized_local_respects_assignment_regions() {
        let mut ws = VirtualWorkspace::new();
        ws.def_file(
            "annotations/context-region.lua",
            r#"
            ---@meta
            ---@class RegionVector
            ---@class RegionTrace
            ---@field start RegionVector
            region_util = {}
            ---@param trace RegionTrace
            function region_util.Trace(trace) end
            ---@return unknown
            function region_unknown() end
            "#,
        );
        let file_id = ws.def_file(
            "lua/autorun/context-region.lua",
            r#"
            local value = region_unknown()
            region_util.Trace({ start = value })
            value = "changed"
            local after = value
            "#,
        );
        let model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("semantic model");
        let root = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("syntax tree")
            .get_chunk_node();
        let mut uses = root
            .descendants::<LuaNameExpr>()
            .filter(|name| name.get_name_text().as_deref() == Some("value"));
        let before = uses.next().expect("contextual use");
        let _assignment = uses.next().expect("assignment target");
        let after = uses.next().expect("post-assignment use");

        assert_eq!(
            model
                .infer_expr(LuaVarExpr::NameExpr(before).into())
                .expect("before type"),
            LuaType::Ref(crate::LuaTypeDeclId::global("RegionVector"))
        );
        assert_eq!(
            model
                .infer_expr(LuaVarExpr::NameExpr(after).into())
                .expect("after type"),
            LuaType::StringConst(internment::ArcIntern::from(smol_str::SmolStr::new(
                "changed",
            )))
        );
    }

    #[test]
    fn test_1() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
        ---@return any ...
        ---@return integer offset
        local function unpack() end
        a, b, c, d = unpack()
        "#,
        );

        assert_eq!(ws.expr_ty("a"), ws.ty("any"));
        assert_eq!(ws.expr_ty("b"), ws.ty("integer"));
        assert_eq!(ws.expr_ty("c"), ws.ty("nil"));
        assert_eq!(ws.expr_ty("d"), ws.ty("nil"));
    }

    #[test]
    fn test_2() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
        ---@return integer offset
        ---@return any ...
        local function unpack() end
        a, b, c, d = unpack()
        "#,
        );

        assert_eq!(ws.expr_ty("a"), ws.ty("integer"));
        assert_eq!(ws.expr_ty("b"), ws.ty("any"));
        assert_eq!(ws.expr_ty("c"), ws.ty("any"));
        assert_eq!(ws.expr_ty("d"), ws.ty("any"));
    }

    #[test]
    fn test_3() {
        let mut ws = VirtualWorkspace::new();
        assert!(ws.check_code_for(
            DiagnosticCode::ParamTypeMismatch,
            r#"
                ---@return any ...
                ---@return integer offset
                local function unpack() end

                ---@param a nil|integer|'l'|'L'
                local function test(a) end
                local len = unpack()
                test(len)
        "#,
        ));
    }

    #[gtest]
    fn forward_declared_function_name_uses_function_type_and_references() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def(
            r#"
                local create_initial_simplex4

                function create_initial_simplex4(points, thread_yield)
                    return { points, thread_yield }
                end

                local faces = create_initial_simplex4({}, nil)
            "#,
        );

        let func_stat = ws.get_node::<LuaFuncStat>(file_id);
        let LuaVarExpr::NameExpr(func_name) =
            func_stat.get_func_name().expect("expected function name")
        else {
            panic!("expected plain function name");
        };
        let token = func_name.get_name_token().expect("expected name token");
        let semantic_model = ws
            .analysis
            .compilation
            .get_semantic_model(file_id)
            .expect("expected semantic model");
        let info = semantic_model
            .get_semantic_info(token.syntax().clone().into())
            .expect("expected semantic info for function name");

        assert_that!(
            info.display_typ().clone(),
            matches_pattern!(LuaType::Signature(_))
        );

        let call_name = ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("expected syntax tree")
            .get_chunk_node()
            .descendants::<glua_parser::LuaCallExpr>()
            .find_map(|call_expr| match call_expr.get_prefix_expr()? {
                glua_parser::LuaExpr::NameExpr(name_expr)
                    if name_expr.get_name_text().as_deref() == Some("create_initial_simplex4") =>
                {
                    Some(name_expr)
                }
                _ => None,
            })
            .expect("expected call to forward-declared function");
        let call_token = call_name
            .get_name_token()
            .expect("expected call name token");
        let call_info = semantic_model
            .get_semantic_info(call_token.syntax().clone().into())
            .expect("expected semantic info for call name");

        assert_that!(
            call_info.display_typ().clone(),
            matches_pattern!(LuaType::Signature(_))
        );

        let decl_id = ws
            .analysis
            .compilation
            .get_db()
            .get_reference_index()
            .get_local_reference(&file_id)
            .and_then(|refs| refs.get_decl_id(&func_name.get_range()))
            .expect("expected function name to resolve to forward local");
        let references = ws
            .analysis
            .compilation
            .get_db()
            .get_reference_index()
            .get_decl_references(&file_id, &decl_id)
            .expect("expected references for forward local");

        assert_that!(references.cells.len(), ge(2));
    }

    /// Binding a template parameter turns `Def(X)` into `Ref(X)`, so a generic
    /// function cannot claim to define the class it was handed. A declared
    /// pass-through is the exception: `assert(FindMetaTable("Panel"))` has to
    /// keep the definition, or the methods written on the result extend nothing.
    #[test]
    fn declared_pass_through_keeps_the_definition_it_was_given() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "annotations/meta.lua",
            r#"
            ---@meta
            ---@class Panel
            ---@generic T : table
            ---@param metaName `T`
            ---@return (definition) T
            function FindMetaTable(metaName) end

            ---@generic T
            ---@param v T
            ---@return T
            function ident(v) end

            ---@generic T
            ---@param v T
            ---@return std.NotNull<T>
            ---@[return_alias(0)]
            function assertlike(v) end
            "#,
        );

        let panel = LuaType::Def(crate::LuaTypeDeclId::global("Panel"));
        assert_that!(ws.expr_ty("FindMetaTable(\"Panel\")"), eq(&panel));
        assert_that!(
            ws.expr_ty("assertlike(FindMetaTable(\"Panel\"))"),
            eq(&panel)
        );
        // Nothing declares `ident` to hand its argument back, so it may not.
        assert_that!(
            ws.expr_ty("ident(FindMetaTable(\"Panel\"))"),
            eq(&LuaType::Ref(crate::LuaTypeDeclId::global("Panel")))
        );
    }

    /// `local Panel = FindMetaTable("Panel")` extends the class the string
    /// names, and naming the local after that class must not change where the
    /// method lands. TARDIS writes exactly this in `cl_3d2dvgui.lua`, and the
    /// method went missing while the same shape under a different local name
    /// resolved.
    #[test]
    fn meta_table_local_named_after_its_class_still_extends_it() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.def_file(
            "annotations/meta.lua",
            r#"
            ---@meta
            ---@class Panel
            ---@class DPanel : Panel

            ---@generic T : table
            ---@param metaName `T`
            ---@return (definition) T
            function FindMetaTable(metaName) end

            ---@generic T, T1
            ---@param expression T
            ---@param ... T1...
            ---@return std.NotNull<T>, T1...
            ---@[return_alias(0)]
            function _G.assert(expression, ...) end
            "#,
        );
        ws.def_file(
            "lua/autorun/meta-extend.lua",
            r#"
            local meta = FindMetaTable("Panel")
            function meta:ViaOtherName() end

            local Panel = FindMetaTable("Panel")
            function Panel:ViaOwnName() end

            local Asserted = assert(FindMetaTable("Panel"))
            function Asserted:ViaAssert() end
            "#,
        );

        let members = ws
            .analysis
            .compilation
            .get_db()
            .get_member_index()
            .get_members(&crate::LuaMemberOwner::Type(crate::LuaTypeDeclId::global(
                "Panel",
            )))
            .map(|members| {
                members
                    .iter()
                    .map(|member| format!("{:?}", member.get_key()))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();

        assert_that!(
            members,
            all![
                contains(eq(&"Name(\"ViaOtherName\")".to_string())),
                contains(eq(&"Name(\"ViaOwnName\")".to_string())),
                contains(eq(&"Name(\"ViaAssert\")".to_string()))
            ]
        );
    }

    fn last_name_expr(ws: &VirtualWorkspace, file_id: FileId, name: &str) -> LuaNameExpr {
        ws.analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_syntax_tree(&file_id)
            .expect("expected syntax tree")
            .get_chunk_node()
            .descendants::<LuaNameExpr>()
            .filter(|name_expr| name_expr.get_name_text().as_deref() == Some(name))
            .last()
            .expect("expected name expression")
    }

    fn referenced_decl<'a>(
        ws: &'a VirtualWorkspace,
        file_id: FileId,
        name_expr: &LuaNameExpr,
    ) -> Option<&'a LuaDecl> {
        let db = ws.analysis.compilation.get_db();
        let decl_id = db
            .get_reference_index()
            .get_local_reference(&file_id)?
            .get_decl_id(&name_expr.get_range())?;
        db.get_decl_index().get_decl(&decl_id)
    }

    /// A schema file's `SCHEMA` and `Schema` singleton seeds sit at chunk
    /// offsets 0 and 1, ahead of the file body, which also starts at 0 when
    /// the first statement opens the file (Helix `schema/classes/sh_citizen.lua`).
    #[test]
    fn schema_file_opening_with_a_statement_resolves_its_first_global() {
        let mut ws = VirtualWorkspace::new();
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        let content = "CLASS_CITIZEN = 1\nlocal citizen = CLASS_CITIZEN\n";
        let file_id = ws.def_file(
            "gamemodes/helix-hl2rp/schema/classes/sh_citizen.lua",
            content,
        );

        let alias_seed = ws
            .analysis
            .compilation
            .get_db()
            .get_decl_index()
            .get_decl_tree(&file_id)
            .expect("expected decl tree")
            .find_local_decl("Schema", TextSize::of(content))
            .map(|decl| u32::from(decl.get_position()));
        assert_that!(alias_seed, some(eq(1)));

        let citizen_use = last_name_expr(&ws, file_id, "CLASS_CITIZEN");
        let resolved =
            referenced_decl(&ws, file_id, &citizen_use).map(|decl| u32::from(decl.get_position()));
        assert_that!(resolved, some(eq(0)));
    }

    #[test]
    fn a_local_keeps_its_name_after_a_global_table_write_of_it() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        let file_id = ws.def(
            "local PLUGIN = {}
_G.PLUGIN = PLUGIN
local copy = PLUGIN
",
        );

        let plugin_use = last_name_expr(&ws, file_id, "PLUGIN");
        let resolved = referenced_decl(&ws, file_id, &plugin_use).map(LuaDecl::is_local);
        assert_that!(resolved, some(eq(true)));
    }

    /// Assignment targets file their global declarations when the statement is
    /// entered, before the walk reaches a closure nested in an earlier target,
    /// so the statement scope lists `a` and `b` ahead of that closure's scope.
    #[test]
    fn closure_in_an_assignment_target_resolves_its_own_parameter() {
        let mut ws = VirtualWorkspace::new();
        let file_id = ws.def("local t = {}\nt[function(p) return p end], a, b = 1, 2, 3\n");

        let (vars, _) = ws
            .get_node::<LuaAssignStat>(file_id)
            .get_var_and_expr_list();
        assert_that!(vars.len(), eq(3));

        let param_use = last_name_expr(&ws, file_id, "p");
        let resolved = referenced_decl(&ws, file_id, &param_use).map(|decl| decl.is_param());
        assert_that!(resolved, some(eq(true)));
    }

    const FALLBACK_CYCLE_ANNOTATIONS: &str = r#"
        ---@meta
        ---@class CycleVector
        ---@field [integer] number
        ---@class CycleColor
        ---@field r number
        cycle_render = {}
        ---@param pos CycleVector
        function cycle_render.DrawSphere(pos) end
        ---@param from CycleVector
        ---@param to CycleVector
        function cycle_render.DrawLine(from, to) end
        ---@param col CycleColor
        function cycle_render.UseColor(col) end
        ---@return unknown
        function cycle_unknown() end
    "#;
    const FALLBACK_CYCLE_FILE: &str = "lua/autorun/fallback-cycle.lua";
    const FALLBACK_CYCLE_SOURCE: &str = r#"
        local pos = cycle_unknown()
        local seatedPos = pos + cycle_unknown()
        local col = cycle_unknown()
        cycle_render.DrawSphere(pos)
        cycle_render.DrawLine(pos, seatedPos)
        cycle_render.UseColor(col)
        local shadow
        pos, shadow = seatedPos, col.r
        pos[1] = pos[1] + 1
    "#;

    fn fallback_cycle_workspace() -> (VirtualWorkspace, FileId) {
        let mut ws = VirtualWorkspace::new();
        ws.def_file("annotations/fallback-cycle.lua", FALLBACK_CYCLE_ANNOTATIONS);
        let file_id = ws.def_file(FALLBACK_CYCLE_FILE, FALLBACK_CYCLE_SOURCE);
        (ws, file_id)
    }

    /// Locals guessed from their uses can write each other under the fallback.
    /// Those writes must stay under the guess instead of becoming independent
    /// statement results that retract it and start the guess again. The guess
    /// takes two evaluations to settle, and its loop settles twice: on the way,
    /// then from nothing.
    #[test]
    fn locals_that_write_each_other_under_a_fallback_settle_without_retracting_it() {
        let (ws, file_id) = fallback_cycle_workspace();
        let expected = LuaType::Ref(crate::LuaTypeDeclId::global("CycleVector"));
        assert_eq!(ws.local_ty(file_id, "pos"), expected);
        assert_eq!(ws.local_ty(file_id, "seatedPos"), expected);
        assert_eq!(
            ws.local_ty(file_id, "col"),
            LuaType::Ref(crate::LuaTypeDeclId::global("CycleColor"))
        );
        assert_eq!(ws.local_ty(file_id, "shadow"), LuaType::Number);
        let fallback_evals = ws
            .analysis
            .compilation
            .last_stats()
            .evaluations(crate::db_index::derivation::DerivationKind::LocalFallbacks);
        assert!(
            fallback_evals <= 4,
            "local fallbacks must settle without oscillating, got {fallback_evals} evaluations"
        );
        assert!(ws.stale_derivations().is_empty());
        assert!(ws.phantom_derivations().is_empty());
    }

    /// Breaking the fallback feedback cycle by an edit and restoring it again
    /// settles to what a cold build of each text has.
    #[test]
    fn editing_the_fallback_feedback_cycle_matches_a_cold_build() {
        let broken = FALLBACK_CYCLE_SOURCE.replace(
            "pos, shadow = seatedPos, col.r",
            "pos, shadow = cycle_unknown(), col.r",
        );
        assert_ne!(broken, FALLBACK_CYCLE_SOURCE);
        let mut warm = fallback_cycle_workspace();
        let file_id = warm.1;

        let mut cold_broken = VirtualWorkspace::new();
        cold_broken.def_file("annotations/fallback-cycle.lua", FALLBACK_CYCLE_ANNOTATIONS);
        cold_broken.def_file(FALLBACK_CYCLE_FILE, &broken);
        warm.0.def_file(FALLBACK_CYCLE_FILE, &broken);
        assert_eq!(warm.0.settled_digest(), cold_broken.settled_digest());
        assert!(warm.0.stale_derivations().is_empty());
        assert!(warm.0.phantom_derivations().is_empty());

        let mut cold_restored = VirtualWorkspace::new();
        cold_restored.def_file("annotations/fallback-cycle.lua", FALLBACK_CYCLE_ANNOTATIONS);
        cold_restored.def_file(FALLBACK_CYCLE_FILE, FALLBACK_CYCLE_SOURCE);
        warm.0.def_file(FALLBACK_CYCLE_FILE, FALLBACK_CYCLE_SOURCE);
        assert_eq!(warm.0.settled_digest(), cold_restored.settled_digest());
        assert_eq!(
            warm.0.local_ty(file_id, "pos"),
            LuaType::Ref(crate::LuaTypeDeclId::global("CycleVector"))
        );
        assert_eq!(warm.0.local_ty(file_id, "shadow"), LuaType::Number);
        assert!(warm.0.stale_derivations().is_empty());
        assert!(warm.0.phantom_derivations().is_empty());
    }

    /// A multi-assignment where one right-hand side reads a covered local's
    /// fallback and another independently produces the same concrete type.
    /// Withdrawing the contextual call must leave the independent evidence
    /// standing, matching a cold build of the same text.
    #[test]
    fn multi_assignment_independent_rhs_survives_contextual_call_withdrawal() {
        const ANNOTATIONS: &str = r#"
            ---@meta
            ---@class DiscVector
            ---@field [integer] number
            disc_render = {}
            ---@param pos DiscVector
            function disc_render.DrawSphere(pos) end
            ---@param pos DiscVector
            function disc_render.DrawLine(pos) end
            ---@return DiscVector
            function disc_get_vector() end
            ---@return unknown
            function disc_unknown() end
        "#;
        const FILE: &str = "lua/autorun/disc.lua";
        const WITH_CALL: &str = r#"
            local a = disc_unknown()
            local b = disc_unknown()
            disc_render.DrawSphere(a)
            disc_render.DrawLine(b)
            a, b = b, disc_get_vector()
        "#;
        const WITHOUT_CALL: &str = r#"
            local a = disc_unknown()
            local b = disc_unknown()
            disc_render.DrawSphere(a)
            a, b = b, disc_get_vector()
        "#;
        let expected = LuaType::Ref(crate::LuaTypeDeclId::global("DiscVector"));

        // While the contextual call is active, both locals settle to the
        // guessed type and the run converges.
        let mut warm = VirtualWorkspace::new();
        warm.def_file("annotations/disc.lua", ANNOTATIONS);
        let file_id = warm.def_file(FILE, WITH_CALL);
        assert_eq!(warm.local_ty(file_id, "a"), expected);
        assert_eq!(warm.local_ty(file_id, "b"), expected);
        assert!(warm.stale_derivations().is_empty());
        assert!(warm.phantom_derivations().is_empty());

        // Withdrawing the contextual call: `b` keeps DiscVector from the
        // independent `disc_get_vector()` right-hand side, and the warm build
        // matches a cold build of the same text.
        warm.def_file(FILE, WITHOUT_CALL);
        let mut cold = VirtualWorkspace::new();
        cold.def_file("annotations/disc.lua", ANNOTATIONS);
        let cold_file = cold.def_file(FILE, WITHOUT_CALL);
        assert_eq!(warm.local_ty(file_id, "b"), expected);
        assert_eq!(cold.local_ty(cold_file, "b"), expected);
        assert_eq!(warm.settled_digest(), cold.settled_digest());
        assert!(warm.stale_derivations().is_empty());
        assert!(warm.phantom_derivations().is_empty());
    }
}
