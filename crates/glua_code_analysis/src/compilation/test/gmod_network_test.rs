#[cfg(test)]
mod test {
    use crate::{Emmyrc, GmodRealm, NetReceiveFlow, NetSendFlow, VirtualWorkspace};
    use googletest::prelude::*;

    fn set_gmod_enabled(ws: &mut VirtualWorkspace) {
        let mut emmyrc = Emmyrc::default();
        emmyrc.gmod.enabled = true;
        ws.update_emmyrc(emmyrc);
        // Net ops are recognized through signature metadata, so the annotated
        // builtins must be present or no flows are collected at all.
        ws.def_gmod_call_arg_builtins();
    }

    /// Ops are identified by their annotated wire format now, not by a closed
    /// enum, so assertions compare the wire format strings. Direction is implied
    /// by which side of the flow the op came from.
    fn send_op_kinds(flow: &NetSendFlow) -> Vec<String> {
        flow.writes
            .iter()
            .map(|entry| entry.op.wire_format.to_string())
            .collect()
    }

    fn receive_op_kinds(flow: &NetReceiveFlow) -> Vec<String> {
        flow.reads
            .iter()
            .map(|entry| entry.op.wire_format.to_string())
            .collect()
    }

    #[gtest]
    fn protected_payload_calls_run_after_arguments_and_skip_the_error_handler() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        set_gmod_enabled(&mut ws);
        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_protected.lua",
            r#"
            local function write() net.WriteString("data") end
            net.Start("Reply")
            pcall(write, net.WriteEntity(ent))
            net.Broadcast()

            net.Receive("Request", function()
                net.ReadEntity()
                xpcall(function() net.ReadBool() end, function() net.ReadInt(8) end)
                local pcall = function() end
                pcall(function() net.ReadString() end)
            end)
            "#,
        );
        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .unwrap();
        assert_eq!(send_op_kinds(&data.send_flows[0]), ["entity", "string"]);
        assert_eq!(receive_op_kinds(&data.receive_flows[0]), ["entity", "bool"]);
    }

    #[gtest]
    fn test_basic_send_flow_extraction() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_send.lua",
            r#"
            net.Start("MyMessage")
            net.WriteEntity(ent)
            net.WriteString("hello")
            net.WriteInt(42)
            net.Broadcast()
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        assert_that!(data.send_flows.len(), eq(1usize));
        expect_that!(data.receive_flows.len(), eq(0usize));

        let flow = &data.send_flows[0];
        assert_that!(flow.message_name.as_str(), eq("MyMessage"));
        assert_that!(flow.send_kind.receiver_realm, eq(GmodRealm::Client));
        assert_that!(flow.send_kind.target_arg_idx, none());
        assert_that!(flow.send_display_name.as_str(), eq("net.Broadcast"));
        assert_that!(flow.is_wrapped, eq(false));
        assert_that!(
            send_op_kinds(flow),
            eq(&vec![
                "entity".to_string(),
                "string".to_string(),
                "int".to_string(),
            ])
        );
    }

    #[gtest]
    fn test_receive_flow_extraction() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_receive.lua",
            r#"
            net.Receive("MyMessage", function()
                local ent = net.ReadEntity()
                local str = net.ReadString()
                local num = net.ReadInt()
            end)
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        assert_that!(data.receive_flows.len(), eq(1usize));
        expect_that!(data.send_flows.len(), eq(0usize));

        let flow = &data.receive_flows[0];
        assert_that!(flow.message_name.as_str(), eq("MyMessage"));
        assert_that!(
            receive_op_kinds(flow),
            eq(&vec![
                "entity".to_string(),
                "string".to_string(),
                "int".to_string(),
            ])
        );
    }

    #[gtest]
    fn test_multiple_messages_in_one_file() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_multi.lua",
            r#"
            net.Start("MsgA")
            net.WriteString("hello")
            net.Send(ply)

            net.Start("MsgB")
            net.WriteBool(true)
            net.WriteFloat(3.14)
            net.SendToServer()
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        assert_that!(data.send_flows.len(), eq(2usize));
        expect_that!(data.receive_flows.len(), eq(0usize));

        let flow_a = &data.send_flows[0];
        assert_that!(flow_a.message_name.as_str(), eq("MsgA"));
        assert_that!(flow_a.send_kind.receiver_realm, eq(GmodRealm::Client));
        assert_that!(flow_a.send_display_name.as_str(), eq("net.Send"));
        assert_that!(send_op_kinds(flow_a), eq(&vec!["string".to_string()]));

        let flow_b = &data.send_flows[1];
        assert_that!(flow_b.message_name.as_str(), eq("MsgB"));
        assert_that!(flow_b.send_kind.receiver_realm, eq(GmodRealm::Server));
        assert_that!(flow_b.send_display_name.as_str(), eq("net.SendToServer"));
        assert_that!(
            send_op_kinds(flow_b),
            eq(&vec!["bool".to_string(), "float".to_string()])
        );
    }

    #[gtest]
    fn test_extended_send_methods_are_recognized() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_send_kinds.lua",
            r#"
            net.Start("A")
            net.WriteString("x")
            net.SendOmit(ply)

            net.Start("B")
            net.WriteString("y")
            net.SendPAS(Vector(0,0,0))

            net.Start("C")
            net.WriteString("z")
            net.SendPVS(Vector(0,0,0))

            net.Start("D")
            net.WriteString("w")
            net.Broadcast()

            net.Start("E")
            net.WriteString("u")
            net.SendToServer()
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        assert_that!(data.send_flows.len(), eq(5usize));
        let names: Vec<String> = data
            .send_flows
            .iter()
            .map(|f| f.send_display_name.to_string())
            .collect();
        assert_that!(
            names,
            eq(&vec![
                "net.SendOmit".to_string(),
                "net.SendPAS".to_string(),
                "net.SendPVS".to_string(),
                "net.Broadcast".to_string(),
                "net.SendToServer".to_string(),
            ])
        );
        let realms: Vec<GmodRealm> = data
            .send_flows
            .iter()
            .map(|f| f.send_kind.receiver_realm)
            .collect();
        assert_that!(
            realms,
            eq(&vec![
                GmodRealm::Client,
                GmodRealm::Client,
                GmodRealm::Client,
                GmodRealm::Client,
                GmodRealm::Server,
            ])
        );
    }

    #[gtest]
    fn test_send_flow_includes_writes_inside_control_flow_blocks() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_send_control_flow.lua",
            r#"
            net.Start("Msg")
            net.WriteUInt(1, 8)
            net.WriteString("name")
            if ( true ) then
                for _, wsid in ipairs({ "123" }) do
                    net.WriteString(wsid)
                end
            end
            net.WriteBool(true)
            net.Broadcast()
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        assert_that!(data.send_flows.len(), eq(1usize));
        let flow = &data.send_flows[0];
        assert_that!(
            send_op_kinds(flow),
            eq(&vec![
                "uint".to_string(),
                "string".to_string(),
                "string".to_string(),
                "bool".to_string(),
            ])
        );
    }

    #[gtest]
    fn test_nested_closure_reads_are_not_included_in_parent_callback() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_nested.lua",
            r#"
            net.Receive("Clean", function()
                local x = net.ReadInt()
                local fn = function()
                    net.ReadString()
                end
            end)
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        assert_that!(data.receive_flows.len(), eq(1usize));
        let flow = &data.receive_flows[0];
        assert_that!(flow.message_name.as_str(), eq("Clean"));
        assert_that!(receive_op_kinds(flow), eq(&vec!["int".to_string()]));
    }

    #[gtest]
    fn test_dynamic_message_names_are_skipped() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_dynamic.lua",
            r#"
            local msg = "dynamic"
            net.Start(msg)
            net.WriteString("test")
            net.Broadcast()
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id);

        assert!(
            data.is_none_or(|data| { data.send_flows.is_empty() && data.receive_flows.is_empty() })
        );
    }

    #[gtest]
    fn test_incomplete_send_flow_without_endpoint_is_not_recorded() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_incomplete.lua",
            r#"
            net.Start("Incomplete")
            net.WriteString("hello")
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id);

        assert!(
            data.is_none_or(|data| { data.send_flows.is_empty() && data.receive_flows.is_empty() })
        );
    }

    #[gtest]
    fn test_wrapped_send_flow_stub_is_recorded_for_function_body_start_without_send() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_wrapped_stub.lua",
            r#"
            function Glide.StartCommand(id)
                net.Start("glide.command")
                net.WriteUInt(id, 8)
            end

            Glide.StartCommand(1)
            net.Send(Entity(1))
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        let wrapped_flows: Vec<_> = data
            .send_flows
            .iter()
            .filter(|flow| flow.message_name == "glide.command" && flow.is_wrapped)
            .collect();

        assert_that!(wrapped_flows.len(), ge(1usize));
        let wrapped_flow = wrapped_flows[0];
        assert_that!(wrapped_flow.writes.len(), eq(0usize));
        // Wrapped stubs record a placeholder realm; only counterpart presence
        // is meaningful for them, so assert the flag rather than the realm.
        assert_that!(wrapped_flow.is_wrapped, eq(true));
        assert_that!(wrapped_flow.send_range, eq(wrapped_flow.start_range));
    }

    #[test]
    fn network_flows_follow_cross_file_alias_edit_delete_and_reopen() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        let alias_path = "addons/mytest/lua/autorun/server/a_alias.lua";
        let alias_id = ws.def_file(alias_path, "WritePayload = net.WriteString");
        let sender_id = ws.def_file(
            "addons/mytest/lua/autorun/server/b_sender.lua",
            "net.Start(\"AliasMessage\")\nWritePayload(1)\nnet.Broadcast()",
        );
        let writes = |ws: &VirtualWorkspace| {
            ws.analysis
                .compilation
                .get_db()
                .get_gmod_network_index()
                .get_file_data(sender_id)
                .into_iter()
                .flat_map(|data| &data.send_flows)
                .flat_map(send_op_kinds)
                .collect::<Vec<_>>()
        };
        assert_eq!(writes(&ws), vec!["string"]);

        let alias_uri = ws.virtual_url_generator.new_uri(alias_path);
        ws.analysis
            .update_file_text_only(&alias_uri, "WritePayload = net.WriteBool".into());
        ws.analysis.reindex_files(vec![alias_id]);
        assert_eq!(writes(&ws), vec!["bool"]);
        let incremental = writes(&ws);
        ws.analysis.reindex();
        assert_eq!(writes(&ws), incremental);

        ws.analysis.update_file_by_uri(&alias_uri, None);
        ws.analysis.reindex_files(vec![alias_id]);
        assert!(writes(&ws).is_empty());

        let reopened_id = ws.def_file(alias_path, "WritePayload = net.WriteString");
        ws.analysis.reindex_files(vec![reopened_id]);
        assert_eq!(writes(&ws), vec!["string"]);
    }

    #[gtest]
    fn test_send_flow_through_two_local_wrapper_levels() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);

        let file_id = ws.def_file(
            "addons/mytest/lua/autorun/server/net_local_chain.lua",
            r#"
            local function fwd(name)
                net.Start(name)
                net.WriteString("payload")
                net.Broadcast()
            end

            local function api(name)
                fwd(name)
            end

            api("ChainedMessage")
            "#,
        );

        let data = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file_id)
            .expect("expected network data");

        let chained: Vec<_> = data
            .send_flows
            .iter()
            .filter(|flow| flow.message_name == "ChainedMessage")
            .collect();

        assert_that!(chained.len(), ge(1usize));
        assert_that!(send_op_kinds(chained[0]), eq(&vec!["string".to_string()]));
    }

    /// What the net derivations of `file_id`'s calls read, as keys.
    fn net_reads(
        db: &crate::DbIndex,
        file_id: crate::FileId,
    ) -> Vec<crate::db_index::derivation::FactKey> {
        use crate::db_index::derivation::DerivationKind;
        db.reader_graph()
            .derivations_of_file(file_id)
            .filter(|id| matches!(id.kind, DerivationKind::NetCall | DerivationKind::NetFlows))
            .flat_map(|id| db.reader_graph().reads_of(id).cloned())
            .collect()
    }

    #[gtest]
    fn a_files_network_flows_read_only_its_own_helper_call_sites() {
        use crate::db_index::derivation::FactKey;

        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/client/helpers.lua",
            r#"
            function SendPing()
                net.Start("Ping")
                net.SendToServer()
            end
            "#,
        );
        let caller = ws.def_file(
            "addons/mytest/lua/autorun/client/caller.lua",
            r#"
            SendPing()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/other.lua",
            r#"
            SendPing()
            "#,
        );

        let workspace_wide = net_reads(ws.get_db_mut(), caller)
            .into_iter()
            .filter(|key| matches!(key, FactKey::ReferencesByName(_)))
            .collect::<Vec<_>>();
        expect_that!(workspace_wide, is_empty());
    }

    #[gtest]
    fn a_files_network_reads_do_not_grow_with_the_workspace_helper_names() {
        let network_reads = |helper_count: usize| {
            let mut ws = VirtualWorkspace::new();
            set_gmod_enabled(&mut ws);
            let helpers = (0..helper_count)
                .map(|i| {
                    format!(
                        "function SendPing{i}()
    net.Start(\"Ping{i}\")
    net.SendToServer()
end
"
                    )
                })
                .collect::<String>();
            ws.def_file("addons/mytest/lua/autorun/client/helpers.lua", &helpers);
            let caller = ws.def_file(
                "addons/mytest/lua/autorun/client/caller.lua",
                "SendPing0()
",
            );
            net_reads(ws.get_db_mut(), caller).len()
        };

        expect_that!(network_reads(40), eq(network_reads(5)));
    }

    #[gtest]
    fn net_helper_names_follow_wrappers_through_files_locals_and_edits() {
        const HELPERS: &str = "addons/mytest/lua/autorun/server/helpers.lua";
        const WRAPPER: &str = "addons/mytest/lua/autorun/server/wrapper.lua";
        const CALLER: &str = "addons/mytest/lua/autorun/server/caller.lua";
        let helpers = "function SendPing()
    net.Start(\"Ping\")
    net.SendToServer()
end
";
        let wrapper = "local function send() SendPing() end
local relay = function() timer.Simple(0, function() send() end) end
function Wrap() relay() end
";
        let caller = "MyLib = { Outer = function() Wrap() end }
function MyLib:Other() print(\"nothing\") end
";
        let names = |ws: &VirtualWorkspace| {
            let network = ws.analysis.compilation.get_db().get_gmod_network_index();
            ["SendPing", "send", "relay", "Wrap", "Outer", "Other"]
                .into_iter()
                .filter(|name| network.is_helper_name(name))
                .collect::<Vec<_>>()
        };
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_files(vec![
            (HELPERS, helpers),
            (WRAPPER, wrapper),
            (CALLER, caller),
        ]);
        let every_wrapper = vec!["SendPing", "send", "relay", "Wrap", "Outer"];
        expect_that!(names(&ws), eq(&every_wrapper));

        ws.def_file(WRAPPER, &wrapper.replace("send() end)", "end)"));
        expect_that!(names(&ws), eq(&vec!["SendPing", "send"]));

        ws.def_file(WRAPPER, wrapper);
        expect_that!(names(&ws), eq(&every_wrapper));

        let uri = ws.virtual_url_generator.new_uri(HELPERS);
        ws.analysis.remove_file_by_uri(&uri);
        expect_that!(names(&ws), is_empty());

        ws.def_file(HELPERS, helpers);
        expect_that!(names(&ws), eq(&every_wrapper));
    }

    /// Names that only reach a net operation through each other are not
    /// helpers, and a name one file stops leading to is still one while
    /// another file leads to it.
    #[gtest]
    fn a_helper_name_leaves_with_its_last_way_to_a_net_operation() {
        const FIRST: &str = "addons/mytest/lua/autorun/server/first.lua";
        const SECOND: &str = "addons/mytest/lua/autorun/server/second.lua";
        let sending = "function Relay(again)
    net.Start(\"Ping\")
    if again then Bounce() end
end
";
        let quiet = "function Relay(again)
    if again then Bounce() end
end
";
        let names = |ws: &VirtualWorkspace| {
            let network = ws.analysis.compilation.get_db().get_gmod_network_index();
            ["Relay", "Bounce", "Notify"]
                .into_iter()
                .filter(|name| network.is_helper_name(name))
                .collect::<Vec<_>>()
        };
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_files(vec![
            (FIRST, sending),
            (
                SECOND,
                "function Bounce() Relay() end
function Notify() Bounce() end
",
            ),
        ]);
        expect_that!(names(&ws), eq(&vec!["Relay", "Bounce", "Notify"]));

        ws.def_file(FIRST, quiet);
        expect_that!(names(&ws), is_empty());

        ws.def_file(
            SECOND,
            "function Bounce() net.Start(\"Pong\") end
function Notify() Bounce() end
",
        );
        expect_that!(names(&ws), eq(&vec!["Relay", "Bounce", "Notify"]));

        ws.def_file(FIRST, sending);
        ws.def_file(
            SECOND,
            "function Bounce() end
function Notify() Relay() end
",
        );
        expect_that!(names(&ws), eq(&vec!["Relay", "Notify"]));
    }

    fn define_send_ping_helper(ws: &mut VirtualWorkspace) -> crate::FileId {
        ws.def_file(
            "addons/mytest/lua/autorun/server/helpers.lua",
            r#"
            function SendPing(target)
                net.Start("Ping")
                net.WriteString("payload")
                net.Send(target)
            end
            "#,
        )
    }

    #[gtest]
    fn a_callers_network_flows_read_the_helpers_summary_not_its_body() {
        use crate::db_index::derivation::FactKey;

        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        let helpers = define_send_ping_helper(&mut ws);
        let caller = ws.def_file(
            "addons/mytest/lua/autorun/server/caller.lua",
            "SendPing(ply)\n",
        );

        let db = ws.get_db_mut();
        let flows = db
            .get_gmod_network_index()
            .get_file_data(caller)
            .expect("the caller has network data")
            .send_flows
            .clone();
        assert_that!(flows.len(), eq(1usize));
        expect_that!(flows[0].message_name, eq("Ping"));
        expect_that!(send_op_kinds(&flows[0]), eq(&vec!["string".to_string()]));
        expect_that!(
            flows[0].materialized_from.map(|origin| origin.file_id),
            some(eq(helpers))
        );

        let reads = net_reads(db, caller);
        expect_that!(
            reads
                .iter()
                .any(|key| matches!(key, FactKey::NetHelper(site) if site.file_id == helpers)),
            eq(true)
        );
        expect_that!(
            reads
                .iter()
                .any(|key| matches!(key, FactKey::NetCall(body) if body.file_id == helpers)),
            eq(false)
        );
        expect_that!(reads.contains(&FactKey::FileText(helpers)), eq(false));
    }

    #[gtest]
    fn reindexing_a_caller_does_not_reanalyse_the_helper_body() {
        use crate::db_index::derivation::DerivationKind;

        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        define_send_ping_helper(&mut ws);
        for i in 0..3 {
            ws.def_file(
                &format!("addons/mytest/lua/autorun/server/caller{i}.lua"),
                "SendPing(ply)\n",
            );
        }
        let caller_path = "addons/mytest/lua/autorun/server/caller0.lua";
        let caller = ws.def_file(caller_path, "SendPing(ply)\nSendPing(ply)\n");

        let stats = ws.analysis.compilation.last_stats();
        expect_that!(stats.evaluations(DerivationKind::NetHelper), eq(0));
        expect_that!(stats.evaluations(DerivationKind::NetCall), eq(1));
        let flows = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(caller)
            .expect("the caller has network data")
            .send_flows
            .len();
        expect_that!(flows, eq(2usize));
    }

    #[gtest]
    fn unused_callback_does_not_suppress_duplicate_helper_writes() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        let file = ws.def_file(
            "addons/mytest/lua/autorun/server/unused_cb.lua",
            r#"
local function Ignore(cb)
    local _ = cb
end

local WriteTwice

local function WriteOne()
    net.WriteString("x")
    Ignore(WriteTwice)
end

WriteTwice = function()
    WriteOne()
    WriteOne()
end

net.Start("Twice")
WriteTwice()
net.Send(ply)
"#,
        );

        let flows = ws
            .get_db_mut()
            .get_gmod_network_index()
            .get_file_data(file)
            .expect("file has network data")
            .send_flows
            .clone();
        assert_that!(flows.len(), eq(1usize));
        expect_that!(flows[0].message_name, eq("Twice"));
        expect_that!(
            send_op_kinds(&flows[0]),
            eq(&vec!["string".to_string(), "string".to_string()])
        );
    }

    /// The call sites that register `message` in `text`, by source.
    fn receive_call_origins(ws: &VirtualWorkspace, text: &str, message: &str) -> Vec<String> {
        ws.analysis
            .compilation
            .get_db()
            .get_gmod_network_index()
            .get_receive_flows_for_message(message)
            .into_iter()
            .map(|(_, flow)| {
                let range = flow.receive_range;
                text[range.start().into()..range.end().into()].to_string()
            })
            .collect()
    }

    /// Each message stays at its own call site in either call order: entering
    /// `ReceiveB` from `ReceiveA` stops at the `ReceiveA` already open, while
    /// `ReceiveB` as a root closes the state cycle, so neither root's expansion
    /// answers for the other.
    #[gtest]
    fn a_recursive_receiver_pair_keeps_each_message_at_its_own_call_site() {
        const RECEIVERS: &str = "\
local function ReceiveA(name, forwarded)
    net.Receive(name, function() end)
    ReceiveB(forwarded)
end

function ReceiveB(forwarded)
    ReceiveA(forwarded, forwarded)
end

";

        let registrations = |calls: &str| {
            let mut ws = VirtualWorkspace::new();
            set_gmod_enabled(&mut ws);
            let text = [RECEIVERS, calls].concat();
            ws.def_file(
                "addons/mytest/lua/autorun/server/recursive_receive.lua",
                &text,
            );
            ["TriageA", "TriageB"].map(|message| receive_call_origins(&ws, &text, message))
        };

        let expected = [
            vec!["ReceiveA('TriageA', 'TriageB')".to_string()],
            vec!["ReceiveB('TriageB')".to_string()],
        ];
        for calls in [
            "ReceiveA('TriageA', 'TriageB')\nReceiveB('TriageB')\n",
            "ReceiveB('TriageB')\nReceiveA('TriageA', 'TriageB')\n",
        ] {
            assert_eq!(registrations(calls), expected, "call order {calls:?}");
        }
    }

    fn received(sends: &[&str], receive: &str, expr: &str) -> String {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        for (idx, send) in sends.iter().enumerate() {
            ws.def_file(
                &format!("addons/mytest/lua/autorun/server/send{idx}.lua"),
                &format!(
                    "util.AddNetworkString(\"Msg\")
{send}"
                ),
            );
        }
        ws.def_file("addons/mytest/lua/autorun/client/receive.lua", receive);
        let typ = ws.expr_ty(expr);
        ws.humanize_type(typ)
    }

    #[gtest]
    fn test_net_read_helper_shared_by_two_receivers_holds_both_payloads() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/send.lua",
            r#"
            util.AddNetworkString("MsgA")
            util.AddNetworkString("MsgB")
            net.Start("MsgA") net.WriteTable({ alpha = 1 }) net.Broadcast()
            net.Start("MsgB") net.WriteTable({ beta = "x" }) net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/receive.lua",
            r#"
            local function read_entry()
                return net.ReadTable()
            end
            net.Receive("MsgA", function() alpha = read_entry().alpha end)
            net.Receive("MsgB", function() beta = read_entry().beta end)
            "#,
        );
        let [alpha, beta] = ["alpha", "beta"].map(|name| {
            let typ = ws.expr_ty(name);
            ws.humanize_type(typ)
        });
        expect_that!((alpha.as_str(), beta.as_str()), eq(("1?", "\"x\"?")));
    }

    #[gtest]
    fn test_net_read_helper_a_receiver_without_senders_calls_keeps_its_type() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/send.lua",
            r#"
            util.AddNetworkString("MsgA")
            net.Start("MsgA") net.WriteTable({ alpha = 1 }) net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/receive.lua",
            r#"
            local function read_entry() return net.ReadTable() end
            net.Receive("MsgA", function() from_a = read_entry() end)
            net.Receive("MsgOther", function() from_other = read_entry() end)
            "#,
        );
        let typ = ws.expr_ty("from_a");
        expect_that!(ws.humanize_type(typ), eq("table"));
    }

    #[gtest]
    fn test_net_read_helper_follows_receivers_in_other_files() {
        const OTHER: &str = "addons/mytest/lua/autorun/client/cl_b.lua";
        let other = r#"
            net.Receive("MsgB", function() beta = SharedReadEntry().beta end)
            "#;
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/send.lua",
            r#"
            util.AddNetworkString("MsgA")
            util.AddNetworkString("MsgB")
            net.Start("MsgA") net.WriteTable({ alpha = 1 }) net.Broadcast()
            net.Start("MsgB") net.WriteTable({ beta = "x" }) net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/cl_a.lua",
            r#"
            function SharedReadEntry() return net.ReadTable() end
            net.Receive("MsgA", function() alpha = SharedReadEntry().alpha end)
            "#,
        );
        let alpha = |ws: &mut VirtualWorkspace| {
            let typ = ws.expr_ty("alpha");
            ws.humanize_type(typ)
        };
        let alone = alpha(&mut ws);
        ws.def_file(OTHER, other);
        let shared = alpha(&mut ws);
        let beta = ws.expr_ty("beta");
        let beta = ws.humanize_type(beta);
        ws.def_file(OTHER, "print(1)");
        let edited = alpha(&mut ws);
        ws.def_file(OTHER, other);
        let uri = ws.virtual_url_generator.new_uri(OTHER);
        ws.analysis.remove_file_by_uri(&uri);
        let deleted = alpha(&mut ws);

        expect_that!(
            [alone, shared, beta, edited, deleted],
            eq(&["1", "1?", "\"x\"?", "1", "1"].map(str::to_string))
        );
    }

    #[gtest]
    fn test_net_read_helper_reached_from_cross_file_named_callback_keeps_its_type() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/send.lua",
            r#"
            util.AddNetworkString("MsgA")
            util.AddNetworkString("MsgB")
            net.Start("MsgA") net.WriteTable({ alpha = 1 }) net.Broadcast()
            net.Start("MsgB") net.WriteTable({ beta = "x" }) net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/cl_a.lua",
            r#"
            function ReadEntry() return net.ReadTable() end
            net.Receive("MsgA", function() from_a = ReadEntry() end)
            "#,
        );
        let fb = ws.def_file(
            "addons/mytest/lua/autorun/client/cl_b.lua",
            r#"
            function HandleB()
                local data = ReadEntry()
                beta = data.beta
            end
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/cl_c.lua",
            r#"
            net.Receive("MsgB", HandleB)
            "#,
        );
        ws.analysis
            .diagnostic
            .enable_only(crate::DiagnosticCode::UndefinedField);
        let diagnostics = ws
            .analysis
            .diagnose_file(fb, tokio_util::sync::CancellationToken::new())
            .unwrap_or_default();
        expect_that!(diagnostics, is_empty());
        let from_a = ws.expr_ty("from_a");
        expect_that!(ws.humanize_type(from_a), eq("table"));
    }

    #[gtest]
    fn test_net_read_helper_reached_from_handler_table_keeps_its_type() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/send.lua",
            r#"
            util.AddNetworkString("MsgA")
            util.AddNetworkString("Router")
            util.AddNetworkString("Direct")
            net.Start("MsgA") net.WriteTable({ alpha = 1 }) net.Broadcast()
            net.Start("Router") net.WriteString("beta") net.WriteTable({ beta = "x" }) net.Broadcast()
            net.Start("Direct") net.WriteTable({ gamma = 9 }) net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/receive.lua",
            r#"
            local function read_entry() return net.ReadTable() end
            net.Receive("MsgA", function() from_a = read_entry() end)

            local handlers = {}
            handlers.beta = function() from_beta = read_entry() end
            handlers.other = function() from_other = net.ReadString() end
            net.Receive("Router", function()
                handlers[net.ReadString()]()
            end)

            net.Receive("Direct", function() from_direct = net.ReadTable().gamma end)
            "#,
        );
        let from_a = ws.expr_ty("from_a");
        let from_beta = ws.expr_ty("from_beta");
        let from_direct = ws.expr_ty("from_direct");
        expect_that!(ws.humanize_type(from_a), eq("table"));
        expect_that!(ws.humanize_type(from_beta), eq("table"));
        expect_that!(ws.humanize_type(from_direct), eq("9"));
    }

    #[gtest]
    fn test_net_read_holds_what_its_paired_write_sends() {
        let typ = received(
            &[r#"
            net.Start("Msg")
            net.WriteString("hi")
            net.WriteTable({ name = "door", count = 2 })
            net.Broadcast()
            "#],
            r#"
            net.Receive("Msg", function()
                local greeting = net.ReadString()
                local door = net.ReadTable()
                ret = door.count
            end)
            "#,
            "ret",
        );
        expect_that!(typ.as_str(), eq("2"));
    }

    #[gtest]
    fn test_net_read_known_local_send_wrapper_preserves_other_messages() {
        const DIRECT: &str = r#"net.Start("Msg") net.WriteTable({ count = 9 }) net.Broadcast()"#;
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;
        const WRAPPER: &str = r#"
            local function send(name)
                net.Start(name)
                net.WriteTable({ count = 4 })
                net.Broadcast()
            end
            send("Other")
        "#;
        expect_that!(received(&[DIRECT, WRAPPER], RECEIVE, "ret"), eq("9"));
    }

    #[gtest]
    fn test_net_read_unknown_local_send_wrapper_stays_conservative() {
        const DIRECT: &str = r#"net.Start("Msg") net.WriteTable({ count = 9 }) net.Broadcast()"#;
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable() end)"#;
        const WRAPPER: &str = r#"
            local function send(name)
                net.Start(name)
                net.WriteTable({ count = 4 })
                net.Broadcast()
            end
            send("Other")
            send(UnknownName)
        "#;
        expect_that!(received(&[DIRECT, WRAPPER], RECEIVE, "ret"), eq("table"));
    }

    #[gtest]
    fn test_net_read_does_not_copy_metatable_fallback_fields() {
        const RECEIVE: &str = r#"
            net.Receive("Msg", function()
                local payload = net.ReadTable()
                ret = payload.inherited
            end)
        "#;
        for writer in [
            r#"
            local prototype = { inherited = 9 }
            local payload = setmetatable({}, { __index = prototype })
            net.Start("Msg")
            net.WriteTable(payload)
            net.Broadcast()
            "#,
            r#"
            local prototype = { inherited = 9 }
            net.Start("Msg")
            net.WriteTable(setmetatable({}, { __index = prototype }))
            net.Broadcast()
            "#,
        ] {
            expect_that!(received(&[writer], RECEIVE, "ret"), not(eq("9")));
        }
    }

    #[gtest]
    fn test_net_review3_conditional_payload_fields_are_nullable() {
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;
        let send = |assign: &str| {
            let source = format!(
                r#"local payload = {{}}
                {assign}
                net.Start("Msg") net.WriteTable(payload) net.Broadcast()"#
            );
            received(&[&source], RECEIVE, "ret")
        };
        let conditional = send("if Flag then payload.count = 9 end");
        let unconditional = send("payload.count = 9");
        expect_that!(
            conditional.contains("nil") || conditional.ends_with('?'),
            eq(true),
            "{conditional}"
        );
        expect_that!(
            unconditional.contains("nil") || unconditional.ends_with('?'),
            eq(false)
        );
        expect_that!(conditional.contains(&unconditional), eq(true));

        // The same write is definite when it precedes the send in that branch.
        const SAME_BLOCK: &str = r#"
            local payload = {}
            if Flag then
                payload.count = 9
                net.Start("Msg") net.WriteTable(payload) net.Broadcast()
            end
        "#;
        expect_that!(
            received(&[SAME_BLOCK], RECEIVE, "ret"),
            eq(unconditional.as_str())
        );
    }

    #[gtest]
    fn test_net_payload_snapshot_excludes_writes_after_serialization() {
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;
        let send = |before: &str, after_write: &str, after_send: &str| {
            let source = format!(
                r#"local payload = {{ stable = true }}
                {before}
                net.Start("Msg")
                net.WriteTable(payload)
                {after_write}
                net.Broadcast()
                {after_send}"#
            );
            received(&[&source], RECEIVE, "ret")
        };

        let missing = send("", "", "");
        expect_that!(missing.as_str(), not(eq("9")));
        expect_that!(send("", "", "payload.count = 9"), eq(missing.as_str()));
        expect_that!(send("", "payload.count = 9", ""), eq(missing.as_str()));
        expect_that!(
            send("", "", "if Flag then payload.count = 9 end"),
            eq(missing.as_str())
        );

        expect_that!(send("payload.count = 9", "", ""), eq("9"));
        let conditional = send("if Flag then payload.count = 9 end", "", "");
        expect_that!(conditional.contains("9"), eq(true), "{conditional}");
        expect_that!(
            conditional.contains("nil") || conditional.ends_with('?'),
            eq(true),
            "{conditional}"
        );
        expect_that!(
            send("payload.count = 9", "", r#"payload.count = "local only""#),
            eq("9")
        );
    }

    #[gtest]
    fn test_net_payload_snapshot_excludes_later_writes_to_nested_literals() {
        const RECEIVE: &str =
            r#"net.Receive("Msg", function() ret = net.ReadTable().inner.count end)"#;
        let send = |inner: &str, before: &str, after: &str| {
            let source = format!(
                r#"local payload = {{ inner = {inner} }}
                {before}
                net.Start("Msg")
                net.WriteTable(payload)
                net.Broadcast()
                {after}"#
            );
            received(&[&source], RECEIVE, "ret")
        };
        let write = "payload.inner.count = 9";
        let missing = send("{}", "", "");
        expect_that!(missing.as_str(), not(contains_substring("9")));
        expect_that!(send("{}", "", write), eq(missing.as_str()));
        expect_that!(send("{}", write, ""), eq("9"));
        expect_that!(
            send("{ count = 9 }", "", "payload.inner.count = true"),
            eq("9")
        );
    }

    #[gtest]
    fn test_net_payload_snapshot_requires_execution_evidence_for_helper_writes() {
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;
        let helper = r#"
            local payload = {}
            local function fill()
                payload.count = 9
            end
            net.Start("Msg")
            net.WriteTable(payload)
            net.Broadcast()
        "#;
        let optional = received(&[helper], RECEIVE, "ret");
        expect_that!(
            optional.contains("nil") || optional.ends_with('?'),
            eq(true),
            "{optional}"
        );

        // A direct write still gives the receiver a required field.
        const DIRECT: &str = r#"
            local payload = {}
            payload.count = 9
            net.Start("Msg") net.WriteTable(payload) net.Broadcast()
        "#;
        expect_that!(received(&[DIRECT], RECEIVE, "ret"), eq("9"));
    }

    #[gtest]
    fn test_net_payload_snapshot_keeps_reused_loop_fields_optional() {
        const SEND: &str = r#"
            local payload = {}
            for i = 1, 2 do
                net.Start("Msg")
                net.WriteTable(payload)
                net.Broadcast()
                payload.count = 9
            end
        "#;
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;
        let typ = received(&[SEND], RECEIVE, "ret");
        expect_that!(typ.contains('9'), eq(true), "{typ}");
        expect_that!(typ.contains("nil") || typ.ends_with('?'), eq(true), "{typ}");
    }

    #[gtest]
    fn test_net_review3_nested_metatables_keep_only_raw_fields() {
        const EMPTY: &str = r#"
            local prototype = { inherited = 9 }
            net.Start("Msg")
            net.WriteTable(setmetatable(setmetatable({}, { __index = prototype }), {}))
            net.Broadcast()
        "#;
        const SEND: &str = r#"
            local prototype = { inherited = 9 }
            local inner = setmetatable({ count = 2 }, { __index = prototype })
            net.Start("Msg")
            net.WriteTable(setmetatable(inner, {}))
            net.Broadcast()
        "#;
        const RECEIVE: &str = r#"
            net.Receive("Msg", function()
                local payload = net.ReadTable()
                inherited = payload.inherited
                count = payload.count
            end)
        "#;
        expect_that!(received(&[EMPTY], RECEIVE, "inherited"), not(eq("9")));
        expect_that!(received(&[SEND], RECEIVE, "inherited"), not(eq("9")));
        expect_that!(received(&[SEND], RECEIVE, "count"), eq("2"));
    }

    #[gtest]
    fn test_net_review3_later_payload_requires_consistent_prefix_width() {
        const SEND: &str = r#"
            net.Start("Msg") net.WriteUInt(1, 8)
            net.WriteTable({ count = 9 }) net.Broadcast()
        "#;
        let receive = |bits: &str| {
            let source = format!(
                r#"net.Receive("Msg", function()
                    local _flags = net.ReadUInt({bits})
                    ret = net.ReadTable()
                end)"#
            );
            received(&[SEND], &source, "ret")
        };
        expect_that!(receive("16"), eq("table"));
        expect_that!(receive("Bits"), eq("table"));
        expect_that!(receive("8"), not(eq("table")));
    }

    #[gtest]
    fn test_net_review6_later_payload_requires_consistent_data_length() {
        let receive = |write_suffix: &str, read_length: &str| {
            let send = format!(
                r#"net.Start("Msg") net.WriteData("abc"{write_suffix})
                    net.WriteTable({{ count = 9 }}) net.Broadcast()"#
            );
            let recv = format!(
                r#"net.Receive("Msg", function()
                    local _prefix = net.ReadData({read_length})
                    ret = net.ReadTable()
                end)"#
            );
            received(&[&send], &recv, "ret")
        };
        expect_that!(receive(", 3", "1"), eq("table"));
        expect_that!(receive(", 3", "ReadLength"), eq("table"));
        expect_that!(receive(", WriteLength", "3"), eq("table"));
        expect_that!(receive("", "3"), eq("table"));
        expect_that!(receive(", 3", "3"), not(eq("table")));
    }

    #[gtest]
    fn test_net_read_copies_own_fields_of_metatable_backed_payload() {
        let typ = received(
            &[r#"
            local prototype = { count = 9 }
            local payload = setmetatable({ count = 2 }, { __index = prototype })
            net.Start("Msg")
            net.WriteTable(payload)
            net.Broadcast()
            "#],
            r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#,
            "ret",
        );
        expect_that!(typ.as_str(), eq("2"));
    }

    #[gtest]
    fn test_net_read_holds_what_every_sender_writes() {
        let typ = received(
            &[
                r#"
            net.Start("Msg")
            net.WriteTable({ count = 2 })
            net.Broadcast()
            "#,
                r#"
            net.Start("Msg")
            net.WriteTable({ count = "many" })
            net.Broadcast()
            "#,
            ],
            r#"
            net.Receive("Msg", function()
                ret = net.ReadTable().count
            end)
            "#,
            "ret",
        );
        expect_that!(typ.as_str(), eq(r#"("many"|2)"#));
    }

    #[gtest]
    fn test_net_read_keeps_its_annotation_when_a_write_is_not_known() {
        let unknown_value = received(
            &[r#"
            net.Start("Msg")
            net.WriteTable(SomethingElse)
            net.Broadcast()
            "#],
            r#"
            net.Receive("Msg", function()
                ret = net.ReadTable()
            end)
            "#,
            "ret",
        );
        let after_a_branch = received(
            &[r#"
            net.Start("Msg")
            if Flag then net.WriteString("x") end
            net.WriteTable({ count = 2 })
            net.Broadcast()
            "#],
            r#"
            net.Receive("Msg", function()
                if Flag then net.ReadString() end
                ret = net.ReadTable()
            end)
            "#,
            "ret",
        );
        expect_that!(
            (unknown_value.as_str(), after_a_branch.as_str()),
            eq(("table", "table"))
        );
    }

    #[gtest]
    fn test_net_read_on_the_server_keeps_its_annotation() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/receive.lua",
            r#"
            util.AddNetworkString("Msg")
            net.Receive("Msg", function(len, ply)
                local data = net.ReadTable()
                ret = data
            end)
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/send.lua",
            r#"
            net.Start("Msg")
            net.WriteTable({ count = 2 })
            net.SendToServer()
            "#,
        );
        let typ = ws.expr_ty("ret");
        expect_that!(ws.humanize_type(typ).as_str(), eq("table"));
    }

    #[gtest]
    fn test_net_read_of_a_table_receives_no_nil() {
        let typ = received(
            &[r#"
            ---@return { question: string }?
            local function make_payload() end
            net.Start("Msg")
            net.WriteTable(make_payload())
            net.Broadcast()
            "#],
            r#"
            net.Receive("Msg", function()
                ret = net.ReadTable().question
            end)
            "#,
            "ret",
        );
        expect_that!(typ.as_str(), eq("string"));
    }

    #[gtest]
    fn test_net_read_entity_keeps_the_written_subtype() {
        let typ = received(
            &[r#"
            ---@class Entity
            ---@class PayloadEntity: Entity

            ---@return PayloadEntity
            local function payload() end

            net.Start("Msg")
            net.WriteEntity(payload())
            net.Broadcast()
            "#],
            r#"
            net.Receive("Msg", function()
                ret = net.ReadEntity()
            end)
            "#,
            "ret",
        );
        expect_that!(typ.as_str(), eq("PayloadEntity"));
    }

    #[gtest]
    fn test_net_read_keeps_declared_type_when_wrapped_sender_exists() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/send.lua",
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            net.WriteTable({ known = 1 })
            net.Broadcast()

            local function send_any(payload)
                net.Start("Msg")
                net.WriteTable(payload)
            end
            send_any({})
            net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/receive.lua",
            r#"
            net.Receive("Msg", function()
                ret = net.ReadTable()
            end)
            "#,
        );
        let typ = ws.expr_ty("ret");
        expect_that!(ws.humanize_type(typ).as_str(), eq("table"));
    }
    #[gtest]
    fn test_net_read_retains_primitive_types_and_copies_nested_fields() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        let sender = ws.def_file(
            "addons/mytest/lua/autorun/server/send.lua",
            r#"
            net.Start("Msg")
            net.WriteString("greeting")
            net.WriteBool(true)
            net.WriteInt(40, 8)
            net.WriteType({ inner = { count = 9 } })
            net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/client/receive.lua",
            r#"
            net.Receive("Msg", function()
                greeting = net.ReadString()
                flag = net.ReadBool()
                amount = net.ReadInt(8)
                count = net.ReadType().inner.count
            end)
            "#,
        );

        for (expr, expected) in [
            ("greeting", "string"),
            ("flag", "boolean"),
            ("amount", "number"),
            ("count", "9"),
        ] {
            let typ = ws.expr_ty(expr);
            expect_that!(ws.humanize_type(typ), eq(expected));
        }
        let network = ws.get_db_mut().get_gmod_network_index();
        let writes = &network.get_file_data(sender).unwrap().send_flows[0].writes;
        expect_that!(
            writes[..3]
                .iter()
                .all(|write| network.write_value_type(write).is_none()),
            eq(true)
        );
        expect_that!(network.write_value_type(&writes[3]).is_some(), eq(true));
    }

    #[gtest]
    fn test_net_read_falls_back_if_another_sender_cannot_be_paired() {
        const KNOWN: &str = r#"net.Start("Msg") net.WriteTable({ count = 9 }) net.Broadcast()"#;
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable() end)"#;
        for other in [
            r#"net.Start("Msg") net.WriteString("incompatible") net.Broadcast()"#,
            r#"net.Start("Msg") net.WriteTable(Missing) net.Broadcast()"#,
            r#"net.Start(DynamicName) net.WriteTable({ count = 4 }) net.Broadcast()"#,
            r#"if Flag then net.Start(DynamicName) end net.Broadcast()"#,
        ] {
            expect_that!(received(&[KNOWN, other], RECEIVE, "ret"), eq("table"));
        }
    }

    #[gtest]
    fn test_net_read_keeps_roles_of_replaced_and_aliased_operations() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_files(vec![
            (
                "lua/includes/extensions/net.lua",
                r#"
                net.Receivers = {}
                function net.Receive(name, callback) net.Receivers[name] = callback end
                net.WriteBool = net.WriteBit
                "#,
            ),
            (
                "addons/mytest/lua/autorun/server/send.lua",
                r#"
                net.Start("Msg")
                net.WriteBool(true)
                net.WriteTable({ count = 3 })
                net.Broadcast()
                "#,
            ),
            (
                "addons/mytest/lua/autorun/client/receive.lua",
                r#"
                net.Receive("Msg", function()
                    local flag = net.ReadBool()
                    ret = net.ReadTable().count
                end)
                "#,
            ),
        ]);
        let typ = ws.expr_ty("ret");
        expect_that!(ws.humanize_type(typ), eq("3"));
    }

    #[gtest]
    fn test_net_read_cross_file_write_helper_tracks_edits_and_reopen() {
        const WRITER: &str = "addons/mytest/lua/autorun/server/payload.lua";
        const READER: &str = "addons/mytest/lua/autorun/client/reader.lua";
        const HELPER: &str = "function WritePayload() net.WriteTable({ count = 9 }) end";
        const RECEIVE: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;

        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_files(vec![
            (WRITER, HELPER),
            (READER, RECEIVE),
            (
                "addons/mytest/lua/autorun/server/send.lua",
                r#"net.Start("Msg") WritePayload() net.Broadcast()"#,
            ),
        ]);
        let read = |ws: &mut VirtualWorkspace| {
            let ty = ws.expr_ty("ret");
            ws.humanize_type(ty)
        };
        expect_that!(read(&mut ws), eq("9"));
        ws.def_file(WRITER, &format!("-- moved\n{}", HELPER.replace('9', "8")));
        expect_that!(read(&mut ws), eq("8"));
        ws.analysis
            .remove_file_by_uri(&ws.virtual_url_generator.new_uri(WRITER));
        expect_that!(read(&mut ws), not(eq("8")));
        ws.def_file(WRITER, HELPER);
        expect_that!(read(&mut ws), eq("9"));
        ws.analysis
            .remove_file_by_uri(&ws.virtual_url_generator.new_uri(READER));
        ws.def_file(READER, &format!("-- moved\n{RECEIVE}"));
        expect_that!(read(&mut ws), eq("9"));
    }

    const ORDER_SENDER: &str = "addons/mytest/lua/autorun/server/order_send.lua";
    const ORDER_RECEIVER: &str = "addons/mytest/lua/autorun/client/order_receive.lua";

    fn ordered_sender(table_first: bool, count: &str) -> String {
        let table = format!("net.WriteTable({{ count = {count} }})");
        let string = r#"net.WriteString("label")"#.to_string();
        let writes = if table_first {
            format!("{table}\n{string}")
        } else {
            format!("{string}\n{table}")
        };
        format!(
            "util.AddNetworkString(\"Order\")\nnet.Start(\"Order\")\n{writes}\nnet.Broadcast()\n"
        )
    }

    fn ordered_receiver(table_first: bool) -> String {
        let reads = if table_first {
            "local data = net.ReadTable()\nlocal label = net.ReadString()\nret = data.count"
        } else {
            "local label = net.ReadString()\nlocal data = net.ReadTable()\nret = data.count"
        };
        format!("net.Receive(\"Order\", function()\n{reads}\nend)\n")
    }

    #[gtest]
    fn test_shipped_unconstrained_table_return_accepts_wire_snapshot() {
        let check = |contract: &str| {
            let mut ws = VirtualWorkspace::new();
            set_gmod_enabled(&mut ws);
            let fixture = crate::GMOD_CALL_ARG_BUILTINS_FIXTURE.replacen(
                "---@return table\n---@[net_payload(\"read\", \"table\")]\nfunction net.ReadTable",
                &format!("---@return {contract}\n---@[net_payload(\"read\", \"table\")]\nfunction net.ReadTable"),
                1,
            );
            assert_ne!(fixture, crate::GMOD_CALL_ARG_BUILTINS_FIXTURE);
            ws.def_file("lua/includes/glua_ls_gmod_call_arg_builtins.lua", &fixture);
            ws.def_file(ORDER_SENDER, &ordered_sender(true, "2"));
            ws.def_file(ORDER_RECEIVER, &ordered_receiver(true));
            ws
        };
        let read = |ws: &mut VirtualWorkspace| {
            let ty = ws.expr_ty("ret");
            ws.humanize_type(ty)
        };
        let mut shipped = check("table<any, any>");
        expect_that!(read(&mut shipped), eq("2"));
        shipped.def_file(ORDER_SENDER, &ordered_sender(false, "3"));
        let out_of_order = read(&mut shipped);
        expect_that!(out_of_order != "2" && out_of_order != "3", eq(true));
        shipped.def_file(ORDER_RECEIVER, &ordered_receiver(false));
        expect_that!(read(&mut shipped), eq("3"));
        let mut strict = check("table<string, string>");
        expect_that!(read(&mut strict), not(eq("2")));
    }

    #[gtest]
    fn test_net_read_updates_and_retracts_with_changed_payload_order() {
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(ORDER_SENDER, &ordered_sender(true, "2"));
        ws.def_file(ORDER_RECEIVER, &ordered_receiver(true));
        let ret = |ws: &mut VirtualWorkspace| {
            let ty = ws.expr_ty("ret");
            ws.humanize_type(ty)
        };
        expect_that!(ret(&mut ws), eq("2"));

        // Reordering the sender breaks the pair with the unchanged receiver.
        ws.def_file(ORDER_SENDER, &ordered_sender(false, "3"));
        let mismatch = ret(&mut ws);
        expect_that!(
            mismatch.as_str() != "2" && mismatch.as_str() != "3",
            eq(true),
        );

        // Reordering the receiver restores inference against the new sender.
        ws.def_file(ORDER_RECEIVER, &ordered_receiver(false));
        expect_that!(ret(&mut ws), eq("3"));
        ws.def_file(ORDER_SENDER, &ordered_sender(false, "\"many\""));
        expect_that!(ret(&mut ws), eq("\"many\""));

        ws.def_file(ORDER_SENDER, &ordered_sender(true, "2"));
        ws.def_file(ORDER_RECEIVER, &ordered_receiver(true));
        expect_that!(ret(&mut ws), eq("2"));

        let mut cold = VirtualWorkspace::new();
        set_gmod_enabled(&mut cold);
        cold.def_file(ORDER_SENDER, &ordered_sender(true, "2"));
        cold.def_file(ORDER_RECEIVER, &ordered_receiver(true));
        let cold_ret = cold.expr_ty("ret");
        expect_that!(cold.humanize_type(cold_ret), eq("2"));
    }

    #[gtest]
    fn test_net_read_multiple_senders_follows_order_and_removal() {
        const RECEIVER_PATH: &str = "addons/mytest/lua/autorun/client/receive.lua";
        const RECEIVER: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;
        const SENDER_A: &str = "addons/mytest/lua/autorun/server/a.lua";
        const SENDER_B: &str = "addons/mytest/lua/autorun/server/b.lua";
        const SENDER_C: &str = "addons/mytest/lua/autorun/server/c.lua";
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            SENDER_A,
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            net.WriteTable({ count = 2 })
            net.Broadcast()
            "#,
        );
        ws.def_file(
            SENDER_B,
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            net.WriteTable({ count = "many" })
            net.Broadcast()
            "#,
        );
        ws.def_file(RECEIVER_PATH, RECEIVER);
        let ret = |ws: &mut VirtualWorkspace| {
            let ty = ws.expr_ty("ret");
            ws.humanize_type(ty)
        };
        expect_that!(ret(&mut ws), eq("(\"many\"|2)"));

        ws.def_file(
            SENDER_C,
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            net.WriteString("x")
            net.WriteTable({ count = 7 })
            net.Broadcast()
            "#,
        );
        let mismatched = ret(&mut ws);
        expect_that!(
            mismatched.as_str() != "(\"many\"|2)" && mismatched.as_str() != "7",
            eq(true),
        );

        ws.analysis
            .remove_file_by_uri(&ws.virtual_url_generator.new_uri(SENDER_C));
        expect_that!(ret(&mut ws), eq("(\"many\"|2)"));
        ws.analysis
            .remove_file_by_uri(&ws.virtual_url_generator.new_uri(SENDER_B));
        expect_that!(ret(&mut ws), eq("2"));
        ws.analysis
            .remove_file_by_uri(&ws.virtual_url_generator.new_uri(SENDER_A));
        let none = ret(&mut ws);
        expect_that!(none.as_str() != "2", eq(true));
        ws.def_file(
            SENDER_A,
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            net.WriteTable({ count = 2 })
            net.Broadcast()
            "#,
        );
        expect_that!(ret(&mut ws), eq("2"));
    }

    #[gtest]
    fn test_net_read_requires_opposite_strict_realms() {
        const RECEIVER: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)
net.Receive("MsgOk", function() ok = net.ReadTable().count end)"#;
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/client/client_send.lua",
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            net.WriteTable({ count = 9 })
            net.Broadcast()
            "#,
        );
        ws.def_file(
            "addons/mytest/lua/autorun/shared/shared_send.lua",
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            net.WriteTable({ count = 8 })
            net.Broadcast()
            "#,
        );
        ws.def_file("addons/mytest/lua/autorun/client/receive.lua", RECEIVER);
        let fallback = ws.expr_ty("ret");
        let fallback = ws.humanize_type(fallback);
        expect_that!(
            fallback.as_str() != "9" && fallback.as_str() != "8",
            eq(true),
        );

        ws.def_file(
            "addons/mytest/lua/autorun/server/server_send.lua",
            r#"
            util.AddNetworkString("MsgOk")
            net.Start("MsgOk")
            net.WriteTable({ count = 7 })
            net.Broadcast()
            "#,
        );
        let inferred = ws.expr_ty("ok");
        expect_that!(ws.humanize_type(inferred), eq("7"));
    }

    #[gtest]
    fn test_net_read_retracts_when_a_branch_can_shift_the_payload() {
        const RECEIVER_PATH: &str = "addons/mytest/lua/autorun/client/branch_receive.lua";
        const RECEIVER: &str = r#"net.Receive("Msg", function() ret = net.ReadTable().count end)"#;
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        ws.def_file(
            "addons/mytest/lua/autorun/server/branch_send.lua",
            r#"
            util.AddNetworkString("Msg")
            net.Start("Msg")
            if Flag then net.WriteString("x") end
            net.WriteTable({ count = 5 })
            net.Broadcast()
            "#,
        );
        ws.def_file(RECEIVER_PATH, RECEIVER);
        let ret = ws.expr_ty("ret");
        let ret = ws.humanize_type(ret);
        expect_that!(ret.as_str() != "5", eq(true));
    }

    #[gtest]
    fn test_net_read_fanout_stays_local_across_many_unrelated_messages() {
        use crate::db_index::derivation::DerivationKind;

        const COUNT: usize = 32;
        let mut ws = VirtualWorkspace::new();
        set_gmod_enabled(&mut ws);
        let mut senders = Vec::new();
        let mut readers = Vec::new();
        for i in 0..COUNT {
            let sender_path = format!("addons/mytest/lua/autorun/server/sv_msg_{i}.lua");
            let reader_path = format!("addons/mytest/lua/autorun/client/cl_msg_{i}.lua");
            let sender = ws.def_file(
                &sender_path,
                &format!(
                    "util.AddNetworkString(\"Msg{i}\")\nnet.Start(\"Msg{i}\")\nnet.WriteTable({{ count = {i} }})\nnet.Broadcast()\n"
                ),
            );
            let reader = ws.def_file(
                &reader_path,
                &format!(
                    "net.Receive(\"Msg{i}\", function() Read{i} = net.ReadTable().count end)\n"
                ),
            );
            senders.push((sender_path, sender));
            readers.push((reader_path, reader));
        }
        let alt_sender = ws.def_file(
            "addons/mytest/lua/autorun/server/sv_msg_0_alt.lua",
            "util.AddNetworkString(\"Msg0\")\nnet.Start(\"Msg0\")\nnet.WriteTable({ count = \"alt\" })\nnet.Broadcast()\n",
        );
        let unrelated = ws.def_file(
            "addons/mytest/lua/autorun/shared/unrelated.lua",
            "local unrelated = 1\n",
        );
        let target_reader = readers[0].1;
        let unrelated_sender = senders[1].1;
        let unrelated_reader = readers[1].1;

        let target_type = ws.expr_ty("Read0");
        expect_that!(ws.humanize_type(target_type), eq("(\"alt\"|0)"));

        ws.def_file(
            &senders[0].0,
            "util.AddNetworkString(\"Msg0\")\nnet.Start(\"Msg0\")\nnet.WriteTable({ count = 7 })\nnet.Broadcast()\n",
        );
        let stats = ws.analysis.compilation.last_stats();
        expect_that!(stats.evaluations(DerivationKind::NetFlows), eq(1usize));
        let evaluated = ws.analysis.compilation.last_evaluated_files().to_vec();
        expect_that!(evaluated.contains(&target_reader), eq(true));
        expect_that!(evaluated.contains(&alt_sender), eq(false));
        expect_that!(evaluated.contains(&unrelated_sender), eq(false));
        expect_that!(evaluated.contains(&unrelated_reader), eq(false));
        let target_type = ws.expr_ty("Read0");
        expect_that!(ws.humanize_type(target_type), eq("(\"alt\"|7)"));

        // An unrelated non-network edit runs no NetFlows derivation.
        ws.def_file(
            "addons/mytest/lua/autorun/shared/unrelated.lua",
            "local unrelated = 2\n",
        );
        let stats = ws.analysis.compilation.last_stats();
        expect_that!(stats.evaluations(DerivationKind::NetFlows), eq(0usize));
        let evaluated = ws.analysis.compilation.last_evaluated_files();
        expect_that!(evaluated.contains(&unrelated), eq(true));
        expect_that!(evaluated.contains(&target_reader), eq(false));
        expect_that!(evaluated.contains(&unrelated_reader), eq(false));

        // Editing one unrelated message's sender keeps the other messages'
        // readers out of the re-analysis.
        ws.def_file(
            &senders[1].0,
            "util.AddNetworkString(\"Msg1\")\nnet.Start(\"Msg1\")\nnet.WriteTable({ count = 11 })\nnet.Broadcast()\n",
        );
        let stats = ws.analysis.compilation.last_stats();
        expect_that!(stats.evaluations(DerivationKind::NetFlows), eq(1usize));
        let evaluated = ws.analysis.compilation.last_evaluated_files();
        expect_that!(evaluated.contains(&unrelated_sender), eq(true));
        expect_that!(evaluated.contains(&unrelated_reader), eq(true));
        expect_that!(evaluated.contains(&target_reader), eq(false));
        expect_that!(evaluated.contains(&alt_sender), eq(false));
    }
}
