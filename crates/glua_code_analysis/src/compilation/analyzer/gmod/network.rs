//! Net message flow collection.
//!
//! Each call has a [`NetCallFact`] of what inference decides about it (its net
//! role and the function body it expands into), and each function body a
//! syntax-free [`NetHelper`] summary built from the facts of the calls in it.
//! A call's flows walk its own syntax against the facts of the calls around it
//! and expand helper calls by composing the helpers' summaries, so a helper
//! body is analysed once per change of its summary rather than once per
//! evaluation of every call into it, and a change reaches only the calls and
//! bodies that read it.
//!
//! Summaries only describe their own body: a nested helper is named, never
//! inlined, so no summary reads another and derivations cannot cycle. What a
//! helper's expansion reaches, ends a message with and reads or writes depends
//! on no caller: each is composed once per file and pass in
//! [`NetCompositions`] and reused by every call of the file into the helper,
//! which records the reads the composition made as its own. What a caller's
//! literals bind (message names and the transactions they make concrete)
//! composes in the caller's evaluation, over the helpers that reach the role
//! it asks about.

use std::{cell::Cell, num::NonZeroU32, sync::Arc};

use super::*;
use crate::db_index::{
    TOP_LEVEL_BODY,
    derivation::{self, Provenance, Reuse},
    gmod_network::{NetReadOwner, RemapOutcome},
    intern_smol_str,
};
use internment::ArcIntern;

/// A function body: its owning file and the body block's range.
type HelperId = InFiled<TextRange>;

/// What a call does in the net subsystem, resolved purely from the callee's
/// signature metadata. Because resolution goes through the type layer, aliases
/// (`local netStart = net.Start`), cross-file globals, and annotated replacement
/// APIs are all recognized identically to the builtins. Ordinary wrappers are
/// expanded through their bodies and need no annotations of their own.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum NetCallRole {
    /// Begins a message: `call_arg("gmod.net_message", "start")`. Carries the
    /// index of the parameter holding the message name, so a wrapper that takes
    /// it somewhere other than first is read correctly.
    Start {
        message_idx: usize,
    },
    /// Registers a receiver: `call_arg("gmod.net_message", "receive")`, with the
    /// message-name index and the `callback` role's index when annotated.
    Receive {
        message_idx: usize,
        callback_idx: Option<usize>,
    },
    /// Terminates and sends a message: the `net_send` attribute.
    Send(NetSendKind),
    /// Writes or reads a payload value: the `net_payload` attribute.
    Payload(NetOpDescriptor),
    Protected {
        first_arg: usize,
    },
}

/// A string argument as far as it is static: literals and names,
/// concatenated. A name is a parameter that a caller's literal binds.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct StringTemplate(Vec<TemplatePart>);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TemplatePart {
    Literal(SmolStr),
    Name(SmolStr),
}

impl StringTemplate {
    fn of(expr: &LuaExpr) -> Option<Self> {
        let mut parts = Vec::new();
        push_template_parts(expr, &mut parts)?;
        parts.shrink_to_fit();
        Some(Self(parts))
    }

    /// The names the template reads.
    fn names(&self) -> impl Iterator<Item = &str> {
        self.0.iter().filter_map(|part| match part {
            TemplatePart::Name(name) => Some(name.as_str()),
            TemplatePart::Literal(_) => None,
        })
    }

    fn resolve(&self, bindings: &HashMap<String, String>) -> Option<String> {
        let mut value = String::new();
        for part in &self.0 {
            match part {
                TemplatePart::Literal(text) => value.push_str(text),
                TemplatePart::Name(name) => value.push_str(bindings.get(name.as_str())?),
            }
        }
        Some(value)
    }
}

fn push_template_parts(expr: &LuaExpr, parts: &mut Vec<TemplatePart>) -> Option<()> {
    match expr {
        LuaExpr::LiteralExpr(_) => {
            parts.push(TemplatePart::Literal(static_literal_string(expr)?.into()))
        }
        LuaExpr::NameExpr(name_expr) => parts.push(TemplatePart::Name(name_expr.get_name_text()?)),
        LuaExpr::ParenExpr(paren_expr) => push_template_parts(&paren_expr.get_expr()?, parts)?,
        LuaExpr::BinaryExpr(binary_expr) => {
            if binary_expr.get_op_token()?.get_op() != BinaryOperator::OpConcat {
                return None;
            }
            let (left, right) = binary_expr.get_exprs()?;
            push_template_parts(&left, parts)?;
            push_template_parts(&right, parts)?;
        }
        _ => return None,
    }
    Some(())
}

fn positional_args<T>(args: impl Iterator<Item = Option<T>>) -> Vec<Option<T>> {
    let mut values = Vec::new();
    for (index, value) in args
        .enumerate()
        .filter_map(|(index, value)| Some((index, value?)))
    {
        values.resize_with(index, || None);
        values.push(Some(value));
    }
    values
}

fn arg_templates(call_expr: &LuaCallExpr) -> Vec<Option<StringTemplate>> {
    positional_args(
        call_expr
            .get_args_list()
            .into_iter()
            .flat_map(|args| args.get_args())
            .map(|arg| StringTemplate::of(&arg)),
    )
}

fn resolve_arg(
    args: &[Option<StringTemplate>],
    idx: usize,
    bindings: &HashMap<String, String>,
) -> Option<String> {
    args.get(idx)?.as_ref()?.resolve(bindings)
}

/// The helper's parameters bound to the call's arguments that resolve to a
/// string under the caller's own bindings.
fn helper_bindings(
    helper: &NetHelper,
    args: &[Option<StringTemplate>],
    colon_call: bool,
    caller_bindings: &HashMap<String, String>,
) -> HashMap<String, String> {
    helper
        .params
        .iter()
        .enumerate()
        .filter_map(|(param_idx, param)| {
            let arg_idx = arg_index(param_idx, helper.colon_define, colon_call)?;
            Some((
                param.as_ref()?.as_str().to_owned(),
                args.get(arg_idx)?.as_ref()?.resolve(caller_bindings)?,
            ))
        })
        .collect()
}

/// The call argument that binds a parameter. A colon call passes its receiver
/// first and a colon definition takes it as `self`, so either side may hold
/// one slot the other writes out.
fn arg_index(param_idx: usize, colon_define: bool, colon_call: bool) -> Option<usize> {
    (param_idx + usize::from(colon_define)).checked_sub(usize::from(colon_call))
}

/// The functions bound to a helper's parameters, by position: the bodies the
/// call passes, and for each of the caller's own parameters it passes on, what
/// the caller's caller bound there.
fn helper_fns(
    helper: &NetHelper,
    fn_args: &[Option<FnArg>],
    colon_call: bool,
    caller_fns: &[Option<HelperId>],
) -> Vec<Option<HelperId>> {
    let mut fns = (0..=fn_args.len())
        .map(|param_idx| {
            let arg_idx = arg_index(param_idx, helper.colon_define, colon_call)?;
            match fn_args.get(arg_idx)?.as_ref()? {
                FnArg::Body(body) => Some(body.clone()),
                FnArg::Param(idx) => caller_fns.get(*idx)?.clone(),
                FnArg::Unknown => None,
            }
        })
        .collect::<Vec<_>>();
    while fns.last().is_some_and(Option::is_none) {
        fns.pop();
    }
    fns
}

/// Bindings in a stable order, for memo keys.
fn sorted_bindings(bindings: &HashMap<String, String>) -> Vec<(String, String)> {
    let mut key: Vec<(String, String)> = bindings
        .iter()
        .map(|(param, value)| (param.clone(), value.clone()))
        .collect();
    key.sort();
    key
}

/// What inference decides about one call.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct NetCallFact {
    role: Option<NetCallRole>,
    /// The function body the call expands into.
    target: Option<HelperId>,
    /// The payload op's bit-width parameter, as a call argument index.
    bits_param_idx: Option<usize>,
    /// Explicit byte count for a binary-data payload op.
    data_bytes: Option<NonZeroU32>,
    /// Whether the call goes through a name that can reach a net operation,
    /// which makes it a call site of a net helper.
    candidate: bool,
    /// Whether the call is handed a function that registers receivers, for the
    /// callee to register one with.
    takes_receive: bool,
}

/// One step of a payload walk, in evaluation order: an op, a call into a
/// helper whose own payload walk continues there, or a call of a function
/// passed in as a parameter.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum NetOpItem {
    /// `dynamic` and `flow_path` are relative to the walked block.
    Op(Box<NetOpEntry>),
    Helper {
        target: HelperId,
        dynamic: bool,
        flow_path: Box<[NetFlowFrame]>,
        /// The functions the call passes, by argument position.
        fn_args: Box<[Option<FnArg>]>,
        /// Whether the call is written with `:`, passing its receiver first.
        colon_call: bool,
    },
    /// A call of the walked function's own parameter `idx`: it writes what the
    /// function its caller passes there writes.
    Param {
        idx: usize,
        dynamic: bool,
        flow_path: Box<[NetFlowFrame]>,
    },
    /// A call of an enclosing function's parameter, which no caller of the
    /// walked function binds: it runs a function handed to the transaction.
    Opaque,
}

/// A function a call passes as an argument, as far as the callee can call it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum FnArg {
    /// A function body in the caller's file: an inline closure, or a function
    /// the file defines once under a bare name.
    Body(HelperId),
    /// The walked function's own parameter, by position, which its caller binds.
    Param(usize),
    /// Another function's parameter: a function the walk cannot see.
    Unknown,
}

/// One step of a composed payload walk: an op, a call of the walked
/// function's own parameter left for its caller to bind, or a call of a
/// function handed to the transaction that nothing binds.
#[derive(Debug, Clone)]
enum ComposedOp {
    Op(NetOpEntry),
    Param {
        idx: usize,
        dynamic: bool,
        flow_path: Vec<NetFlowFrame>,
    },
    Opaque,
}

/// What a call of a callee's parameter becomes in its caller's walk: the bound
/// function's walk, a call of the caller's own parameter, a function handed to
/// the transaction that nothing binds, or a callee's callback the transaction
/// does not hand in, which is no step of its payload.
enum Binding {
    Fn(HelperId),
    Param(usize),
    Unknown,
    Dropped,
}

/// What a called name is among parameters: the walked function's own, by
/// position, or another function's.
enum ParamRef {
    Own(usize),
    Other,
}

/// A receive callback's reads: the payload walk of its body when found.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
struct NetReceiveReads {
    items: Option<Vec<NetOpItem>>,
    opaque: bool,
}

/// One call inside a helper body.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct HelperCall {
    flags: u8,
    role: Option<Box<NetCallRole>>,
    target: Option<HelperId>,
    args: Box<[Option<StringTemplate>]>,
    fn_args: Box<[Option<FnArg>]>,
    send_target: Option<Box<str>>,
    receive_reads: Option<Box<NetReceiveReads>>,
}

impl HelperCall {
    const NESTED: u8 = 1 << 0;
    const COLON_CALL: u8 = 1 << 1;
    const LITERAL_RECEIVE: u8 = 1 << 2;

    fn nested(&self) -> bool {
        self.flags & Self::NESTED != 0
    }

    fn colon_call(&self) -> bool {
        self.flags & Self::COLON_CALL != 0
    }

    fn literal_receive(&self) -> bool {
        self.flags & Self::LITERAL_RECEIVE != 0
    }
}

/// A `net.Start` .. send transaction written directly in a helper body.
#[derive(Debug, Clone, PartialEq, Eq)]
struct HelperSend {
    start_range: TextRange,
    message: StringTemplate,
    /// The payload walk of each statement between the start and its end.
    stats: Vec<Vec<NetOpItem>>,
    send: Option<(NetSendKind, Option<String>)>,
}

impl Hash for HelperSend {
    fn hash<H: Hasher>(&self, state: &mut H) {
        crate::db_index::derivation::hash_local(&self.start_range, state);
        self.message.hash(state);
        self.stats.hash(state);
        self.send.hash(state);
    }
}

/// What a function body contributes to net flows, without its callers.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct NetHelper {
    /// Each parameter, by position, named when the body's message or argument
    /// templates read it: a parameter nothing reads binds nothing.
    params: Box<[Option<ArcIntern<SmolStr>>]>,
    /// Whether the function is defined with `:`, taking its receiver as `self`.
    colon_define: bool,
    /// Every call in the body, in document order.
    calls: Box<[HelperCall]>,
    /// The payload walk of the whole body.
    ops: Box<[NetOpItem]>,
    sends: Box<[HelperSend]>,
}

impl Hash for NetHelper {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.params.len().hash(state);
        for param in &self.params {
            param.as_ref().map(|name| name.as_str()).hash(state);
        }
        self.colon_define.hash(state);
        self.calls.hash(state);
        self.ops.hash(state);
        self.sends.hash(state);
    }
}

impl NetOpItem {
    /// The helper the step calls into and the bodies it passes.
    fn targets(&self) -> impl Iterator<Item = &HelperId> {
        let (target, fn_args) = match self {
            NetOpItem::Helper {
                target, fn_args, ..
            } => (Some(target), &**fn_args),
            NetOpItem::Op(_) | NetOpItem::Param { .. } | NetOpItem::Opaque => (None, &[][..]),
        };
        target.into_iter().chain(fn_arg_bodies(fn_args))
    }

    fn visit_targets(&mut self, visit: &mut impl FnMut(&mut HelperId)) {
        if let NetOpItem::Helper {
            target, fn_args, ..
        } = self
        {
            visit(target);
            visit_fn_arg_bodies(fn_args, visit);
        }
    }
}

fn fn_arg_bodies(fn_args: &[Option<FnArg>]) -> impl Iterator<Item = &HelperId> {
    fn_args.iter().flatten().filter_map(|arg| match arg {
        FnArg::Body(body) => Some(body),
        FnArg::Param(_) | FnArg::Unknown => None,
    })
}

fn visit_fn_arg_bodies(fn_args: &mut [Option<FnArg>], visit: &mut impl FnMut(&mut HelperId)) {
    for arg in fn_args.iter_mut().flatten() {
        if let FnArg::Body(body) = arg {
            visit(body);
        }
    }
}

impl NetHelper {
    /// Every helper the summary calls into.
    fn targets(&self) -> Vec<&HelperId> {
        let mut targets = Vec::new();
        for call in &self.calls {
            targets.extend(call.target.as_ref());
            targets.extend(fn_arg_bodies(&call.fn_args));
            targets.extend(
                call.receive_reads
                    .as_deref()
                    .and_then(|reads| reads.items.as_ref())
                    .into_iter()
                    .flatten()
                    .flat_map(NetOpItem::targets),
            );
        }
        targets.extend(self.ops.iter().flat_map(NetOpItem::targets));
        targets.extend(
            self.sends
                .iter()
                .flat_map(|send| send.stats.iter().flatten())
                .flat_map(NetOpItem::targets),
        );
        targets
    }

    /// Visits every helper the summary calls into.
    fn visit_targets(&mut self, visit: &mut impl FnMut(&mut HelperId)) {
        for call in &mut self.calls {
            if let Some(target) = &mut call.target {
                visit(target);
            }
            visit_fn_arg_bodies(&mut call.fn_args, visit);
        }
        for item in self.items_mut() {
            item.visit_targets(visit);
        }
    }

    /// Every step of the payload walks the summary holds.
    fn items_mut(&mut self) -> impl Iterator<Item = &mut NetOpItem> {
        let reads = self
            .calls
            .iter_mut()
            .filter_map(|call| call.receive_reads.as_deref_mut()?.items.as_mut())
            .flatten();
        let sent = self
            .sends
            .iter_mut()
            .flat_map(|send| send.stats.iter_mut().flatten());
        reads.chain(self.ops.iter_mut()).chain(sent)
    }
}

/// Where the function body at `target` moved to under `remap`.
fn remap_target(remap: &crate::FileRemap, target: &HelperId) -> crate::Remap<HelperId> {
    let block = LuaSyntaxId::new(
        glua_parser::LuaKind::Syntax(glua_parser::LuaSyntaxKind::Block),
        target.value,
    );
    match remap.syntax_id(target.file_id, block) {
        crate::Remap::Moved(block) if block.get_range() != target.value => {
            crate::Remap::Moved(InFiled::new(target.file_id, block.get_range()))
        }
        crate::Remap::Lost => crate::Remap::Lost,
        crate::Remap::Moved(_) | crate::Remap::Unrelated => crate::Remap::Unrelated,
    }
}

impl crate::db_index::derivation::DerivedFact for NetCallFact {
    fn fingerprint(&self) -> crate::db_index::derivation::Fingerprint {
        crate::db_index::derivation::fingerprint_of(self)
    }

    fn named_files(&self, own: FileId) -> rustc_hash::FxHashSet<FileId> {
        self.target
            .iter()
            .map(|target| target.file_id)
            .filter(|file_id| *file_id != own)
            .collect()
    }

    fn remap(
        &self,
        remap: &crate::FileRemap,
    ) -> crate::Remap<Arc<dyn crate::db_index::derivation::DerivedFact>> {
        let Some(target) = &self.target else {
            return crate::Remap::Unrelated;
        };
        match remap_target(remap, target) {
            crate::Remap::Moved(target) => crate::Remap::Moved(Arc::new(NetCallFact {
                target: Some(target),
                ..self.clone()
            })),
            crate::Remap::Lost => crate::Remap::Lost,
            crate::Remap::Unrelated => crate::Remap::Unrelated,
        }
    }
}

impl crate::db_index::derivation::DerivedFact for NetHelper {
    fn fingerprint(&self) -> crate::db_index::derivation::Fingerprint {
        crate::db_index::derivation::fingerprint_of(self)
    }

    /// Every helper a summary calls into is some call's target.
    fn named_files(&self, own: FileId) -> rustc_hash::FxHashSet<FileId> {
        self.targets()
            .into_iter()
            .map(|target| target.file_id)
            .filter(|file_id| *file_id != own)
            .collect()
    }

    fn remap(
        &self,
        remap: &crate::FileRemap,
    ) -> crate::Remap<Arc<dyn crate::db_index::derivation::DerivedFact>> {
        let mut moves = HashMap::default();
        for target in self.targets() {
            match remap_target(remap, target) {
                crate::Remap::Moved(moved) => {
                    moves.insert(target.clone(), moved);
                }
                crate::Remap::Lost => return crate::Remap::Lost,
                crate::Remap::Unrelated => {}
            }
        }
        if moves.is_empty() {
            return crate::Remap::Unrelated;
        }
        let mut moved = self.clone();
        moved.visit_targets(&mut |target: &mut HelperId| {
            if let Some(new) = moves.get(target) {
                *target = new.clone();
            }
        });
        crate::Remap::Moved(Arc::new(moved))
    }

    fn remap_own(
        &self,
        remap: &crate::FileRemap,
    ) -> crate::Remap<Arc<dyn crate::db_index::derivation::DerivedFact>> {
        let mut moved = self.clone();
        let mut outcome = RemapOutcome::default();
        moved.visit_targets(&mut |target| match remap_target(remap, target) {
            crate::Remap::Moved(new) => {
                *target = new;
                outcome.moved = true;
            }
            crate::Remap::Lost => outcome.lost = true,
            crate::Remap::Unrelated => {}
        });
        for send in &mut moved.sends {
            outcome.call_range(remap, remap.file_id, &mut send.start_range);
        }
        for item in moved.items_mut() {
            match item {
                NetOpItem::Op(entry) => outcome.entry(remap, entry),
                NetOpItem::Helper { flow_path, .. } | NetOpItem::Param { flow_path, .. } => {
                    outcome.flow_path(remap, flow_path);
                }
                NetOpItem::Opaque => {}
            }
        }
        match outcome {
            RemapOutcome { lost: true, .. } => crate::Remap::Lost,
            RemapOutcome { moved: true, .. } => crate::Remap::Moved(Arc::new(moved)),
            RemapOutcome { .. } => crate::Remap::Unrelated,
        }
    }
}

/// A file's function lookup and local bindings, read off its syntax once per
/// analysis pass: a pass rebuilds no source layer, so the file's syntax and
/// declarations hold for all of it.
#[derive(Default)]
pub(crate) struct FileNetSyntax {
    /// The body block of each function a bare name defines once in the file.
    bare: HashMap<String, TextRange>,
    /// The body blocks of the functions the file binds to a name or a field.
    named_blocks: HashSet<TextRange>,
    /// The written names of the values bound to each name, sorted.
    bindings: HashMap<SmolStr, Vec<SmolStr>>,
}

impl FileNetSyntax {
    pub(crate) fn new(db: &DbIndex, file_id: FileId) -> Self {
        let Some(root) = db
            .get_vfs()
            .get_syntax_tree(&file_id)
            .map(|tree| tree.get_chunk_node())
        else {
            return Self::default();
        };
        let functions = FileFunctionMap::build(&root);
        let mut bindings: HashMap<SmolStr, Vec<SmolStr>> = HashMap::default();
        if let Some(decl_tree) = db.get_decl_index().get_decl_tree(&file_id) {
            for decl in decl_tree.get_decls().values() {
                let Some(source) = decl
                    .get_value_syntax_id()
                    .and_then(|syntax_id| syntax_id.to_node_from_root(root.syntax()))
                    .and_then(LuaExpr::cast)
                    .as_ref()
                    .and_then(expr_written_name)
                else {
                    continue;
                };
                bindings
                    .entry(SmolStr::new(decl.get_name()))
                    .or_default()
                    .push(source);
            }
        }
        for sources in bindings.values_mut() {
            sources.sort_unstable();
            sources.dedup();
        }
        Self {
            bare: functions
                .bare
                .iter()
                .map(|(name, block)| (name.clone(), block.syntax().text_range()))
                .collect(),
            named_blocks: functions
                .all_blocks
                .iter()
                .map(|block| block.syntax().text_range())
                .collect(),
            bindings,
        }
    }

    /// Whether `name` is a net-helper name, or is bound to a value written as
    /// one that is.
    fn reaches_helper(
        &self,
        network: &crate::db_index::GmodNetworkIndex,
        name: &SmolStr,
        visited: &mut HashSet<SmolStr>,
    ) -> bool {
        if network.is_helper_name(name) {
            return true;
        }
        if !visited.insert(name.clone()) {
            return false;
        }
        self.bindings.get(name).is_some_and(|sources| {
            sources
                .iter()
                .any(|source| self.reaches_helper(network, source, visited))
        })
    }

    /// Whether `name`, which is not a net-helper name, is bound to a value
    /// written as a net-helper name or as another such alias.
    fn is_alias(&self, network: &crate::db_index::GmodNetworkIndex, name: &SmolStr) -> bool {
        let Some(sources) = self.bindings.get(name) else {
            return false;
        };
        let mut visited = HashSet::default();
        visited.insert(name.clone());
        sources
            .iter()
            .any(|source| self.reaches_helper(network, source, &mut visited))
    }
}

/// The body a call lies directly in: the block of the innermost function around
/// it, or [`TOP_LEVEL_BODY`].
fn call_body(call_expr: &LuaCallExpr) -> TextRange {
    call_expr
        .syntax()
        .ancestors()
        .find_map(|node| LuaClosureExpr::cast(node)?.get_block())
        .map_or(TOP_LEVEL_BODY, |block| block.syntax().text_range())
}

/// The calls directly in `body`, outside the functions in it.
fn direct_calls(body: &LuaSyntaxNode) -> impl Iterator<Item = LuaCallExpr> {
    let mut walk = body.preorder();
    std::iter::from_fn(move || {
        loop {
            let rowan::WalkEvent::Enter(node) = walk.next()? else {
                continue;
            };
            if LuaClosureExpr::can_cast(node.kind().into()) {
                walk.skip_subtree();
            } else if let Some(call_expr) = LuaCallExpr::cast(node) {
                return Some(call_expr);
            }
        }
    })
}

/// The net facts of the calls directly in the function `id` names, or in none
/// when it names the chunk.
pub(crate) fn evaluate_net_call(
    db: &mut DbIndex,
    id: crate::db_index::derivation::DerivationId,
    syntax: &FileNetSyntax,
) {
    if !db.get_emmyrc().gmod.enabled {
        return;
    }
    let file_id = id.file_id;
    let Some(root) = db
        .get_vfs()
        .get_syntax_tree(&file_id)
        .map(|tree| tree.get_chunk_node())
    else {
        return;
    };
    let Some(owner) = id.syntax_id().to_node_from_root(root.syntax()) else {
        return;
    };
    let (body, body_range) = match LuaClosureExpr::cast(owner.clone()) {
        Some(closure) => {
            let Some(block) = closure.get_block() else {
                return;
            };
            (block.syntax().clone(), block.syntax().text_range())
        }
        None => (owner, TOP_LEVEL_BODY),
    };
    let roles = derive::call_role_entries(db);
    let mut entries = Vec::new();
    for call_expr in direct_calls(&body) {
        let Some(fact) = net_call_fact(db, file_id, &call_expr, &roles.registry, syntax) else {
            continue;
        };
        let entry = if fact.role.is_none()
            && fact.bits_param_idx.is_none()
            && !fact.candidate
            && !fact.takes_receive
        {
            if let Some(target) = fact.target {
                crate::db_index::NetCallLookup::TargetOnly(target)
            } else {
                crate::db_index::NetCallLookup::Full(Arc::new(fact))
            }
        } else {
            crate::db_index::NetCallLookup::Full(Arc::new(fact))
        };
        entries.push((call_expr.get_range(), entry));
    }
    db.set_net_calls(&InFiled::new(file_id, body_range), entries);
}

/// What `call_expr` is in the net subsystem, `None` for a call that is none.
fn net_call_fact(
    db: &DbIndex,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    helper_registry: &HelperRegistry,
    syntax: &FileNetSyntax,
) -> Option<NetCallFact> {
    let call_target = super::super::call_target::call_target_of(db, file_id, call_expr);
    let signature_id = call_target
        .as_ref()
        .and_then(crate::LuaCallTarget::signature_id);
    let role = call_target.as_ref().and_then(|target| {
        target.unique_then_declared().find_map(|signature| {
            Some((signature, net_call_role(db, file_id, call_expr, signature)?))
        })
    });
    let target = resolve_call_to_function_block(
        file_id,
        call_expr,
        helper_registry,
        syntax,
        signature_id,
        db,
    );
    let takes_receive = role.is_none() && takes_receive_function(db, file_id, call_expr);
    if role.is_none() && target.is_none() && !takes_receive {
        return None;
    }
    let bits_param_idx = match &role {
        Some((signature, NetCallRole::Payload(_))) => bits_param_idx(db, call_expr, *signature),
        _ => None,
    };
    let data_bytes = match &role {
        Some((signature, NetCallRole::Payload(op))) if op.is_binary_data() => {
            data_length_arg_idx(db, call_expr, *signature)
                .and_then(|arg_idx| extract_positive_u32_arg(call_expr, arg_idx))
                .and_then(NonZeroU32::new)
        }
        _ => None,
    };
    Some(NetCallFact {
        role: role.map(|(_, role)| role),
        target,
        bits_param_idx,
        data_bytes,
        candidate: is_net_helper_call(db, file_id, call_expr, syntax),
        takes_receive,
    })
}

/// Whether `call_expr` passes a function that registers receivers, such as
/// `net.Receive`, next to a literal that can name the message.
fn takes_receive_function(db: &DbIndex, file_id: FileId, call_expr: &LuaCallExpr) -> bool {
    if !call_has_literal_string_arg(call_expr) {
        return false;
    }
    let Some(args) = call_expr.get_args_list() else {
        return false;
    };
    args.get_args()
        .filter(|arg| super::is_annotated_net_operation(db, arg))
        .any(|arg| {
            let mut cache =
                crate::LuaInferCache::new(file_id, super::super::call_target::pass_view());
            crate::semantic::infer_expr(db, &mut cache, arg)
                .ok()
                .and_then(|typ| crate::LuaCallTarget::new(None, Some(&typ)).signature_id())
                .and_then(|id| db.get_signature_index().get_declared(&id))
                .is_some_and(|signature| {
                    (0..signature.params.len()).any(|param_idx| {
                        crate::db_index::find_best_call_arg_role_for_param(
                            signature,
                            param_idx,
                            crate::db_index::GMOD_DOMAIN_NET_MESSAGE,
                            &["receive"],
                        )
                        .is_some()
                    })
                })
        })
}

/// Whether `call_expr` is a call site of a net helper: the reference index
/// files its callee under a helper name, or the callee is a local bound to a
/// helper name or to a name that is one.
///
/// A lookup rather than a walk: the call sites that can expand into a
/// net-producing helper come from the reference index, which already records
/// every reference to those helpers' names.
fn is_net_helper_call(
    db: &DbIndex,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    syntax: &FileNetSyntax,
) -> bool {
    let Some(prefix) = call_expr.get_prefix_expr() else {
        return false;
    };
    let Some(name) = expr_written_name(&prefix) else {
        return false;
    };
    let network = db.get_gmod_network_index();
    let helper_name = network.is_helper_name(&name);
    if helper_name
        && db.get_reference_index().is_name_site(
            &name,
            file_id,
            LuaSyntaxId::from_node(prefix.syntax()),
        )
    {
        return true;
    }
    // Locals never enter the global reference table, so a helper declared
    // `local function send()` is reached through its own declaration's
    // references instead, and `local sendString = MyLib.SendString` calls the
    // helper under a name the reference index files under the local binding.
    let LuaExpr::NameExpr(name_expr) = &prefix else {
        return false;
    };
    if !helper_name && !syntax.is_alias(network, &name) {
        return false;
    }
    let range = name_expr.get_range();
    let references = db.get_reference_index();
    let Some(decl_id) = references.get_var_reference_decl(&file_id, range) else {
        return false;
    };
    db.get_decl_index()
        .get_decl(&decl_id)
        .is_some_and(|decl| decl.is_local())
        && references
            .decl_references(&decl_id)
            .is_some_and(|references| {
                references
                    .cells
                    .iter()
                    .any(|cell| cell.range == range && !cell.is_write)
            })
}

/// One function body's net summary, from the facts of the calls in it.
pub(crate) fn evaluate_net_helper(
    db: &mut DbIndex,
    id: crate::db_index::derivation::DerivationId,
    syntax: &FileNetSyntax,
) {
    if !db.get_emmyrc().gmod.enabled {
        return;
    }
    let file_id = id.file_id;
    let Some(root) = db
        .get_vfs()
        .get_syntax_tree(&file_id)
        .map(|tree| tree.get_chunk_node())
    else {
        return;
    };
    let Some(closure) = id
        .syntax_id()
        .to_node_from_root(root.syntax())
        .and_then(LuaClosureExpr::cast)
    else {
        return;
    };
    let Some(block) = closure.get_block() else {
        return;
    };
    let summary = summarize_helper(
        &NetFileSite::new(db, file_id, &root, syntax),
        &closure,
        &block,
    );
    if !summary.calls.is_empty() || !summary.ops.is_empty() || !summary.sends.is_empty() {
        db.set_net_helper(file_id, block.syntax().text_range(), Arc::new(summary));
    }
}

/// A file's syntax together with the net facts of its calls.
struct NetFileSite<'a> {
    db: &'a DbIndex,
    file_id: FileId,
    root: LuaSyntaxNode,
    syntax: &'a FileNetSyntax,
    /// The last call looked up, with the body it lies directly in.
    last_body: Cell<Option<(TextRange, TextRange)>>,
}

impl<'a> NetFileSite<'a> {
    fn new(db: &'a DbIndex, file_id: FileId, root: &LuaChunk, syntax: &'a FileNetSyntax) -> Self {
        Self {
            db,
            file_id,
            root: root.syntax().clone(),
            syntax,
            last_body: Cell::new(None),
        }
    }

    fn call(&self, call_expr: &LuaCallExpr) -> Option<crate::db_index::NetCallLookup<NetCallFact>> {
        let range = call_expr.get_range();
        let body = match self.last_body.get() {
            Some((call, body)) if call == range => body,
            _ => {
                let body = call_body(call_expr);
                self.last_body.set(Some((range, body)));
                body
            }
        };
        self.db
            .get_net_call::<NetCallFact>(&InFiled::new(self.file_id, body), range)
    }

    fn role(&self, call_expr: &LuaCallExpr) -> Option<NetCallRole> {
        match self.call(call_expr)? {
            crate::db_index::NetCallLookup::TargetOnly(_) => None,
            crate::db_index::NetCallLookup::Full(fact) => fact.role.clone(),
        }
    }

    fn target(&self, call_expr: &LuaCallExpr) -> Option<HelperId> {
        match self.call(call_expr)? {
            crate::db_index::NetCallLookup::TargetOnly(target) => Some(target),
            crate::db_index::NetCallLookup::Full(fact) => fact.target.clone(),
        }
    }

    /// The body of the function a bare name defines once in the file.
    fn bare_block(&self, name: &str) -> Option<LuaBlock> {
        let block = LuaSyntaxId::new(
            glua_parser::LuaKind::Syntax(glua_parser::LuaSyntaxKind::Block),
            *self.syntax.bare.get(name)?,
        );
        LuaBlock::cast(block.to_node_from_root(&self.root)?)
    }
}

fn summarize_helper(
    site: &NetFileSite<'_>,
    closure: &LuaClosureExpr,
    block: &LuaBlock,
) -> NetHelper {
    let owner = Some(LuaSignatureId::from_closure(site.file_id, closure));
    let mut params = get_closure_param_names(closure)
        .into_iter()
        .map(|name| (name, false))
        .collect::<Vec<_>>();
    let mut read_params = |template: &StringTemplate| {
        for name in template.names() {
            for (param, read) in &mut params {
                *read |= param == name;
            }
        }
    };
    let calls = block
        .descendants::<LuaCallExpr>()
        .filter_map(|call| summarize_helper_call(site, owner, block, &call, &mut read_params))
        .collect::<Vec<_>>();
    let mut ops = Vec::new();
    op_items(site, owner, block, block.syntax(), &mut ops);
    let sends = helper_sends(site, owner, block);
    for send in &sends {
        read_params(&send.message);
    }
    let params = positional_args(
        params
            .into_iter()
            .map(|(name, read)| read.then(|| intern_smol_str(&name))),
    );
    let colon_define = owner
        .and_then(|owner| site.db.get_signature_index().get(&owner))
        .is_some_and(|signature| signature.is_colon_define);
    NetHelper {
        params: params.into_boxed_slice(),
        colon_define,
        calls: calls.into_boxed_slice(),
        ops: ops.into_boxed_slice(),
        sends: sends.into_boxed_slice(),
    }
}

fn summarize_helper_call(
    site: &NetFileSite<'_>,
    owner: Option<LuaSignatureId>,
    block: &LuaBlock,
    call_expr: &LuaCallExpr,
    read_params: &mut impl FnMut(&StringTemplate),
) -> Option<HelperCall> {
    let nested = is_call_expr_in_nested_closure(block, call_expr);
    let args = if nested {
        Vec::new()
    } else {
        arg_templates(call_expr)
    };
    args.iter().flatten().for_each(read_params);
    let (role, target) = match site.call(call_expr) {
        Some(crate::db_index::NetCallLookup::TargetOnly(target)) => (None, Some(target)),
        Some(crate::db_index::NetCallLookup::Full(fact)) => {
            (fact.role.clone().map(Box::new), fact.target.clone())
        }
        None => (None, None),
    };
    if role.is_none() && target.is_none() {
        return None;
    }
    let mut call = HelperCall {
        flags: (u8::from(nested) * HelperCall::NESTED)
            | (u8::from(call_expr.is_colon_call()) * HelperCall::COLON_CALL),
        role,
        target,
        args: args.into_boxed_slice(),
        fn_args: Box::default(),
        send_target: None,
        receive_reads: None,
    };
    if nested {
        return Some(call);
    }
    if call.target.is_some() {
        call.fn_args = call_fn_args(site, owner, call_expr).into_boxed_slice();
    }
    match call.role.as_deref() {
        Some(NetCallRole::Send(send_kind)) => {
            call.send_target =
                extract_send_target_text(call_expr, *send_kind).map(String::into_boxed_str);
        }
        Some(NetCallRole::Receive {
            message_idx,
            callback_idx,
        }) => {
            if !extract_static_string_arg_values(call_expr, *message_idx).is_empty() {
                call.flags |= HelperCall::LITERAL_RECEIVE;
            } else {
                let reads = receive_reads(site, owner, call_expr, *callback_idx);
                if reads.items.is_some() || reads.opaque {
                    call.receive_reads = Some(Box::new(reads));
                }
            }
        }
        _ => {}
    }
    Some(call)
}

/// The `net.Start` .. send transactions in a helper body. A callback the helper
/// defines, such as a click handler, sends once it runs: its transactions
/// count when the helper's own parameters name the message, since a literal
/// name is already indexed where it is written.
fn helper_sends(
    site: &NetFileSite<'_>,
    owner: Option<LuaSignatureId>,
    helper_block: &LuaBlock,
) -> Vec<HelperSend> {
    let mut sends = Vec::new();
    for block in helper_block.descendants::<LuaBlock>() {
        let callbacks = closures_between(helper_block, &block);
        let callback_params = callbacks
            .iter()
            .flat_map(get_closure_param_names)
            .collect::<HashSet<_>>();
        let stats = block.get_stats().collect::<Vec<_>>();
        for (index, stat) in stats.iter().enumerate() {
            let Some(start_call) = call_expr_from_stat(stat) else {
                continue;
            };
            let Some(NetCallRole::Start { message_idx }) = site.role(&start_call) else {
                continue;
            };
            let Some(message) = arg_templates(&start_call)
                .into_iter()
                .nth(message_idx)
                .flatten()
            else {
                continue;
            };
            if !callbacks.is_empty()
                && (message.names().next().is_none()
                    || message.names().any(|name| callback_params.contains(name)))
            {
                continue;
            }

            let mut stat_items = Vec::new();
            let mut send = None;
            for next_stat in stats.iter().skip(index + 1) {
                let TransactionScan { end, replaced } =
                    transaction_end(next_stat, |call| direct_transaction_end(site, call));
                if matches!(end, Some(TransactionEnd::Start)) {
                    break;
                }
                let mut items = Vec::new();
                op_items_outside(
                    site,
                    owner,
                    &block,
                    next_stat.syntax(),
                    &replaced,
                    &mut items,
                );
                stat_items.push(items);
                if let Some(TransactionEnd::Send { answer, .. }) = end {
                    send = Some(answer);
                    break;
                }
            }
            sends.push(HelperSend {
                start_range: start_call.get_range(),
                message,
                stats: stat_items,
                send,
            });
        }
    }
    sends
}

/// The closures between `function_block` and `candidate_block`, innermost first.
fn closures_between(function_block: &LuaBlock, candidate_block: &LuaBlock) -> Vec<LuaClosureExpr> {
    candidate_block
        .syntax()
        .ancestors()
        .take_while(|node| node != function_block.syntax())
        .filter_map(LuaClosureExpr::cast)
        .collect()
}

/// The payload walk of `subtree`, in argument-first evaluation order, with
/// helper calls left as [`NetOpItem::Helper`] steps and calls of `owner`'s
/// parameters as [`NetOpItem::Param`] steps.
fn op_items(
    site: &NetFileSite<'_>,
    owner: Option<LuaSignatureId>,
    block: &LuaBlock,
    subtree: &LuaSyntaxNode,
    out: &mut Vec<NetOpItem>,
) {
    let Some(call_expr) = LuaCallExpr::cast(subtree.clone()) else {
        for child in subtree.children() {
            op_items(site, owner, block, &child, out);
        }
        return;
    };
    if is_call_expr_in_nested_closure(block, &call_expr) {
        return;
    }
    // Lua evaluates the called expression before the arguments, so an op that
    // produces the callee or receiver (`f(net.ReadString())()`,
    // `net.ReadEntity():Remove()`) comes first.
    if let Some(prefix_expr) = call_expr.get_prefix_expr() {
        op_items(site, owner, block, prefix_expr.syntax(), out);
    }
    if let Some(args) = call_expr.get_args_list() {
        for arg in args.get_args() {
            op_items(site, owner, block, arg.syntax(), out);
        }
    }
    let fact = site.call(&call_expr);
    let has_role = matches!(
        &fact,
        Some(crate::db_index::NetCallLookup::Full(fact)) if fact.role.is_some()
    );
    // A parameter holds whatever function the caller passes, so its call is
    // bound per call site rather than to one statically resolved body.
    if !has_role
        && let Some(LuaExpr::NameExpr(name_expr)) = call_expr.get_prefix_expr()
        && let Some(param) = param_ref(site, owner, &name_expr)
    {
        out.push(match param {
            ParamRef::Own(idx) => NetOpItem::Param {
                idx,
                dynamic: is_call_expr_in_dynamic_control_flow(block, &call_expr),
                flow_path: extract_flow_path(site.file_id, block, &call_expr).into_boxed_slice(),
            },
            ParamRef::Other => NetOpItem::Opaque,
        });
        return;
    }
    let Some(fact) = fact else {
        return;
    };
    // A call the metadata recognizes as a net op is a leaf: it never doubles as
    // a helper to expand into.
    match fact {
        crate::db_index::NetCallLookup::TargetOnly(target) => {
            out.push(NetOpItem::Helper {
                target,
                dynamic: is_call_expr_in_dynamic_control_flow(block, &call_expr),
                flow_path: extract_flow_path(site.file_id, block, &call_expr).into_boxed_slice(),
                fn_args: call_fn_args(site, owner, &call_expr).into_boxed_slice(),
                colon_call: call_expr.is_colon_call(),
            });
        }
        crate::db_index::NetCallLookup::Full(fact) => match &fact.role {
            Some(NetCallRole::Payload(op)) => out.push(NetOpItem::Op(Box::new(NetOpEntry {
                op: op.clone(),
                display_name: call_display_name(&call_expr),
                file_id: site.file_id,
                range: call_expr.get_range(),
                dynamic: is_call_expr_in_dynamic_control_flow(block, &call_expr),
                bits: fact
                    .bits_param_idx
                    .and_then(|arg_idx| extract_positive_u32_arg(&call_expr, arg_idx)),
                has_bits_param: fact.bits_param_idx.is_some(),
                data_bytes: fact.data_bytes,
                value_text: extract_write_value_text(&call_expr, op),
                flow_path: extract_flow_path(site.file_id, block, &call_expr),
            }))),
            Some(NetCallRole::Protected { first_arg }) => {
                let Some(args) = call_expr.get_args_list() else {
                    return;
                };
                let Some(callback) = args.get_args().next() else {
                    return;
                };
                let dynamic = is_call_expr_in_dynamic_control_flow(block, &call_expr);
                let flow_path =
                    extract_flow_path(site.file_id, block, &call_expr).into_boxed_slice();
                match fn_arg(site, owner, &callback) {
                    Some(FnArg::Body(target)) => out.push(NetOpItem::Helper {
                        target,
                        dynamic,
                        flow_path,
                        fn_args: positional_args(
                            args.get_args()
                                .skip(*first_arg)
                                .map(|arg| fn_arg(site, owner, &arg)),
                        )
                        .into_boxed_slice(),
                        colon_call: false,
                    }),
                    Some(FnArg::Param(idx)) => out.push(NetOpItem::Param {
                        idx,
                        dynamic,
                        flow_path,
                    }),
                    Some(FnArg::Unknown) => out.push(NetOpItem::Opaque),
                    None => {}
                }
            }
            Some(_) => {}
            None => {
                if let Some(target) = &fact.target {
                    out.push(NetOpItem::Helper {
                        target: target.clone(),
                        dynamic: is_call_expr_in_dynamic_control_flow(block, &call_expr),
                        flow_path: extract_flow_path(site.file_id, block, &call_expr)
                            .into_boxed_slice(),
                        fn_args: call_fn_args(site, owner, &call_expr).into_boxed_slice(),
                        colon_call: call_expr.is_colon_call(),
                    });
                }
            }
        },
    }
}

/// What `name_expr` refers to among parameters, `None` for a name that is no
/// parameter.
fn param_ref(
    site: &NetFileSite<'_>,
    owner: Option<LuaSignatureId>,
    name_expr: &LuaNameExpr,
) -> Option<ParamRef> {
    let decl_id = site
        .db
        .get_reference_index()
        .get_var_reference_decl(&site.file_id, name_expr.get_range())?;
    let LuaDeclExtra::Param {
        idx, signature_id, ..
    } = site.db.get_decl_index().get_decl(&decl_id)?.extra
    else {
        return None;
    };
    Some(if owner == Some(signature_id) {
        ParamRef::Own(idx)
    } else {
        ParamRef::Other
    })
}

/// The functions `call_expr` passes, by argument position: function bodies the
/// file shows, and `owner`'s own parameters passed on.
fn call_fn_args(
    site: &NetFileSite<'_>,
    owner: Option<LuaSignatureId>,
    call_expr: &LuaCallExpr,
) -> Vec<Option<FnArg>> {
    positional_args(
        call_expr
            .get_args_list()
            .into_iter()
            .flat_map(|args| args.get_args())
            .map(|arg| fn_arg(site, owner, &arg)),
    )
}

fn fn_arg(site: &NetFileSite<'_>, owner: Option<LuaSignatureId>, arg: &LuaExpr) -> Option<FnArg> {
    if let LuaExpr::NameExpr(name_expr) = arg
        && let Some(param) = param_ref(site, owner, name_expr)
    {
        return match param {
            ParamRef::Own(idx) => Some(FnArg::Param(idx)),
            ParamRef::Other => Some(FnArg::Unknown),
        };
    }
    let block = resolve_callback_block(arg, site)?;
    Some(FnArg::Body(InFiled::new(
        site.file_id,
        block.syntax().text_range(),
    )))
}

/// The reads of a receive call's callback.
fn receive_reads(
    site: &NetFileSite<'_>,
    owner: Option<LuaSignatureId>,
    call_expr: &LuaCallExpr,
    callback_idx: Option<usize>,
) -> NetReceiveReads {
    // No annotated `callback` role means we cannot know which argument holds the
    // receiver, so treat the reads as unknown rather than as none — asserting an
    // empty read list here would invent count mismatches against every send.
    let Some(callback_idx) = callback_idx else {
        return NetReceiveReads {
            items: None,
            opaque: true,
        };
    };
    let Some(callback_expr) = call_expr
        .get_args_list()
        .and_then(|args| args.get_args().nth(callback_idx))
    else {
        return NetReceiveReads::default();
    };
    if let LuaExpr::NameExpr(name_expr) = &callback_expr
        && let Some(param) = param_ref(site, owner, name_expr)
    {
        return match param {
            ParamRef::Own(idx) => NetReceiveReads {
                items: Some(vec![NetOpItem::Param {
                    idx,
                    dynamic: false,
                    flow_path: Box::default(),
                }]),
                opaque: false,
            },
            ParamRef::Other => NetReceiveReads {
                items: None,
                opaque: true,
            },
        };
    }
    match resolve_callback_block(&callback_expr, site) {
        Some(callback_block) => {
            let mut items = Vec::new();
            op_items(
                site,
                owner,
                &callback_block,
                callback_block.syntax(),
                &mut items,
            );
            NetReceiveReads {
                items: Some(items),
                opaque: false,
            }
        }
        // Inline closure that can't yield a block is malformed — but a bare
        // name reference we couldn't resolve in the file is the common case
        // (callback defined elsewhere). Mark opaque so the mismatch checker
        // skips this flow without losing the counterpart record.
        None => NetReceiveReads {
            items: None,
            opaque: !matches!(callback_expr, LuaExpr::ClosureExpr(_)),
        },
    }
}

/// Resolve the callback block for a `net.Receive` second argument. Handles
/// inline closures (`function() ... end`) and same-file local/global function
/// references (`net.Receive("Msg", doRetrieve)` paired with
/// `local function doRetrieve() ... end` or `local doRetrieve = function() ... end`).
fn resolve_callback_block(callback_expr: &LuaExpr, site: &NetFileSite<'_>) -> Option<LuaBlock> {
    if let LuaExpr::ClosureExpr(closure_expr) = callback_expr {
        return closure_expr.get_block();
    }
    let LuaExpr::NameExpr(name_expr) = callback_expr else {
        return None;
    };
    site.bare_block(name_expr.get_name_text()?.as_str())
}

/// The body block at a helper-registry entry: the registry files each body by
/// its block, so the entry names it without reading the body.
fn resolve_registry_entry(file_id: &FileId, syntax_id: &LuaSyntaxId) -> HelperId {
    InFiled::new(*file_id, syntax_id.get_range())
}

/// The function body a call expands into.
fn resolve_call_to_function_block(
    root_file_id: FileId,
    call_expr: &LuaCallExpr,
    helper_registry: &HelperRegistry,
    syntax: &FileNetSyntax,
    signature_id: Option<LuaSignatureId>,
    db: &DbIndex,
) -> Option<HelperId> {
    // Direct global member calls have a stable symbol identity even when
    // duplicate declarations make the inferred signature winner dependent on
    // index order. Resolve that identity through the deterministic registry.
    // Aliases and locals take the signature-identity path below.
    if !call_expr_has_shadowing_local_root(db, root_file_id, call_expr)
        && let Some(call_path) = call_expr.get_access_path()
    {
        let call_path = call_path.strip_prefix("_G.").unwrap_or(&call_path);
        let global_id = GlobalId::new(call_path);
        if let Some((file_id, syntax_id)) = helper_registry.global(&global_id) {
            return Some(resolve_registry_entry(file_id, syntax_id));
        }
    }

    if let Some(signature_id) = signature_id
        && let Some((file_id, syntax_id)) = helper_registry.signature(&signature_id)
    {
        return Some(resolve_registry_entry(file_id, syntax_id));
    }

    // Pre-analysis can run before every local/global callable type cache is
    // available. Preserve lexical same-file wrapper expansion only when the
    // written bare name identifies exactly one function body in that file.
    if let Some(LuaExpr::NameExpr(name_expr)) = call_expr.get_prefix_expr()
        && let Some(name) = name_expr.get_name_text()
        && let Some(block) = syntax.bare.get(name.as_str())
    {
        return Some(InFiled::new(root_file_id, *block));
    }

    // An exact signature without an indexed body (for example a native panel
    // method) is not a call to some other receiver's same-named Lua helper.
    // Keep name-only fallback for unresolved, genuinely dynamic receivers.
    if signature_id.is_none()
        && call_expr.is_colon_call()
        && let Some(LuaExpr::IndexExpr(index_expr)) = call_expr.get_prefix_expr()
        && let Some(LuaIndexKey::Name(method_token)) = index_expr.get_index_key()
    {
        let method_name = SmolStr::new(method_token.get_name_text());
        if let Some((file_id, syntax_id)) = helper_registry.method(&method_name) {
            return Some(resolve_registry_entry(file_id, syntax_id));
        }
    }

    None
}

/// The net role of `call_expr`, which targets `signature_id`, from signature metadata.
fn net_call_role(
    db: &DbIndex,
    file_id: FileId,
    call_expr: &LuaCallExpr,
    signature_id: LuaSignatureId,
) -> Option<NetCallRole> {
    if let Some(LuaExpr::NameExpr(name)) = call_expr.get_prefix_expr()
        && let Some(first_arg) = match name.get_name_text().as_deref() {
            Some("pcall") => Some(1),
            Some("xpcall") => Some(2),
            _ => None,
        }
        && db
            .get_reference_index()
            .get_var_reference_decl(&file_id, name.get_range())
            .is_none()
    {
        let provider = signature_id.get_file_id();
        if db.get_module_index().get_workspace_id(provider) == Some(crate::WorkspaceId::STD)
            || super::super::common::gmod_global_provider(db, file_id, provider).is_some()
        {
            return Some(NetCallRole::Protected { first_arg });
        }
    }
    let index = db.get_signature_index();
    let traits = index.get_traits(&signature_id)?;
    let call_arg_idx = |param_idx| {
        param_idx_to_call_arg_idx(
            param_idx,
            call_expr.is_colon_call(),
            traits.is_colon_define(),
        )
    };

    if let Some(mut send_kind) = crate::db_index::signature_net_send(db, signature_id) {
        send_kind.target_arg_idx = send_kind.target_arg_idx.and_then(call_arg_idx);
        return Some(NetCallRole::Send(send_kind));
    }
    if let Some(descriptor) = crate::db_index::signature_net_payload(db, signature_id) {
        return Some(NetCallRole::Payload(descriptor));
    }
    if !traits.has_call_arg_roles() {
        return None;
    }

    let signature = index.get_declared(&signature_id)?;
    for param_idx in 0..signature.params.len() {
        let Some(role) = crate::db_index::find_best_call_arg_role_for_param(
            signature,
            param_idx,
            crate::db_index::GMOD_DOMAIN_NET_MESSAGE,
            &["start", "receive"],
        ) else {
            continue;
        };
        return match role.role.as_str() {
            "start" => Some(NetCallRole::Start {
                message_idx: call_arg_idx(param_idx)?,
            }),
            "receive" => Some(NetCallRole::Receive {
                message_idx: call_arg_idx(param_idx)?,
                callback_idx: crate::db_index::signature_net_callback_param_idx(signature)
                    .and_then(call_arg_idx),
            }),
            _ => None,
        };
    }
    None
}

/// Index of the bit-width parameter, from the `gmod.net_payload`/`bits` role.
fn bits_param_idx(
    db: &DbIndex,
    call_expr: &LuaCallExpr,
    signature_id: LuaSignatureId,
) -> Option<usize> {
    let traits = db.get_signature_index().get_traits(&signature_id)?;
    if !traits.has_call_arg_roles() {
        return None;
    }
    let param_idx = crate::db_index::signature_net_bits_param_idx(db, signature_id)?;
    param_idx_to_call_arg_idx(
        param_idx,
        call_expr.is_colon_call(),
        traits.is_colon_define(),
    )
}

/// Data reads and writes use a separate byte-count argument, not a bit-width
/// role. Use the declared parameter so aliases have the same argument layout.
fn data_length_arg_idx(
    db: &DbIndex,
    call_expr: &LuaCallExpr,
    signature_id: LuaSignatureId,
) -> Option<usize> {
    let signature = db.get_signature_index().get_declared(&signature_id)?;
    let param_idx = signature
        .params
        .iter()
        .position(|name| name.as_str() == "length")?;
    param_idx_to_call_arg_idx(
        param_idx,
        call_expr.is_colon_call(),
        signature.is_colon_define,
    )
}

/// Every call's net message flows in `id.file_id`.
///
/// Reads the file's net call facts and the summaries of the helpers its calls
/// expand into, assembling the file's network data once.
pub(crate) fn evaluate_net_flows(
    db: &mut DbIndex,
    id: crate::db_index::derivation::DerivationId,
    syntax: &FileNetSyntax,
    compositions: &mut NetCompositions,
    mut infer_write: impl FnMut(&DbIndex, LuaExpr) -> Option<LuaType>,
) {
    if !db.get_emmyrc().gmod.enabled {
        return;
    }
    let file_id = id.file_id;
    let Some(root) = db
        .get_vfs()
        .get_syntax_tree(&file_id)
        .map(|tree| tree.get_chunk_node())
    else {
        return;
    };
    let mut file_flows = rustc_hash::FxHashMap::default();
    {
        let mut ctx = NetCollectCtx {
            site: NetFileSite::new(db, file_id, &root, syntax),
            memo: HelperMemo::default(),
            compositions,
        };
        let mut snapshots = rustc_hash::FxHashMap::default();
        let mut dynamic_starts = Vec::new();
        for call_expr in root.descendants::<LuaCallExpr>() {
            let fact = match ctx.site.call(&call_expr) {
                Some(crate::db_index::NetCallLookup::Full(fact)) => Some(fact),
                _ => None,
            };
            let role = fact.as_ref().and_then(|fact| fact.role.as_ref());
            let candidate = fact.as_ref().is_some_and(|fact| fact.candidate);
            let mut flows = collect_call_flows(&mut ctx, &call_expr, role, candidate);
            if fact.as_ref().is_some_and(|fact| fact.takes_receive) {
                flows.receive_flows.extend(handed_receive_flows(&call_expr));
            }
            match role {
                Some(NetCallRole::Payload(op))
                    if op.is_write()
                        && !db
                            .get_gmod_network_index()
                            .has_primitive_read(&op.wire_format) =>
                {
                    flows.write_value_type = call_expr
                        .get_args_list()
                        .and_then(|args| args.get_args().next())
                        .and_then(|value| {
                            if let Some(backing) = payload_metatable_backing(db, file_id, &value) {
                                // The metatable's index type is a lookup fallback, not
                                // a value the writer actually serializes.
                                return Some(infer_write(db, backing).unwrap_or(LuaType::Table));
                            }
                            infer_write(db, value)
                        })
                        .filter(|typ| !typ.is_unknown() && !typ.is_any() && !typ.is_never())
                        .map(|typ| {
                            let typ = crate::db_index::widen_literal_type_for_assignment(&typ);
                            // A field may be definite at this write but optional at another.
                            snapshots.clear();
                            snapshot_payload_type(db, file_id, &call_expr, &typ, &mut snapshots)
                        });
                }
                Some(NetCallRole::Receive {
                    callback_idx: Some(idx),
                    ..
                }) => {
                    if let Some(arg) = call_expr
                        .get_args_list()
                        .and_then(|args| args.get_args().nth(*idx))
                    {
                        file_flows
                            .entry(arg.get_range())
                            .or_insert_with(CallFlows::default)
                            .read_owner = Some(NetReadOwner::Registration(InFiled::new(
                            file_id,
                            call_expr.get_range(),
                        )));
                    }
                }
                None if candidate => {
                    if let Some(prefix) = call_expr.get_prefix_expr()
                        && let Some(owner) = net_read_owner(db, file_id, &call_expr)
                    {
                        file_flows
                            .entry(prefix.get_range())
                            .or_insert_with(CallFlows::default)
                            .read_owner = Some(owner);
                    }
                }
                _ => {}
            }
            if flows.dynamic_client_send
                && let Some(NetCallRole::Start { message_idx }) = role
            {
                dynamic_starts.push((call_expr.clone(), *message_idx));
            }
            if !flows.is_empty() {
                let slot = file_flows.entry(call_expr.get_range()).or_default();
                flows.read_owner = slot.read_owner.take();
                *slot = flows;
            }
        }
        for (start, message_idx) in dynamic_starts {
            if local_start_covered_by_callers(&ctx.site, &start, message_idx, &file_flows)
                && let Some(flows) = file_flows.get_mut(&start.get_range())
            {
                flows.dynamic_client_send = false;
            }
        }
    }
    db.get_gmod_network_index_mut()
        .set_file_call_flows(file_id, file_flows);
}

pub(crate) fn net_read_owner(
    db: &DbIndex,
    file_id: FileId,
    call: &LuaCallExpr,
) -> Option<NetReadOwner> {
    let closure = call.syntax().ancestors().find_map(LuaClosureExpr::cast)?;
    let parent = closure.syntax().parent()?;
    if let Some(args) = glua_parser::LuaCallArgList::cast(parent.clone()) {
        let registration = args.get_parent::<LuaCallExpr>()?;
        return Some(NetReadOwner::Registration(InFiled::new(
            file_id,
            registration.get_range(),
        )));
    }
    if let Some(decl) = closure_local_decl_id(file_id, &closure) {
        return Some(NetReadOwner::Local(decl));
    }
    let var = LuaFuncStat::cast(parent)?.get_func_name()?;
    let (name, global) = match &var {
        LuaVarExpr::NameExpr(expr) => {
            if db
                .get_reference_index()
                .get_var_reference_decl(&file_id, expr.get_range())
                .and_then(|id| db.get_decl_index().get_decl(&id))
                .is_some_and(|decl| decl.is_local())
            {
                return None;
            }
            (expr.get_name_text()?, true)
        }
        LuaVarExpr::IndexExpr(expr) => (
            SmolStr::new(expr.get_name_token()?.get_name_text()),
            matches!(expr.get_prefix_expr(), Some(LuaExpr::NameExpr(prefix)) if prefix.get_name_text().as_deref() == Some("_G")),
        ),
    };
    Some(NetReadOwner::Named {
        definition: InFiled::new(file_id, var.get_range()),
        name,
        global,
    })
}

/// A complete local sender may be dynamic in its body but concrete at every
/// caller. Only discard the fallback when each reference is a direct call that
/// actually materialized this exact start, and the name uses unchanged formals.
fn local_start_covered_by_callers(
    site: &NetFileSite<'_>,
    start: &LuaCallExpr,
    message_idx: usize,
    flows: &HashMap<TextRange, CallFlows>,
) -> bool {
    let Some(closure) = start.syntax().ancestors().find_map(LuaClosureExpr::cast) else {
        return false;
    };
    let Some(decl) = closure_local_decl_id(site.file_id, &closure) else {
        return false;
    };
    let refs = site.db.get_reference_index();
    let Some(decl_refs) = refs.decl_references(&decl) else {
        return false;
    };
    if decl_refs.is_written_after_declaration(decl.position) {
        return false;
    }
    let Some(message) = start
        .get_args_list()
        .and_then(|args| args.get_args().nth(message_idx))
    else {
        return false;
    };
    let signature = Some(LuaSignatureId::from_closure(site.file_id, &closure));
    for name in message.syntax().descendants().filter_map(LuaNameExpr::cast) {
        if !matches!(param_ref(site, signature, &name), Some(ParamRef::Own(_)))
            || refs
                .get_var_reference_decl(&site.file_id, name.get_range())
                .and_then(|decl| refs.decl_references(&decl).map(|cells| (decl, cells)))
                .is_none_or(|(decl, cells)| cells.is_written_after_declaration(decl.position))
        {
            return false;
        }
    }
    let origin = crate::db_index::NetFlowOrigin {
        file_id: site.file_id,
        start_range: start.get_range(),
    };
    let mut calls = decl_refs
        .cells
        .iter()
        .filter(|cell| !cell.is_write)
        .peekable();
    calls.peek().is_some()
        && calls.all(|cell| {
            let Some(name) = site
                .root
                .covering_element(cell.range)
                .ancestors()
                .find_map(LuaNameExpr::cast)
                .filter(|name| name.get_range() == cell.range)
            else {
                return false;
            };
            let Some(call) = name.get_parent::<LuaCallExpr>() else {
                return false;
            };
            call.get_prefix_expr()
                .is_some_and(|prefix| prefix.get_range() == cell.range)
                && flows.get(&call.get_range()).is_some_and(|flows| {
                    flows
                        .send_flows
                        .iter()
                        .any(|flow| flow.materialized_from.as_ref() == Some(&origin))
                })
        })
}

/// A direct setmetatable result (including one held in a stable local) has
/// the raw storage of its first argument, not the fallback's members.
fn payload_metatable_backing(db: &DbIndex, file_id: FileId, value: &LuaExpr) -> Option<LuaExpr> {
    let mut backing = None;
    let mut value = value.clone();
    while let Some(operand) = payload_metatable_operand(db, file_id, value) {
        value = operand.clone();
        backing = Some(operand);
    }
    backing
}

fn payload_metatable_operand(db: &DbIndex, file_id: FileId, value: LuaExpr) -> Option<LuaExpr> {
    let LuaExpr::CallExpr(call) = stable_payload_value(db, file_id, value)? else {
        return None;
    };
    if !crate::compilation::analyzer::is_bound_setmetatable_call(db, file_id, &call) {
        return None;
    }
    if let Some(LuaExpr::NameExpr(name)) = call.get_prefix_expr()
        && !crate::compilation::analyzer::is_unshadowed_metatable_name(db, file_id, &name)
    {
        return None;
    }
    let args = call.get_args_list()?;
    let mut args = args.get_args();
    let backing = args.next()?;
    args.next()?;
    args.next().is_none().then_some(backing)
}

fn stable_payload_value(db: &DbIndex, file_id: FileId, mut value: LuaExpr) -> Option<LuaExpr> {
    let refs = db.get_reference_index();
    loop {
        match value {
            LuaExpr::ParenExpr(paren) => value = paren.get_expr()?,
            LuaExpr::NameExpr(name) => {
                let decl = refs.get_var_reference_decl(&file_id, name.get_range())?;
                if refs
                    .decl_references(&decl)?
                    .is_written_after_declaration(decl.position)
                {
                    return None;
                }
                let (0, initializer) = crate::semantic::local_initializer_expr(db, decl)? else {
                    return None;
                };
                // An earlier initializer is a proof against re-entering the same binding.
                if initializer.get_position() >= name.get_position() {
                    return None;
                }
                value = initializer;
            }
            _ => return Some(value),
        }
    }
}

/// A stable payload initialized in the write's own block, with the tables its
/// literal builds in place, is fresh for each execution of that block. Do not
/// assume source order for tables reused by a closure or an outer loop, or
/// where a label can skip the initialization.
fn payload_is_fresh_in_write_block(
    db: &DbIndex,
    file_id: FileId,
    call: &LuaCallExpr,
    range: &InFiled<TextRange>,
) -> bool {
    if range.file_id != file_id || range.value.end() > call.get_position() {
        return false;
    }
    let Some((block, stat)) = call_stat_in_block(call) else {
        return false;
    };
    if !block.get_range().contains_range(range.value) {
        return false;
    }
    let Some(value) = call
        .get_args_list()
        .and_then(|args| args.get_args().next())
        .and_then(|value| stable_payload_value(db, file_id, value))
    else {
        return false;
    };
    let value = payload_metatable_backing(db, file_id, &value).unwrap_or(value);
    let Some(LuaExpr::TableExpr(literal)) = stable_payload_value(db, file_id, value) else {
        return false;
    };
    if !literal
        .syntax()
        .node_at_range(range.value, |kind| LuaTableExpr::can_cast(kind.into()))
        .is_some_and(|table| table.ancestors().find_map(LuaBlock::cast) == Some(block))
    {
        return false;
    }
    !std::iter::successors(stat.syntax().prev_sibling(), |node| node.prev_sibling())
        .take_while(|node| node.text_range().start() >= range.value.end())
        .any(|node| matches!(LuaStat::cast(node), Some(LuaStat::LabelStat(_))))
}

fn snapshot_payload_type(
    db: &DbIndex,
    file_id: FileId,
    call: &LuaCallExpr,
    typ: &LuaType,
    memo: &mut rustc_hash::FxHashMap<LuaType, LuaType>,
) -> LuaType {
    match typ {
        LuaType::Union(union) => LuaType::from_inferred_vec(
            union
                .types()
                .map(|member| snapshot_payload_type(db, file_id, call, member, memo))
                .collect(),
        ),
        LuaType::TableConst(range) => {
            if let Some(snapshot) = memo.get(typ) {
                return snapshot.clone();
            }
            // A cyclic table cannot be copied over the wire.
            memo.insert(typ.clone(), LuaType::Table);
            let mut own = std::collections::BTreeMap::<_, (Vec<_>, bool)>::new();
            let mut fresh_in_write_block = None;
            for member in db
                .get_member_index()
                .get_members(&crate::LuaMemberOwner::Element(range.clone()))
                .into_iter()
                .flatten()
            {
                let later_in_source = member.is_assignment_define()
                    && member.get_file_id() == file_id
                    && member.get_range().start() >= call.get_range().end();
                if later_in_source
                    && *fresh_in_write_block.get_or_insert_with(|| {
                        payload_is_fresh_in_write_block(db, file_id, call, range)
                    })
                    && db
                        .get_member_index()
                        .member_function_scope_range(member.get_id())
                        == call
                            .ancestors::<LuaClosureExpr>()
                            .next()
                            .map(|expr| expr.get_range())
                {
                    // WriteTable copies the current bytes, not the table's
                    // state when the message is eventually broadcast.
                    continue;
                }

                let typ = db
                    .get_type_index()
                    .get_type_cache(&member.get_id().into())
                    .map(|cache| cache.as_type().clone())
                    .unwrap_or(LuaType::Unknown);
                let (types, present) = own.entry(member.get_key().clone()).or_default();
                types.push(typ);
                *present = *present
                    || (!later_in_source && payload_member_is_present(db, member, file_id, call));
            }
            let mut fields = std::collections::BTreeMap::new();
            let mut index_access = Vec::new();
            for (key, (mut types, present)) in own {
                if !present {
                    types.push(LuaType::Nil);
                }
                let field = LuaType::from_inferred_vec(types);
                if field.is_never() {
                    continue;
                }
                let field = snapshot_payload_type(db, file_id, call, &field, memo);
                match key {
                    LuaMemberKey::ExprType(key) => index_access.push((*key, field)),
                    key => {
                        fields.insert(key, field);
                    }
                }
            }
            let snapshot =
                LuaType::from(crate::LuaObjectType::new_with_fields(fields, index_access));
            memo.insert(typ.clone(), snapshot.clone());
            snapshot
        }
        _ => typ.clone(),
    }
}

/// A conditional-only assignment does not guarantee a stored key, unless
/// the payload is written after it in the same executed block.
fn payload_member_is_present(
    db: &DbIndex,
    member: &crate::LuaMember,
    file_id: FileId,
    call: &LuaCallExpr,
) -> bool {
    if !member.is_assignment_define() {
        return true;
    }
    // An indexed write in a separate helper does not prove that helper ran
    // before this serialization. Keep its value as optional evidence.
    if let Some(scope) = db
        .get_member_index()
        .member_function_scope_range(member.get_id())
        && (member.get_file_id() != file_id || !scope.contains_range(call.get_range()))
    {
        return false;
    }
    if !crate::compilation::analyzer::is_member_assignment_in_conditional_branch(
        db,
        member.get_id(),
    ) {
        return true;
    }
    if member.get_file_id() != file_id || member.get_range().end() >= call.get_position() {
        return false;
    }

    let Some(node) = db
        .get_vfs()
        .syntax_node_around(&file_id, member.get_syntax_id())
    else {
        return false;
    };
    node.ancestors()
        .find_map(LuaBlock::cast)
        .is_some_and(|block| {
            block.get_range().contains_range(call.get_range())
                && node.ancestors().find_map(LuaClosureExpr::cast)
                    == call.ancestors::<LuaClosureExpr>().next()
        })
}

/// The flows `call_expr` starts, receives or materializes: the receive it
/// registers, the send written at it, the send of a wrapper that holds it, and
/// the sends of the helper it calls.
fn collect_call_flows(
    ctx: &mut NetCollectCtx<'_>,
    call_expr: &LuaCallExpr,
    role: Option<&NetCallRole>,
    candidate: bool,
) -> CallFlows {
    let mut flows = CallFlows::default();
    let has_literal = call_has_literal_string_arg(call_expr);
    let is_start = matches!(role, Some(NetCallRole::Start { .. }));
    if candidate {
        let receive_flows = collect_net_receive_flows(ctx, call_expr);
        if !receive_flows.is_empty() {
            flows.receive_flows.extend(receive_flows);
        } else if has_literal {
            collect_receive_flows_from_helper_call(ctx, call_expr, &mut flows.receive_flows);
        }
    }
    let mut send_flows = Vec::new();
    if (has_literal || is_start)
        && let Some((block, stat)) = call_stat_in_block(call_expr)
    {
        send_flows.extend(collect_net_send_flows(
            ctx,
            &block,
            &stat,
            call_expr,
            &mut flows.dynamic_client_send,
        ));
        if has_literal {
            send_flows.extend(collect_wrapped_net_send_flows(
                ctx, &block, &stat, call_expr,
            ));
        }
    }
    if candidate {
        send_flows.extend(collect_unannotated_net_wrapper_send_flows(ctx, call_expr));
    }
    for flow in send_flows {
        if !flows.send_flows.contains(&flow) {
            flows.send_flows.push(flow);
        }
    }
    flows
}

/// The statement `call_expr` is, and the block that holds it.
fn call_stat_in_block(call_expr: &LuaCallExpr) -> Option<(LuaBlock, LuaStat)> {
    let stat = LuaStat::cast(call_expr.syntax().parent()?)?;
    if call_expr_from_stat(&stat)?.syntax() != call_expr.syntax() {
        return None;
    }
    let block = LuaBlock::cast(stat.syntax().parent()?)?;
    Some((block, stat))
}

/// The statements that follow `stat` in its block.
fn stats_after(stat: &LuaStat) -> impl Iterator<Item = LuaStat> {
    std::iter::successors(stat.syntax().next_sibling(), |node| node.next_sibling())
        .filter_map(LuaStat::cast)
}

/// One call's flow collection: its own syntax and the facts around it, the
/// evaluation's compositions under the call's bindings, and the file's
/// compositions that depend on no caller.
struct NetCollectCtx<'a> {
    site: NetFileSite<'a>,
    memo: HelperMemo,
    compositions: &'a mut NetCompositions,
}

impl NetCollectCtx<'_> {
    /// A helper's summary, read as that summary alone.
    fn helper(&self, id: &HelperId) -> Arc<NetHelper> {
        helper_summary(self.site.db, id)
    }

    fn reach(&mut self, id: &HelperId) -> NetReach {
        let db = self.site.db;
        composed(&mut self.compositions.reach, id, || reach_walk(db, id))
    }

    fn send(&mut self, id: &HelperId) -> Option<HelperSendAnswer> {
        let db = self.site.db;
        composed(&mut self.compositions.send, id, || send_walk(db, id))
    }

    /// The payload walk of a helper's expansion, in both directions.
    fn ops(&mut self, id: &HelperId) -> Arc<Vec<ComposedOp>> {
        let db = self.site.db;
        composed(&mut self.compositions.ops, id, || helper_walk(db, id))
    }

    /// Whether expanding `id` never reaches a helper already being expanded.
    /// Such an expansion leaves nothing out for any root, so its registrations
    /// answer for every caller; one that can re-enter a helper registers
    /// whatever that helper's position in the root's expansion lets it.
    fn cut_free(&mut self, id: &HelperId) -> bool {
        self.cut_free_walk(id, &mut Vec::new())
    }

    fn cut_free_walk(&mut self, id: &HelperId, path: &mut Vec<HelperId>) -> bool {
        if let Some(&known) = self.memo.cut_free.get(id) {
            return known;
        }
        if path.contains(id) {
            return false;
        }
        let helper = self.helper(id);
        path.push(id.clone());
        let cut_free = helper
            .calls
            .iter()
            .filter(|call| !call.nested() && call.role.is_none())
            .filter_map(|call| call.target.as_ref())
            .all(|target| !self.reach(target).receive || self.cut_free_walk(target, path));
        path.pop();
        self.memo.cut_free.insert(id.clone(), cut_free);
        cut_free
    }
}

/// A file's compositions of the helpers its calls expand into that depend on
/// no caller, for one pass: each walks the helper from itself as the root, and
/// keeps what it read so a call reusing it records those reads as its own.
#[derive(Default)]
pub(crate) struct NetCompositions {
    reach: HashMap<HelperId, (NetReach, Provenance)>,
    send: HashMap<HelperId, (Option<HelperSendAnswer>, Provenance)>,
    ops: HashMap<HelperId, (Arc<Vec<ComposedOp>>, Provenance)>,
}

/// `memo`'s composition of `id` while what it read holds, those reads
/// recorded into the evaluation; otherwise `compose`'s, kept with its reads
/// when they vouch for it.
fn composed<V: Clone>(
    memo: &mut HashMap<HelperId, (V, Provenance)>,
    id: &HelperId,
    compose: impl FnOnce() -> V,
) -> V {
    if let Some((value, provenance)) = memo.get(id)
        && derivation::reuse(provenance, 0, &[], None) == Reuse::Held
    {
        return value.clone();
    }
    let frame = derivation::open_frame();
    let value = compose();
    match frame.and_then(|frame| derivation::close_frame(frame, 0).ok()) {
        Some(provenance) => {
            memo.insert(id.clone(), (value.clone(), provenance));
        }
        None => {
            memo.remove(id);
        }
    }
    value
}

/// A helper's summary; a body without one contributes nothing.
fn helper_summary(db: &DbIndex, id: &HelperId) -> Arc<NetHelper> {
    db.get_net_helper::<NetHelper>(id).unwrap_or_default()
}

type HelperBindingsKey = (HelperId, Vec<(String, String)>);

/// A helper's bindings together with the functions bound to its parameters.
type HelperBoundKey = (HelperId, Vec<(String, String)>, Vec<Option<HelperId>>);

type HelperSendAnswer = (NetSendKind, Option<String>);

/// A helper-derived send transaction without the call-site origin, which the
/// caller stamps.
#[derive(Clone)]
struct CachedSendBody {
    message_name: String,
    writes: Vec<NetOpEntry>,
    send_kind: NetSendKind,
    send_target: Option<String>,
    /// Whether `writes` may miss what a caller-supplied function writes.
    writes_opaque: bool,
    materialized_from: Option<crate::db_index::NetFlowOrigin>,
}

/// A helper-derived receive transaction without the call-site range.
#[derive(Clone)]
struct CachedReceiveBody {
    message_name: String,
    reads: Vec<NetOpEntry>,
    reads_opaque: bool,
}

/// One evaluation's compositions under the caller's bindings, which can
/// depend on the literals the caller binds, so each key carries the
/// bindings. A receive body is stored only for a helper whose expansion
/// cannot re-enter one already being expanded: where it can, what the
/// expansion leaves out depends on which helpers the root had open, so
/// another root cannot answer with it.
#[derive(Default)]
struct HelperMemo {
    /// The consensus `net.Start` message.
    start_message: HashMap<HelperBindingsKey, Option<String>>,
    send_body: HashMap<HelperBoundKey, Vec<CachedSendBody>>,
    receive_body: HashMap<HelperBoundKey, Vec<CachedReceiveBody>>,
    cut_free: HashMap<HelperId, bool>,
}

/// The transaction written at `call_expr`, a statement of `block`: the
/// `net.Start` or helper call, the payload statements after it, and the send
/// that ends it.
fn collect_net_send_flows(
    ctx: &mut NetCollectCtx<'_>,
    block: &LuaBlock,
    stat: &LuaStat,
    call_expr: &LuaCallExpr,
    dynamic_client_send: &mut bool,
) -> Vec<NetSendFlow> {
    let role = ctx.site.role(call_expr);
    let message_names = match role {
        Some(NetCallRole::Start { message_idx }) => {
            extract_static_string_arg_values(call_expr, message_idx)
        }
        Some(_) => Vec::new(),
        None => resolve_helper_start_message(ctx, call_expr)
            .into_iter()
            .collect(),
    };
    let dynamic = message_names.is_empty()
        && matches!(role, Some(NetCallRole::Start { message_idx })
        if call_expr.get_args_list().and_then(|args| args.get_args().nth(message_idx))
            .is_some_and(|arg| static_string_values(&arg).is_none()));
    if message_names.is_empty() && !dynamic {
        return Vec::new();
    }

    let dynamic_client = dynamic
        && ctx
            .site
            .db
            .get_gmod_infer_index()
            .get_realm_at_offset(&ctx.site.file_id, call_expr.get_position())
            != GmodRealm::Client;
    let mut writes = Vec::new();
    // A start or send helper's own writes, around the start or send it makes,
    // are not composed: one that can write leaves the payload unknown.
    let mut writes_opaque = helper_writes(ctx, call_expr);
    let mut send = None;

    for next_stat in stats_after(stat) {
        let TransactionScan { end, replaced } =
            transaction_end(&next_stat, |call| helper_transaction_end(ctx, call));
        match end {
            Some(TransactionEnd::Start) => return Vec::new(),
            Some(TransactionEnd::Send { call, answer }) => {
                // A send helper's own writes are not composed: one that can
                // write leaves the payload unknown.
                if is_whole_stat(&next_stat, &call) {
                    writes_opaque |= helper_writes(ctx, &call);
                } else {
                    collect_net_write_ops_from_stat(
                        ctx,
                        block,
                        &next_stat,
                        &replaced,
                        &mut writes,
                        &mut writes_opaque,
                    );
                }
                let (send_kind, send_target) = answer;
                send = Some((
                    call.get_range(),
                    send_kind,
                    send_target,
                    call_display_name(&call),
                ));
                break;
            }
            None => {}
        }

        collect_net_write_ops_from_stat(
            ctx,
            block,
            &next_stat,
            &replaced,
            &mut writes,
            &mut writes_opaque,
        );
    }

    let Some((send_range, send_kind, send_target, send_display_name)) = send else {
        *dynamic_client_send = dynamic_client;
        return Vec::new();
    };
    if dynamic {
        *dynamic_client_send = dynamic_client && send_kind.receiver_realm != GmodRealm::Server;
        return Vec::new();
    }
    send_flow_per_name(
        message_names,
        NetSendFlow {
            message_name: String::new(),
            start_range: call_expr.get_range(),
            writes,
            send_range,
            send_kind,
            send_display_name,
            send_target,
            is_wrapped: false,
            writes_opaque,
            materialized_from: None,
        },
    )
}

/// `flow` once for each name its start can send.
fn send_flow_per_name(message_names: Vec<String>, flow: NetSendFlow) -> Vec<NetSendFlow> {
    message_names
        .into_iter()
        .map(|message_name| NetSendFlow {
            message_name,
            ..flow.clone()
        })
        .collect()
}

/// What ends a `net.Start` transaction in a statement that follows it.
enum TransactionEnd {
    /// Another message starts first: the transaction ends unsent.
    Start,
    /// `call` sends the message.
    Send {
        call: LuaCallExpr,
        answer: HelperSendAnswer,
    },
}

/// How a statement after a `net.Start` bears on that transaction.
struct TransactionScan {
    /// The first call that ends the transaction, if any.
    end: Option<TransactionEnd>,
    /// The parts that belong to a message another start in a branch or loop
    /// body begins, from that start to the end of its body.
    replaced: Vec<TextRange>,
}

/// The first call of `stat` that ends a transaction, in document order and
/// at any depth, so a send chosen in an `if`/`else` ends it as a send
/// statement does. Calls in closures `stat` defines run later and are skipped.
/// A start in a branch or loop body ends the transaction only on the paths
/// that run it, so the rest of that body belongs to the started message and
/// the search goes on after it.
fn transaction_end(
    stat: &LuaStat,
    mut classify: impl FnMut(&LuaCallExpr) -> Option<TransactionEnd>,
) -> TransactionScan {
    let mut nodes = stat.syntax().preorder();
    let mut replaced = Vec::<TextRange>::new();
    while let Some(event) = nodes.next() {
        let rowan::WalkEvent::Enter(node) = event else {
            continue;
        };
        if replaced
            .last()
            .is_some_and(|range| range.contains_range(node.text_range()))
            || LuaClosureExpr::can_cast(node.kind().into())
        {
            nodes.skip_subtree();
            continue;
        }
        let Some(call) = LuaCallExpr::cast(node) else {
            continue;
        };
        match classify(&call) {
            Some(TransactionEnd::Start) => match conditional_body(stat, &call) {
                Some(body) => replaced.push(TextRange::new(
                    call.get_range().start(),
                    body.syntax().text_range().end(),
                )),
                None => {
                    return TransactionScan {
                        end: Some(TransactionEnd::Start),
                        replaced,
                    };
                }
            },
            end @ Some(_) => return TransactionScan { end, replaced },
            None => {}
        }
    }
    TransactionScan {
        end: None,
        replaced,
    }
}

/// The innermost branch or loop body of `stat` that holds `call`, if any: a
/// `do` block and a `repeat` body always run, so neither is one.
fn conditional_body(stat: &LuaStat, call: &LuaCallExpr) -> Option<LuaBlock> {
    call.syntax()
        .ancestors()
        .filter_map(LuaBlock::cast)
        .take_while(|block| {
            stat.syntax()
                .text_range()
                .contains_range(block.syntax().text_range())
        })
        .find(|block| {
            !block.syntax().parent().is_some_and(|parent| {
                let kind = parent.kind().into();
                glua_parser::LuaDoStat::can_cast(kind) || glua_parser::LuaRepeatStat::can_cast(kind)
            })
        })
}

/// [`op_items`] of `subtree` without the parts in `replaced`, which belong to
/// another message. They never lie inside a call outside a closure, so walking
/// down to them visits what `op_items` would.
fn op_items_outside(
    site: &NetFileSite<'_>,
    owner: Option<LuaSignatureId>,
    block: &LuaBlock,
    subtree: &LuaSyntaxNode,
    replaced: &[TextRange],
    out: &mut Vec<NetOpItem>,
) {
    let range = subtree.text_range();
    if replaced.iter().any(|part| part.contains_range(range)) {
        return;
    }
    if !replaced.iter().any(|part| {
        range
            .intersect(*part)
            .is_some_and(|shared| !shared.is_empty())
    }) {
        op_items(site, owner, block, subtree, out);
        return;
    }
    for child in subtree.children() {
        op_items_outside(site, owner, block, &child, replaced, out);
    }
}

/// How a call ends a transaction through its own net role.
fn direct_transaction_end(site: &NetFileSite<'_>, call: &LuaCallExpr) -> Option<TransactionEnd> {
    match site.role(call)? {
        NetCallRole::Start { .. } => Some(TransactionEnd::Start),
        NetCallRole::Send(send_kind) => Some(TransactionEnd::Send {
            call: call.clone(),
            answer: (send_kind, extract_send_target_text(call, send_kind)),
        }),
        _ => None,
    }
}

/// How a call ends a transaction through its role or the helper it calls.
fn helper_transaction_end(
    ctx: &mut NetCollectCtx<'_>,
    call: &LuaCallExpr,
) -> Option<TransactionEnd> {
    if ctx.site.role(call).is_some() {
        return direct_transaction_end(&ctx.site, call);
    }
    if resolve_helper_start_message(ctx, call).is_some() {
        return Some(TransactionEnd::Start);
    }
    resolve_helper_send(ctx, call).map(|answer| TransactionEnd::Send {
        call: call.clone(),
        answer,
    })
}

/// Whether `call` is the whole of `stat`, rather than a call inside it.
fn is_whole_stat(stat: &LuaStat, call: &LuaCallExpr) -> bool {
    call_expr_from_stat(stat).is_some_and(|stat_call| stat_call.syntax() == call.syntax())
}

/// Whether `call_expr` calls a helper whose expansion can write a payload.
fn helper_writes(ctx: &mut NetCollectCtx<'_>, call_expr: &LuaCallExpr) -> bool {
    ctx.site
        .target(call_expr)
        .is_some_and(|target| ctx.reach(&target).payload)
}

fn resolve_helper_start_message(
    ctx: &mut NetCollectCtx<'_>,
    call_expr: &LuaCallExpr,
) -> Option<String> {
    let target = ctx.site.target(call_expr)?;
    let args = arg_templates(call_expr);
    helper_start_message(ctx, target, &args, call_expr.is_colon_call())
}

fn helper_start_message(
    ctx: &mut NetCollectCtx<'_>,
    helper_id: HelperId,
    args: &[Option<StringTemplate>],
    colon_call: bool,
) -> Option<String> {
    if !ctx.reach(&helper_id).start {
        return None;
    }
    let root_helper = ctx.helper(&helper_id);
    let root_bindings = helper_bindings(&root_helper, args, colon_call, &HashMap::default());
    let root_key = (helper_id, sorted_bindings(&root_bindings));
    if let Some(cached) = ctx.memo.start_message.get(&root_key) {
        return cached.clone();
    }

    let mut messages = Vec::new();
    let mut seen_states = HashSet::default();
    let mut active_helpers = Vec::new();
    collect_start_messages(
        ctx,
        root_key.clone(),
        root_bindings,
        &mut seen_states,
        &mut active_helpers,
        &mut messages,
    );

    let mut messages = messages.into_iter();
    let answer = match messages.next() {
        Some(message) => messages
            .all(|candidate| candidate == message)
            .then_some(message),
        None => None,
    };
    ctx.memo.start_message.insert(root_key, answer.clone());
    answer
}

fn collect_start_messages(
    ctx: &mut NetCollectCtx<'_>,
    state_key: HelperBindingsKey,
    bindings: HashMap<String, String>,
    seen_states: &mut HashSet<HelperBindingsKey>,
    active_helpers: &mut Vec<HelperId>,
    messages: &mut Vec<String>,
) {
    if !ctx.reach(&state_key.0).start {
        return;
    }
    if active_helpers.contains(&state_key.0) || !seen_states.insert(state_key.clone()) {
        return;
    }
    active_helpers.push(state_key.0.clone());
    let helper = ctx.helper(&state_key.0);
    for call in helper.calls.iter().filter(|call| !call.nested()) {
        match call.role.as_deref() {
            Some(NetCallRole::Start { message_idx }) => {
                if let Some(message) = resolve_arg(&call.args, *message_idx, &bindings) {
                    messages.push(message);
                }
            }
            Some(_) => {}
            None => {
                let Some(target) = &call.target else {
                    continue;
                };
                if !ctx.reach(target).start {
                    continue;
                }
                let child_helper = ctx.helper(target);
                let child_bindings =
                    helper_bindings(&child_helper, &call.args, call.colon_call(), &bindings);
                let child_key = (target.clone(), sorted_bindings(&child_bindings));
                collect_start_messages(
                    ctx,
                    child_key,
                    child_bindings,
                    seen_states,
                    active_helpers,
                    messages,
                );
            }
        }
    }
    active_helpers.pop();
}

fn resolve_helper_send(
    ctx: &mut NetCollectCtx<'_>,
    call_expr: &LuaCallExpr,
) -> Option<HelperSendAnswer> {
    let target = ctx.site.target(call_expr)?;
    if !ctx.reach(&target).send {
        return None;
    }
    ctx.send(&target)
}

/// The transaction a function holds at `call_expr`, a statement of `block`.
///
/// The block's own closure (if any) owns it; a block with no enclosing
/// closure is top-level chunk code, which the direct scan covers. Blocks
/// inside an anonymous callback (e.g. a `net.Receive` receiver) have no named
/// owner and are skipped. A block nested inside another named function is
/// visited under that inner owner.
fn collect_wrapped_net_send_flows(
    ctx: &mut NetCollectCtx<'_>,
    block: &LuaBlock,
    stat: &LuaStat,
    call_expr: &LuaCallExpr,
) -> Vec<NetSendFlow> {
    let Some(owner) = block
        .syntax()
        .ancestors()
        .find_map(LuaClosureExpr::cast)
        .and_then(|closure| closure.get_block())
    else {
        return Vec::new();
    };
    if !ctx
        .site
        .syntax
        .named_blocks
        .contains(&owner.syntax().text_range())
    {
        return Vec::new();
    }

    let Some(NetCallRole::Start { message_idx }) = ctx.site.role(call_expr) else {
        return Vec::new();
    };
    let message_names = extract_static_string_arg_values(call_expr, message_idx);
    if message_names.is_empty() {
        return Vec::new();
    }

    let mut writes = Vec::new();
    let mut writes_opaque = false;
    let mut send = None;

    for next_stat in stats_after(stat) {
        let TransactionScan { end, replaced } =
            transaction_end(&next_stat, |call| direct_transaction_end(&ctx.site, call));
        if matches!(end, Some(TransactionEnd::Start)) {
            break;
        }
        if let Some(TransactionEnd::Send { call, answer }) = end {
            if !is_whole_stat(&next_stat, &call) {
                collect_net_write_ops_from_stat(
                    ctx,
                    block,
                    &next_stat,
                    &replaced,
                    &mut writes,
                    &mut writes_opaque,
                );
            }
            let (send_kind, send_target) = answer;
            send = Some((
                call.get_range(),
                send_kind,
                send_target,
                call_display_name(&call),
            ));
            break;
        }

        collect_net_write_ops_from_stat(
            ctx,
            block,
            &next_stat,
            &replaced,
            &mut writes,
            &mut writes_opaque,
        );
    }

    if let Some((send_range, send_kind, send_target, send_display_name)) = send {
        return send_flow_per_name(
            message_names,
            NetSendFlow {
                message_name: String::new(),
                start_range: call_expr.get_range(),
                writes,
                send_range,
                send_kind,
                send_display_name,
                send_target,
                is_wrapped: true,
                writes_opaque,
                materialized_from: None,
            },
        );
    }

    // Wrapped helper flows can start a net message in one function and send at call-site.
    // Keep a conservative stub so counterpart diagnostics can still resolve by message name.
    // The realm is a placeholder: `is_wrapped` flows are used for counterpart
    // presence only and are skipped by every realm-sensitive check.
    send_flow_per_name(
        message_names,
        NetSendFlow {
            message_name: String::new(),
            start_range: call_expr.get_range(),
            writes: Vec::new(),
            send_range: call_expr.get_range(),
            send_kind: NetSendKind {
                receiver_realm: GmodRealm::Client,
                target_arg_idx: None,
            },
            send_display_name: call_display_name(call_expr),
            send_target: None,
            is_wrapped: true,
            writes_opaque: false,
            materialized_from: None,
        },
    )
}

/// Collect complete send flows performed by an ordinary, unannotated helper
/// that `call_expr` calls.
///
/// Literal string arguments at the call site bind the helper's parameters, so
/// `net.Start(messageName)` becomes concrete at
/// `MyLib.SendString("Message", value)`. Static message names take this same
/// path, which lets a no-argument helper produce a complete call-site flow.
fn collect_unannotated_net_wrapper_send_flows(
    ctx: &mut NetCollectCtx<'_>,
    call_expr: &LuaCallExpr,
) -> Vec<NetSendFlow> {
    if ctx.site.role(call_expr).is_some() {
        return Vec::new();
    }
    let Some(target) = ctx.site.target(call_expr) else {
        return Vec::new();
    };
    let args = arg_templates(call_expr);
    let fn_args = call_fn_args(&ctx.site, None, call_expr);
    let bodies = helper_send_body(ctx, target, &args, &fn_args, call_expr.is_colon_call());
    let origin_range = call_expr.get_range();
    let display_name = call_display_name(call_expr);
    bodies
        .into_iter()
        .map(|body| NetSendFlow {
            message_name: body.message_name,
            start_range: origin_range,
            writes: body.writes,
            send_range: origin_range,
            send_kind: body.send_kind,
            send_display_name: display_name.clone(),
            send_target: body.send_target,
            is_wrapped: false,
            writes_opaque: body.writes_opaque,
            materialized_from: body.materialized_from,
        })
        .collect()
}

/// Send transactions a helper performs for one set of caller bindings,
/// without any call-site origin.
fn helper_send_body(
    ctx: &mut NetCollectCtx<'_>,
    helper_id: HelperId,
    args: &[Option<StringTemplate>],
    fn_args: &[Option<FnArg>],
    colon_call: bool,
) -> Vec<CachedSendBody> {
    if !ctx.reach(&helper_id).start {
        return Vec::new();
    }
    let root_helper = ctx.helper(&helper_id);
    let root_bindings = helper_bindings(&root_helper, args, colon_call, &HashMap::default());
    let root_fns = helper_fns(&root_helper, fn_args, colon_call, &[]);
    let root_key = (helper_id, sorted_bindings(&root_bindings), root_fns);
    if let Some(cached) = ctx.memo.send_body.get(&root_key) {
        return cached.clone();
    }

    let mut bodies = Vec::new();
    let mut seen_states = HashSet::default();
    let mut active_helpers = Vec::new();
    collect_send_bodies(
        ctx,
        root_key.clone(),
        root_bindings,
        &mut seen_states,
        &mut active_helpers,
        &mut bodies,
    );
    ctx.memo.send_body.insert(root_key, bodies.clone());
    bodies
}

fn collect_send_bodies(
    ctx: &mut NetCollectCtx<'_>,
    state_key: HelperBoundKey,
    bindings: HashMap<String, String>,
    seen_states: &mut HashSet<HelperBoundKey>,
    active_helpers: &mut Vec<HelperId>,
    bodies: &mut Vec<CachedSendBody>,
) {
    if !ctx.reach(&state_key.0).start {
        return;
    }
    if active_helpers.contains(&state_key.0) || !seen_states.insert(state_key.clone()) {
        return;
    }
    active_helpers.push(state_key.0.clone());
    let helper = ctx.helper(&state_key.0);

    for send in &helper.sends {
        let Some(message_name) = send.message.resolve(&bindings) else {
            continue;
        };
        let mut writes = Vec::new();
        let mut writes_opaque = false;
        for items in &send.stats {
            compose_ops(
                ctx,
                items,
                NetOpDirection::Write,
                &state_key.2,
                &mut writes,
                &mut writes_opaque,
            );
        }
        let Some((send_kind, send_target)) = send.send.clone() else {
            continue;
        };
        bodies.push(CachedSendBody {
            message_name,
            writes,
            send_kind,
            send_target,
            writes_opaque,
            materialized_from: Some(crate::db_index::NetFlowOrigin {
                file_id: state_key.0.file_id,
                start_range: send.start_range,
            }),
        });
    }

    // Follow wrapper chains as well: an outer helper can delegate the complete
    // transaction to an inner helper while forwarding its message parameter.
    for call in helper
        .calls
        .iter()
        .filter(|call| !call.nested() && call.role.is_none())
    {
        let Some(target) = &call.target else {
            continue;
        };
        if !ctx.reach(target).start {
            continue;
        }
        let child_helper = ctx.helper(target);
        let child_bindings =
            helper_bindings(&child_helper, &call.args, call.colon_call(), &bindings);
        let child_fns = helper_fns(
            &child_helper,
            &call.fn_args,
            call.colon_call(),
            &state_key.2,
        );
        let child_key = (target.clone(), sorted_bindings(&child_bindings), child_fns);
        collect_send_bodies(
            ctx,
            child_key,
            child_bindings,
            seen_states,
            active_helpers,
            bodies,
        );
    }

    active_helpers.pop();
}

fn collect_net_receive_flows(
    ctx: &mut NetCollectCtx<'_>,
    call_expr: &LuaCallExpr,
) -> Vec<NetReceiveFlow> {
    if !call_has_literal_string_arg(call_expr) {
        return Vec::new();
    }

    let Some(NetCallRole::Receive {
        message_idx,
        callback_idx,
    }) = ctx.site.role(call_expr)
    else {
        return Vec::new();
    };
    let message_names = extract_static_string_arg_values(call_expr, message_idx);
    if message_names.is_empty() {
        return Vec::new();
    }
    let reads = receive_reads(&ctx.site, None, call_expr, callback_idx);
    let (reads, reads_opaque) = compose_receive_reads(ctx, &reads, &[]);
    message_names
        .into_iter()
        .map(|message_name| NetReceiveFlow {
            message_name,
            receive_range: call_expr.get_range(),
            reads: reads.clone(),
            reads_opaque,
        })
        .collect()
}

/// The receivers a call registers through the receive function it passes. The
/// callee decides what the callback reads.
fn handed_receive_flows(call_expr: &LuaCallExpr) -> impl Iterator<Item = NetReceiveFlow> {
    let receive_range = call_expr.get_range();
    call_expr
        .get_args_list()
        .into_iter()
        .flat_map(|args| args.get_args())
        .filter_map(|arg| static_string_values(&arg))
        .flatten()
        .map(move |message_name| NetReceiveFlow {
            message_name,
            receive_range,
            reads: Vec::new(),
            reads_opaque: true,
        })
}

/// The reads of a receive callback, each call of the walked function's
/// parameter expanded into the function `fns` binds there.
fn compose_receive_reads(
    ctx: &mut NetCollectCtx<'_>,
    reads: &NetReceiveReads,
    fns: &[Option<HelperId>],
) -> (Vec<NetOpEntry>, bool) {
    let mut entries = Vec::new();
    let mut opaque = reads.opaque;
    if let Some(items) = &reads.items {
        compose_ops(
            ctx,
            items,
            NetOpDirection::Read,
            fns,
            &mut entries,
            &mut opaque,
        );
    }
    (entries, opaque)
}

fn collect_receive_flows_from_helper_call(
    ctx: &mut NetCollectCtx<'_>,
    call_expr: &LuaCallExpr,
    flows: &mut Vec<NetReceiveFlow>,
) {
    let Some(target) = ctx.site.target(call_expr) else {
        return;
    };
    let args = arg_templates(call_expr);
    let fn_args = call_fn_args(&ctx.site, None, call_expr);
    let bodies = helper_receive_body(ctx, target, &args, &fn_args, call_expr.is_colon_call());
    let origin_range = call_expr.get_range();
    for body in bodies {
        flows.push(NetReceiveFlow {
            message_name: body.message_name,
            receive_range: origin_range,
            reads: body.reads,
            reads_opaque: body.reads_opaque,
        });
    }
}

/// Receive registrations a helper makes for one set of caller bindings. Only
/// registrations whose message the bindings make concrete count: literal ones
/// are already indexed in the helper's own file.
fn helper_receive_body(
    ctx: &mut NetCollectCtx<'_>,
    helper_id: HelperId,
    args: &[Option<StringTemplate>],
    fn_args: &[Option<FnArg>],
    colon_call: bool,
) -> Vec<CachedReceiveBody> {
    if !ctx.reach(&helper_id).receive {
        return Vec::new();
    }
    let root_helper = ctx.helper(&helper_id);
    let root_bindings = helper_bindings(&root_helper, args, colon_call, &HashMap::default());
    let root_fns = helper_fns(&root_helper, fn_args, colon_call, &[]);
    let root_key = (helper_id, sorted_bindings(&root_bindings), root_fns);
    if let Some(cached) = ctx.memo.receive_body.get(&root_key) {
        return cached.clone();
    }

    // Build the finite reachable `(HelperId, bindings, fns)` state graph (stopping
    // expansion at already-memoized states and guarding against string-growing cycles
    // via `active_helpers`), then condense cycles with Tarjan SCCs so DAG diamonds
    // keep exact path multiplicity while cyclic helper graphs stay O(V + E).
    struct Node {
        key: HelperBoundKey,
        direct: Vec<CachedReceiveBody>,
        edges: Vec<usize>,
        from_memo: Option<Vec<CachedReceiveBody>>,
    }

    let mut nodes: Vec<Node> = Vec::new();
    let mut node_index: HashMap<HelperBoundKey, usize> = HashMap::default();
    let mut active_helpers: Vec<HelperId> = Vec::new();

    fn discover(
        ctx: &mut NetCollectCtx<'_>,
        state_key: HelperBoundKey,
        bindings: HashMap<String, String>,
        nodes: &mut Vec<Node>,
        node_index: &mut HashMap<HelperBoundKey, usize>,
        active_helpers: &mut Vec<HelperId>,
    ) -> Option<usize> {
        if !ctx.reach(&state_key.0).receive {
            return None;
        }
        if let Some(&idx) = node_index.get(&state_key) {
            return Some(idx);
        }
        if active_helpers.contains(&state_key.0) {
            return None;
        }
        let idx = nodes.len();
        node_index.insert(state_key.clone(), idx);
        if let Some(cached) = ctx.memo.receive_body.get(&state_key).cloned() {
            nodes.push(Node {
                key: state_key,
                direct: Vec::new(),
                edges: Vec::new(),
                from_memo: Some(cached),
            });
            return Some(idx);
        }
        nodes.push(Node {
            key: state_key.clone(),
            direct: Vec::new(),
            edges: Vec::new(),
            from_memo: None,
        });

        active_helpers.push(state_key.0.clone());
        let helper = ctx.helper(&state_key.0);
        let mut direct = Vec::new();
        let mut edges = Vec::new();
        for call in helper.calls.iter().filter(|call| !call.nested()) {
            match call.role.as_deref() {
                Some(NetCallRole::Receive { message_idx, .. }) => {
                    if call.literal_receive() {
                        continue;
                    }
                    let Some(message_name) = resolve_arg(&call.args, *message_idx, &bindings)
                    else {
                        continue;
                    };
                    let default_reads = NetReceiveReads::default();
                    let reads = call.receive_reads.as_deref().unwrap_or(&default_reads);
                    let (reads, reads_opaque) = compose_receive_reads(ctx, reads, &state_key.2);
                    direct.push(CachedReceiveBody {
                        message_name,
                        reads,
                        reads_opaque,
                    });
                }
                Some(_) => {}
                None => {
                    let Some(target) = &call.target else {
                        continue;
                    };
                    if !ctx.reach(target).receive {
                        continue;
                    }
                    let child_helper = ctx.helper(target);
                    let child_bindings =
                        helper_bindings(&child_helper, &call.args, call.colon_call(), &bindings);
                    let child_fns = helper_fns(
                        &child_helper,
                        &call.fn_args,
                        call.colon_call(),
                        &state_key.2,
                    );
                    let child_key = (target.clone(), sorted_bindings(&child_bindings), child_fns);
                    if let Some(child_idx) = discover(
                        ctx,
                        child_key,
                        child_bindings,
                        nodes,
                        node_index,
                        active_helpers,
                    ) {
                        edges.push(child_idx);
                    }
                }
            }
        }
        active_helpers.pop();
        nodes[idx].direct = direct;
        nodes[idx].edges = edges;
        Some(idx)
    }

    let Some(root_idx) = discover(
        ctx,
        root_key.clone(),
        root_bindings,
        &mut nodes,
        &mut node_index,
        &mut active_helpers,
    ) else {
        return Vec::new();
    };

    // Tarjan SCCs (emitted in reverse topological order: sinks first).
    let n = nodes.len();
    let mut index_counter = 0u32;
    let mut indices = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn strongconnect(
        v: usize,
        nodes: &[Node],
        index_counter: &mut u32,
        indices: &mut [u32],
        lowlink: &mut [u32],
        on_stack: &mut [bool],
        tarjan_stack: &mut Vec<usize>,
        sccs: &mut Vec<Vec<usize>>,
    ) {
        indices[v] = *index_counter;
        lowlink[v] = *index_counter;
        *index_counter += 1;
        tarjan_stack.push(v);
        on_stack[v] = true;
        for &w in &nodes[v].edges {
            if indices[w] == u32::MAX {
                strongconnect(
                    w,
                    nodes,
                    index_counter,
                    indices,
                    lowlink,
                    on_stack,
                    tarjan_stack,
                    sccs,
                );
                lowlink[v] = lowlink[v].min(lowlink[w]);
            } else if on_stack[w] {
                lowlink[v] = lowlink[v].min(indices[w]);
            }
        }
        if lowlink[v] == indices[v] {
            let mut scc = Vec::new();
            while let Some(w) = tarjan_stack.pop() {
                on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            sccs.push(scc);
        }
    }

    for v in 0..n {
        if indices[v] == u32::MAX {
            strongconnect(
                v,
                &nodes,
                &mut index_counter,
                &mut indices,
                &mut lowlink,
                &mut on_stack,
                &mut tarjan_stack,
                &mut sccs,
            );
        }
    }

    let mut comp_of = vec![0usize; n];
    for (cid, scc) in sccs.iter().enumerate() {
        for &v in scc {
            comp_of[v] = cid;
        }
    }

    let mut results: Vec<Vec<CachedReceiveBody>> = vec![Vec::new(); n];
    for (cid, scc) in sccs.iter().enumerate() {
        if scc.len() == 1 {
            let v = scc[0];
            let bodies = if let Some(memo) = nodes[v].from_memo.take() {
                memo
            } else {
                let mut out = nodes[v].direct.clone();
                for &w in &nodes[v].edges {
                    if w != v {
                        out.extend(results[w].iter().cloned());
                    }
                }
                if ctx.cut_free(&nodes[v].key.0) {
                    ctx.memo
                        .receive_body
                        .insert(nodes[v].key.clone(), out.clone());
                }
                out
            };
            results[v] = bodies;
        } else {
            // Cyclic SCC: each member contributes its direct registrations and
            // external SCC outputs once in deterministic discovery order.
            let mut ordered = scc.clone();
            ordered.sort_unstable();
            let mut combined = Vec::new();
            for &v in &ordered {
                combined.extend(nodes[v].direct.iter().cloned());
                for &w in &nodes[v].edges {
                    if comp_of[w] != cid {
                        combined.extend(results[w].iter().cloned());
                    }
                }
            }
            for &v in &ordered {
                results[v] = combined.clone();
            }
        }
    }

    results.swap_remove(root_idx)
}

/// The writes of `stat` outside the parts `replaced` gives to another message,
/// setting `opaque` when it calls a function nothing binds.
fn collect_net_write_ops_from_stat(
    ctx: &mut NetCollectCtx<'_>,
    block: &LuaBlock,
    stat: &LuaStat,
    replaced: &[TextRange],
    writes: &mut Vec<NetOpEntry>,
    opaque: &mut bool,
) {
    let mut items = Vec::new();
    op_items_outside(&ctx.site, None, block, stat.syntax(), replaced, &mut items);
    compose_ops(ctx, &items, NetOpDirection::Write, &[], writes, opaque);
}

/// The ops of a payload walk in `direction`, with each helper step expanded
/// into that helper's own walk and each call of the walked function's
/// parameter into the function `fns` binds there. A function handed to the
/// transaction that nothing binds sets `opaque`, since what it does is
/// unknown.
fn compose_ops(
    ctx: &mut NetCollectCtx<'_>,
    items: &[NetOpItem],
    direction: NetOpDirection,
    fns: &[Option<HelperId>],
    out: &mut Vec<NetOpEntry>,
    opaque: &mut bool,
) {
    let bind_own = |idx: usize| match fns.get(idx) {
        Some(Some(body)) => Binding::Fn(body.clone()),
        _ => Binding::Unknown,
    };
    let mut composed = Vec::new();
    for item in items {
        match item {
            NetOpItem::Op(entry) => composed.push(ComposedOp::Op((**entry).clone())),
            NetOpItem::Opaque => composed.push(ComposedOp::Opaque),
            NetOpItem::Param {
                idx,
                dynamic,
                flow_path,
            } => splice(
                &[ComposedOp::Param {
                    idx: *idx,
                    dynamic: false,
                    flow_path: Vec::new(),
                }],
                &bind_own,
                *dynamic,
                flow_path,
                &mut |body| ctx.ops(body),
                &mut composed,
            ),
            NetOpItem::Helper {
                target,
                dynamic,
                flow_path,
                fn_args,
                colon_call,
            } => {
                if !ctx.reach(target).payload {
                    continue;
                }
                let callee = ctx.helper(target);
                let walk = ctx.ops(target);
                let bind = |idx: usize| match callee_fn_arg(&callee, fn_args, *colon_call, idx) {
                    Some(FnArg::Body(body)) => Binding::Fn(body.clone()),
                    Some(FnArg::Param(own)) => bind_own(*own),
                    Some(FnArg::Unknown) => Binding::Unknown,
                    None => Binding::Dropped,
                };
                splice(
                    &walk,
                    &bind,
                    *dynamic,
                    flow_path,
                    &mut |body| ctx.ops(body),
                    &mut composed,
                );
            }
        }
    }
    for op in composed {
        match op {
            ComposedOp::Op(entry) => {
                if entry.op.direction == direction {
                    out.push(entry);
                }
            }
            ComposedOp::Param { .. } | ComposedOp::Opaque => *opaque = true,
        }
    }
}

/// The function a call passes for the callee's parameter `param_idx`.
fn callee_fn_arg<'a>(
    callee: &NetHelper,
    fn_args: &'a [Option<FnArg>],
    colon_call: bool,
    param_idx: usize,
) -> Option<&'a FnArg> {
    let arg_idx = arg_index(param_idx, callee.colon_define, colon_call)?;
    fn_args.get(arg_idx)?.as_ref()
}

/// Splices a callee's composed walk into its caller's, stamped with the call's
/// dynamic context and flow prefix, each call of the callee's own parameter
/// becoming what `bind` makes of it there: the bound function's own walk, a
/// call of the caller's parameter, or a call nothing binds.
fn splice(
    walk: &[ComposedOp],
    bind: &dyn Fn(usize) -> Binding,
    dynamic: bool,
    prefix: &[NetFlowFrame],
    walk_of: &mut dyn FnMut(&HelperId) -> Arc<Vec<ComposedOp>>,
    out: &mut Vec<ComposedOp>,
) {
    for op in walk {
        match op {
            ComposedOp::Op(entry) => out.push(ComposedOp::Op(stamped(entry, dynamic, prefix))),
            ComposedOp::Opaque => out.push(ComposedOp::Opaque),
            ComposedOp::Param {
                idx,
                dynamic: op_dynamic,
                flow_path,
            } => {
                let dynamic = dynamic || *op_dynamic;
                let flow_path = prefixed(prefix, flow_path);
                match bind(*idx) {
                    Binding::Param(idx) => out.push(ComposedOp::Param {
                        idx,
                        dynamic,
                        flow_path,
                    }),
                    Binding::Fn(body) => {
                        let body_walk = walk_of(&body);
                        splice(
                            &body_walk,
                            &|_| Binding::Dropped,
                            dynamic,
                            &flow_path,
                            walk_of,
                            out,
                        );
                    }
                    Binding::Unknown => out.push(ComposedOp::Opaque),
                    Binding::Dropped => {}
                }
            }
        }
    }
}

/// The net roles a helper's expansion can reach: a call with the role in its
/// body, or in a body one of its calls expands into, transitively.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct NetReach {
    start: bool,
    receive: bool,
    send: bool,
    payload: bool,
}

impl NetReach {
    const ALL: Self = Self {
        start: true,
        receive: true,
        send: true,
        payload: true,
    };

    fn of_role(role: Option<&NetCallRole>) -> Self {
        Self {
            start: matches!(role, Some(NetCallRole::Start { .. })),
            receive: matches!(role, Some(NetCallRole::Receive { .. })),
            send: matches!(role, Some(NetCallRole::Send(_))),
            payload: matches!(role, Some(NetCallRole::Payload(_))),
        }
    }

    fn union(self, other: Self) -> Self {
        Self {
            start: self.start || other.start,
            receive: self.receive || other.receive,
            send: self.send || other.send,
            payload: self.payload || other.payload,
        }
    }
}

/// What `helper_id`'s expansion reaches: its own calls and those of every
/// helper it can call.
fn reach_walk(db: &DbIndex, helper_id: &HelperId) -> NetReach {
    let mut reach = NetReach::default();
    let mut seen = HashSet::default();
    seen.insert(helper_id.clone());
    let mut open = vec![helper_id.clone()];
    while let Some(id) = open.pop() {
        let helper = helper_summary(db, &id);
        for call in &helper.calls {
            reach = reach.union(NetReach::of_role(call.role.as_deref()));
        }
        // A function its caller passes may write anything.
        reach.payload |= helper
            .ops
            .iter()
            .any(|item| matches!(item, NetOpItem::Param { .. }));
        if reach == NetReach::ALL {
            break;
        }
        for target in helper
            .calls
            .iter()
            .rev()
            .filter_map(|call| call.target.as_ref())
        {
            if seen.insert(target.clone()) {
                open.push(target.clone());
            }
        }
    }
    reach
}

/// The send `helper_id`'s expansion ends a message with: the one its sends
/// agree on the kind of.
fn send_walk(db: &DbIndex, helper_id: &HelperId) -> Option<HelperSendAnswer> {
    fn collect(
        db: &DbIndex,
        helper_id: &HelperId,
        seen: &mut HashSet<HelperId>,
        sends: &mut Vec<HelperSendAnswer>,
    ) {
        if !seen.insert(helper_id.clone()) {
            return;
        }
        let helper = helper_summary(db, helper_id);
        for call in helper.calls.iter().filter(|call| !call.nested()) {
            match call.role.as_deref() {
                Some(NetCallRole::Send(send_kind)) => {
                    sends.push((*send_kind, call.send_target.as_deref().map(str::to_owned)));
                }
                Some(_) => {}
                None => {
                    if let Some(target) = &call.target {
                        collect(db, target, seen, sends);
                    }
                }
            }
        }
    }

    let mut sends = Vec::new();
    let mut seen = HashSet::default();
    collect(db, helper_id, &mut seen, &mut sends);
    let mut sends = sends.into_iter();
    match sends.next() {
        Some(send) => sends.all(|candidate| candidate.0 == send.0).then_some(send),
        None => None,
    }
}

/// Tarjan SCC state over the reachable helper payload-op graph.
struct HelperSccBuilder<'a> {
    db: &'a DbIndex,
    next_index: usize,
    indices: HashMap<HelperId, usize>,
    lowlinks: HashMap<HelperId, usize>,
    on_stack: HashSet<HelperId>,
    stack: Vec<HelperId>,
    scc_of: HashMap<HelperId, usize>,
    next_scc: usize,
    summaries: HashMap<HelperId, Arc<NetHelper>>,
    invoked_params: HashMap<HelperId, Vec<usize>>,
}

impl<'a> HelperSccBuilder<'a> {
    fn new(db: &'a DbIndex) -> Self {
        Self {
            db,
            next_index: 0,
            indices: HashMap::default(),
            lowlinks: HashMap::default(),
            on_stack: HashSet::default(),
            stack: Vec::new(),
            scc_of: HashMap::default(),
            next_scc: 0,
            summaries: HashMap::default(),
            invoked_params: HashMap::default(),
        }
    }

    fn summary(&mut self, id: &HelperId) -> Arc<NetHelper> {
        self.summaries
            .entry(id.clone())
            .or_insert_with(|| helper_summary(self.db, id))
            .clone()
    }

    /// Parameter indices of `target` that can be invoked when `target` expands,
    /// directly or forwarded via `FnArg::Param` through direct helper calls.
    fn invoked_params(&mut self, target: &HelperId) -> Vec<usize> {
        if let Some(cached) = self.invoked_params.get(target) {
            return cached.clone();
        }
        let mut reachable = Vec::new();
        let mut seen = HashSet::default();
        let mut open = vec![target.clone()];
        seen.insert(target.clone());
        while let Some(id) = open.pop() {
            if self.invoked_params.contains_key(&id) {
                continue;
            }
            let helper = self.summary(&id);
            reachable.push(id);
            for item in &helper.ops {
                if let NetOpItem::Helper { target: sub, .. } = item
                    && seen.insert(sub.clone())
                {
                    open.push(sub.clone());
                }
            }
        }
        let mut used: HashMap<HelperId, HashSet<usize>> = HashMap::default();
        for id in &reachable {
            let mut params = HashSet::default();
            for item in &self.summaries[id].ops {
                if let NetOpItem::Param { idx, .. } = item {
                    params.insert(*idx);
                }
            }
            used.insert(id.clone(), params);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for id in &reachable {
                let helper = self.summaries[id].clone();
                let mut forwarded = Vec::new();
                for item in &helper.ops {
                    let NetOpItem::Helper {
                        target: sub,
                        fn_args,
                        colon_call,
                        ..
                    } = item
                    else {
                        continue;
                    };
                    let sub_summary = &self.summaries[sub];
                    if let Some(sub_used) = self.invoked_params.get(sub) {
                        for &param_idx in sub_used {
                            if let Some(FnArg::Param(own_idx)) =
                                callee_fn_arg(sub_summary, fn_args, *colon_call, param_idx)
                            {
                                forwarded.push(*own_idx);
                            }
                        }
                    } else if let Some(sub_used) = used.get(sub) {
                        for &param_idx in sub_used {
                            if let Some(FnArg::Param(own_idx)) =
                                callee_fn_arg(sub_summary, fn_args, *colon_call, param_idx)
                            {
                                forwarded.push(*own_idx);
                            }
                        }
                    }
                }
                if !forwarded.is_empty() {
                    let entry = used.entry(id.clone()).or_default();
                    for own_idx in forwarded {
                        if entry.insert(own_idx) {
                            changed = true;
                        }
                    }
                }
            }
        }
        for id in reachable {
            let mut params: Vec<usize> = used.remove(&id).into_iter().flatten().collect();
            params.sort_unstable();
            self.invoked_params.insert(id, params);
        }
        self.invoked_params.get(target).cloned().unwrap_or_default()
    }

    fn strongconnect(&mut self, id: &HelperId) -> usize {
        let index = self.next_index;
        self.next_index += 1;
        self.indices.insert(id.clone(), index);
        self.lowlinks.insert(id.clone(), index);
        self.stack.push(id.clone());
        self.on_stack.insert(id.clone());

        let helper = self.summary(id);

        let mut low = index;
        for item in &helper.ops {
            let NetOpItem::Helper {
                target,
                fn_args,
                colon_call,
                ..
            } = item
            else {
                continue;
            };
            low = low.min(self.visit_edge(target));
            if fn_args
                .iter()
                .any(|arg| matches!(arg, Some(FnArg::Body(_))))
            {
                let invoked = self.invoked_params(target);
                if !invoked.is_empty() {
                    let callee = self.summary(target);
                    for param_idx in invoked {
                        if let Some(FnArg::Body(body)) =
                            callee_fn_arg(&callee, fn_args, *colon_call, param_idx)
                        {
                            low = low.min(self.visit_edge(body));
                        }
                    }
                }
            }
        }
        self.lowlinks.insert(id.clone(), low);

        if low == index {
            let scc_id = self.next_scc;
            self.next_scc += 1;
            while let Some(member) = self.stack.pop() {
                self.on_stack.remove(&member);
                self.scc_of.insert(member.clone(), scc_id);
                if &member == id {
                    break;
                }
            }
        }
        low
    }

    fn visit_edge(&mut self, target: &HelperId) -> usize {
        if let Some(&target_index) = self.indices.get(target) {
            if self.on_stack.contains(target) {
                target_index
            } else {
                usize::MAX
            }
        } else {
            self.strongconnect(target)
        }
    }
}

/// A helper's composed payload walk: its own walk with each helper step
/// expanded, and the calls of its own parameters left for its callers to
/// bind. Cross-SCC (DAG) calls preserve full call-site multiplicity via
/// memoisation; intra-SCC (cyclic) calls expand each SCC member at most once
/// per entry into that SCC.
fn helper_walk(db: &DbIndex, root: &HelperId) -> Arc<Vec<ComposedOp>> {
    let mut scc = HelperSccBuilder::new(db);
    scc.strongconnect(root);
    let mut memo = HashMap::default();
    let mut visited_in_scc = HashSet::default();
    expand_helper_scc(
        db,
        root,
        None,
        &mut visited_in_scc,
        &scc.scc_of,
        &scc.summaries,
        &mut memo,
    )
}

fn expand_helper_scc(
    db: &DbIndex,
    helper_id: &HelperId,
    active_scc: Option<usize>,
    visited_in_scc: &mut HashSet<HelperId>,
    scc_of: &HashMap<HelperId, usize>,
    summaries: &HashMap<HelperId, Arc<NetHelper>>,
    memo: &mut HashMap<HelperId, Arc<Vec<ComposedOp>>>,
) -> Arc<Vec<ComposedOp>> {
    let my_scc = scc_of.get(helper_id).copied();
    let entering_new_scc = active_scc.is_none() || my_scc != active_scc;

    if entering_new_scc {
        if let Some(cached) = memo.get(helper_id) {
            return cached.clone();
        }
        let mut child_visited = HashSet::default();
        child_visited.insert(helper_id.clone());
        let walk = Arc::new(expand_helper_body(
            db,
            helper_id,
            my_scc,
            &mut child_visited,
            scc_of,
            summaries,
            memo,
        ));
        memo.insert(helper_id.clone(), walk.clone());
        walk
    } else {
        if !visited_in_scc.insert(helper_id.clone()) {
            return Arc::default();
        }
        Arc::new(expand_helper_body(
            db,
            helper_id,
            my_scc,
            visited_in_scc,
            scc_of,
            summaries,
            memo,
        ))
    }
}

fn expand_helper_body(
    db: &DbIndex,
    helper_id: &HelperId,
    my_scc: Option<usize>,
    visited_in_scc: &mut HashSet<HelperId>,
    scc_of: &HashMap<HelperId, usize>,
    summaries: &HashMap<HelperId, Arc<NetHelper>>,
    memo: &mut HashMap<HelperId, Arc<Vec<ComposedOp>>>,
) -> Vec<ComposedOp> {
    let helper = summaries
        .get(helper_id)
        .cloned()
        .unwrap_or_else(|| helper_summary(db, helper_id));
    let mut walk = Vec::new();
    for item in &helper.ops {
        match item {
            NetOpItem::Op(entry) => walk.push(ComposedOp::Op((**entry).clone())),
            NetOpItem::Param {
                idx,
                dynamic,
                flow_path,
            } => walk.push(ComposedOp::Param {
                idx: *idx,
                dynamic: *dynamic,
                flow_path: flow_path.to_vec(),
            }),
            NetOpItem::Opaque => walk.push(ComposedOp::Opaque),
            NetOpItem::Helper {
                target,
                dynamic,
                flow_path,
                fn_args,
                colon_call,
            } => {
                let callee_walk =
                    expand_helper_scc(db, target, my_scc, visited_in_scc, scc_of, summaries, memo);
                let callee = summaries
                    .get(target)
                    .cloned()
                    .unwrap_or_else(|| helper_summary(db, target));
                let bind = |idx: usize| match callee_fn_arg(&callee, fn_args, *colon_call, idx) {
                    Some(FnArg::Body(body)) => Binding::Fn(body.clone()),
                    Some(FnArg::Param(own)) => Binding::Param(*own),
                    Some(FnArg::Unknown) => Binding::Unknown,
                    None => Binding::Dropped,
                };
                splice(
                    &callee_walk,
                    &bind,
                    *dynamic,
                    flow_path,
                    &mut |body| {
                        expand_helper_scc(db, body, my_scc, visited_in_scc, scc_of, summaries, memo)
                    },
                    &mut walk,
                );
            }
        }
    }
    walk
}

/// `entry` stamped with a caller's dynamic context: `dynamic` is the OR of the
/// outer flag and the op's own, and the outer prefix is prepended to its path.
fn stamped(entry: &NetOpEntry, dynamic: bool, prefix: &[NetFlowFrame]) -> NetOpEntry {
    let mut stamped = entry.clone();
    stamped.dynamic = dynamic || entry.dynamic;
    if !prefix.is_empty() {
        stamped.flow_path = prefixed(prefix, &entry.flow_path);
    }
    stamped
}

fn prefixed(prefix: &[NetFlowFrame], flow_path: &[NetFlowFrame]) -> Vec<NetFlowFrame> {
    let mut path = Vec::with_capacity(prefix.len() + flow_path.len());
    path.extend_from_slice(prefix);
    path.extend_from_slice(flow_path);
    path
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::db_index::derivation::{DerivationId, DerivationKind, FactKey, ReaderGraph};

    fn call(start: u32) -> DerivationId {
        DerivationId::new(
            DerivationKind::NetFlows,
            FileId::new(2),
            LuaSyntaxId::new(
                glua_parser::LuaSyntaxKind::CallExpr.into(),
                TextRange::new(start.into(), (start + 1).into()),
            ),
        )
    }

    /// The calls of a file compose a helper once: a later call reuses the
    /// composition and records the reads it was composed from as its own.
    #[test]
    fn a_composition_is_computed_once_and_its_reads_recorded_by_each_call() {
        let helper = InFiled::new(FileId::new(1), TextRange::new(0.into(), 10.into()));
        let summary = FactKey::NetHelper(helper.clone());
        let mut memo = HashMap::default();
        let computed = Cell::new(0);
        let mut graph = ReaderGraph::default();
        derivation::lend_keys(graph.lend_keys());
        let calls = [0, 1].map(|start| {
            let _recording = derivation::begin(call(start));
            let value = composed(&mut memo, &helper, || {
                computed.set(computed.get() + 1);
                derivation::note_read(|| summary.clone());
                7
            });
            let (_, reads, _, _) = derivation::end().into_recorded();
            (value, reads.len())
        });
        graph.restore_keys(derivation::take_keys());

        assert_eq!((computed.get(), calls), (1, [(7, 1), (7, 1)]));
    }
}
