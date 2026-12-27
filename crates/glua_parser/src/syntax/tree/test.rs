#[cfg(test)]
mod test {
    use crate::{
        LuaAstNode, LuaLanguageLevel, LuaNonStdSymbolSet, LuaParser, LuaSyntaxElement, LuaSyntaxId,
        LuaSyntaxKind, LuaSyntaxNode, LuaTokenKind, ParserConfig,
    };
    use rowan::{NodeOrToken, TextRange, WalkEvent};
    use std::sync::Arc;
    use std::thread;

    #[test]
    fn test_multithreaded_syntax_tree_traversal() {
        let code = r#"
            local a = 1
            local b = 2
            print(a + b)
        "#;
        let tree = LuaParser::parse(code, ParserConfig::default());
        let tree_arc = Arc::new(tree);

        let mut handles = vec![];

        for i in 0..4 {
            let tree_ref = tree_arc.clone();
            let handle = thread::spawn(move || {
                let node = tree_ref.get_chunk_node();
                println!("{:?} {}", node.dump(), i);
            });
            handles.push(handle);
        }

        for handle in handles {
            handle.join().unwrap();
        }
    }

    #[test]
    fn test_lua51() {
        let code = r#"
if a ~= b then
end
        "#;
        let parse_config = ParserConfig::new(
            LuaLanguageLevel::Lua51,
            Default::default(),
            LuaNonStdSymbolSet::new(),
            false,
        );
        let tree = LuaParser::parse(code, parse_config);
        assert_eq!(tree.get_errors().len(), 0);
    }

    #[test]
    fn test_tree_struct() {
        let code = r#"
function f()
    -- hh
    local t
end
        "#;
        let tree = LuaParser::parse(code, ParserConfig::default());
        let chunk = tree.get_chunk_node();
        println!("{:?}", chunk.dump());
    }

    #[test]
    fn test_error() {
        let code = r#"
local
"#;
        let tree = LuaParser::parse(code, ParserConfig::default());
        let errors = tree.get_errors();
        for error in errors {
            println!("{:?}", error);
        }
    }

    #[test]
    fn test_bad_syntax() {
        let code = r#"
JsonData.this[] = nil

---@param key string
---@return boolean
local t
        "#;

        let _ = LuaParser::parse(code, ParserConfig::default());
    }

    #[test]
    fn test_without_emmylua() {
        let code = r#"
        ---@param key string
        ---@return boolean
        local t
        "#;

        let c = ParserConfig::new(
            LuaLanguageLevel::Lua54,
            Default::default(),
            LuaNonStdSymbolSet::new(),
            false,
        );
        let t = LuaParser::parse(code, c);
        println!("{:#?}", t.get_red_root());
    }

    #[test]
    fn test_error_syntax() {
        let code = r#"

function MyClass:Test1(data)
    if self.nId == 123 and self. then

    end
    print("Test1")
end"#;

        let c = ParserConfig::new(
            LuaLanguageLevel::Lua54,
            Default::default(),
            LuaNonStdSymbolSet::new(),
            false,
        );
        let t = LuaParser::parse(code, c);
        println!("{:#?}", t.get_red_root());
    }

    const MODEL_SOURCES: &[&str] = &[
        "",
        "\n",
        "local a = 1 -- note\n",
        "local function f() end f() return",
        "---@param key string\n---@return boolean? ok\nfunction A:b(key, ...) return key ~= nil end\n",
        "local t = { 1, x = 2, [f()] = { }, }\nif a then elseif b then else end\nfor i = 1, 2 do end",
        "JsonData.this[] = nil\nlocal\nself. then end )) \u{e9}\u{1f600} = \"\u{e9}\"",
        "--[[ block\n]] do do do end end end ;;; goto x ::x:: \t \r\n",
    ];

    /// The elements of a tree in preorder, each with its parent's index, read
    /// through nothing but child iteration.
    fn model(root: &LuaSyntaxNode) -> Vec<(LuaSyntaxElement, Option<usize>)> {
        fn add(
            element: LuaSyntaxElement,
            parent: Option<usize>,
            out: &mut Vec<(LuaSyntaxElement, Option<usize>)>,
        ) {
            let index = out.len();
            out.push((element.clone(), parent));
            if let NodeOrToken::Node(node) = element {
                for child in node.children_with_tokens() {
                    add(child, Some(index), out);
                }
            }
        }
        let mut out = Vec::new();
        add(root.clone().into(), None, &mut out);
        out
    }

    /// Rowan's rule for which child a range belongs to.
    fn model_child_at(node: &LuaSyntaxNode, range: TextRange) -> Option<LuaSyntaxElement> {
        let children = node.children_with_tokens().collect::<Vec<_>>();
        let at = children
            .binary_search_by(|child| TextRange::ordering(child.text_range(), range))
            .unwrap_or_else(|at| at.saturating_sub(1));
        let child = children.get(at)?;
        child
            .text_range()
            .contains_range(range)
            .then(|| child.clone())
    }

    #[test]
    fn a_tree_covers_its_text_and_shares_it() {
        for source in MODEL_SOURCES {
            let text = Arc::new((*source).to_owned());
            let tree = LuaParser::parse_shared(Arc::clone(&text), ParserConfig::default());
            assert_eq!(tree.get_red_root().text(), *source);
            assert!(source.is_empty() || Arc::ptr_eq(tree.text(), &text));
        }
    }

    #[test]
    fn stepping_through_a_tree_follows_its_children() {
        for source in MODEL_SOURCES {
            let root = LuaParser::parse(source, ParserConfig::default()).get_red_root();
            let model = model(&root);
            assert!(
                root.descendants_with_tokens()
                    .eq(model.iter().map(|(element, _)| element.clone()))
            );
            let tokens = model
                .iter()
                .filter_map(|(element, _)| element.as_token().cloned())
                .collect::<Vec<_>>();
            assert_eq!(
                tokens.iter().map(|token| token.text()).collect::<String>(),
                *source
            );

            let mut end = 0;
            for token in &tokens {
                assert_eq!(usize::from(token.text_range().start()), end);
                end += token.text().len();
            }

            for (index, (element, parent)) in model.iter().enumerate() {
                assert_eq!(
                    element.parent().map(LuaSyntaxElement::from),
                    parent.map(|parent| model[parent].0.clone())
                );
                let siblings = model
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, other))| other == parent)
                    .collect::<Vec<_>>();
                let at = siblings
                    .iter()
                    .position(|(sibling, _)| *sibling == index)
                    .expect("an element is among its siblings");
                assert_eq!(
                    element.next_sibling_or_token().as_ref(),
                    siblings.get(at + 1).map(|(_, (next, _))| next)
                );
                assert_eq!(
                    element.prev_sibling_or_token().as_ref(),
                    at.checked_sub(1).map(|at| &siblings[at].1.0)
                );
                let NodeOrToken::Node(node) = element else {
                    continue;
                };
                assert_eq!(
                    node.last_child_or_token(),
                    node.children_with_tokens().last()
                );
                assert_eq!(node.last_child(), node.children().last());
                assert_eq!(node.first_child(), node.children().next());
                assert_eq!(
                    node.next_sibling().as_ref(),
                    siblings[at + 1..]
                        .iter()
                        .find_map(|(_, (next, _))| next.as_node())
                );
                assert_eq!(
                    node.prev_sibling().as_ref(),
                    siblings[..at]
                        .iter()
                        .rev()
                        .find_map(|(_, (previous, _))| previous.as_node())
                );
            }
        }
    }

    #[test]
    fn walking_a_tree_enters_and_leaves_every_element_once() {
        for source in MODEL_SOURCES {
            let root = LuaParser::parse(source, ParserConfig::default()).get_red_root();
            let mut open = Vec::new();
            let mut entered = Vec::new();
            for event in root.preorder_with_tokens() {
                match event {
                    WalkEvent::Enter(element) => {
                        assert_eq!(
                            element.parent().map(LuaSyntaxElement::from).as_ref(),
                            open.last()
                        );
                        entered.push(element.clone());
                        open.push(element);
                    }
                    WalkEvent::Leave(element) => assert_eq!(open.pop(), Some(element)),
                }
            }
            assert!(open.is_empty());
            assert!(root.descendants_with_tokens().eq(entered));
            assert!(
                root.descendants()
                    .eq(root.preorder().filter_map(|event| match event {
                        WalkEvent::Enter(node) => Some(node),
                        WalkEvent::Leave(_) => None,
                    }))
            );
        }
    }

    #[test]
    fn finding_a_place_in_a_tree_agrees_with_scanning_it() {
        for source in MODEL_SOURCES {
            let root = LuaParser::parse(source, ParserConfig::default()).get_red_root();
            let model = model(&root);
            let nodes = model
                .iter()
                .filter_map(|(element, _)| element.as_node().cloned())
                .collect::<Vec<_>>();
            for node in &nodes {
                let own = node.text_range();
                let (first, last) = (u32::from(own.start()), u32::from(own.end()));
                for start in first..=last {
                    let touching = node
                        .descendants_with_tokens()
                        .filter_map(NodeOrToken::into_token)
                        .filter(|token| {
                            let range = token.text_range();
                            !range.is_empty() && range.contains_inclusive(start.into())
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(
                        node.token_at_offset(start.into()).collect::<Vec<_>>(),
                        touching
                    );
                    for end in start..=last {
                        let range = TextRange::new(start.into(), end.into());
                        assert_eq!(
                            node.child_or_token_at_range(range),
                            model_child_at(node, range),
                            "{source:?} {node:?} {range:?}"
                        );
                        let mut covering = LuaSyntaxElement::from(node.clone());
                        let mut same_range = None;
                        while let NodeOrToken::Node(inner) = &covering {
                            if same_range.is_none() && inner.text_range() == range {
                                same_range = Some(inner.clone());
                            }
                            match model_child_at(inner, range) {
                                Some(child) => covering = child,
                                None => break,
                            }
                        }
                        assert_eq!(node.covering_element(range), covering);
                        assert_eq!(node.node_at_range(range, |_| true), same_range);
                    }
                }
            }
            for node in nodes.iter().filter(|node| !node.text_range().is_empty()) {
                let id = LuaSyntaxId::from_node(node);
                let resolved = id.to_node_from_root(&root).expect("the id resolves");
                assert_eq!(LuaSyntaxId::from_node(&resolved), id);
            }
        }
    }

    /// The packed distance from an element to its parent takes 22 bits.
    #[test]
    fn a_child_far_behind_its_parent_still_finds_it() {
        let count = (1u32 << 22) + 3;
        let mut builder = rowan::TreeBuilder::with_capacity(1, count as usize);
        builder.start_node(LuaSyntaxKind::Chunk.into());
        for _ in 0..count {
            builder.token(LuaTokenKind::TkSemicolon.into(), 1.into());
        }
        builder.finish_node();
        let root = LuaSyntaxNode::new_root(builder.finish(Arc::new(";".repeat(count as usize))));
        let last = root.last_token().expect("the last token");
        assert_eq!(last.text_range().end(), count.into());
        assert_eq!(last.parent(), Some(root.clone()));
        assert_eq!(root.token_at_offset(count.into()).left_biased(), Some(last));
    }
}
