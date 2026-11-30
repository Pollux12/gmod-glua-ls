#[cfg(test)]
mod test {
    use crate::VirtualWorkspace;
    use crate::db_index::derivation::DerivationKind;
    use crate::profile::work::{Work, counted};

    /// How many flow walks the file's local statements computed, and how many
    /// distinct walks those were.
    fn local_statement_walks(ws: &mut VirtualWorkspace, path: &str, text: &str) -> (u64, usize) {
        let (_, counts) = counted(|| ws.def_file(path, text));
        counts
            .get(&(Work::Flow, Some(DerivationKind::LocalStat)))
            .copied()
            .unwrap_or_default()
    }

    /// A field's walk starts from its member type, and is kept for that origin:
    /// every statement reading the field after a branch reuses the walks of the
    /// branch instead of walking them again.
    #[test]
    fn a_field_walk_from_its_member_type_is_shared_across_statements() {
        let mut ws = VirtualWorkspace::new();
        let reads = (0..8)
            .map(|read| format!("local read{read} = cfg.value\n"))
            .collect::<String>();
        let (computed, distinct) = local_statement_walks(
            &mut ws,
            "lua/autorun/field_walks.lua",
            &format!(
                "local cfg = {{}}\ncfg.value = 1\nif math.random() > 0.5 then\n    cfg.value = 2\nend\n{reads}"
            ),
        );
        assert!(distinct > 0, "the reads walked no flow");
        assert_eq!(
            computed, distinct as u64,
            "a walk from the field's member type was computed again by another statement"
        );
    }

    /// Diagnostic reads filed a part at a time leave the same files stale
    /// after an edit as reads filed all at once.
    #[test]
    fn diagnostic_reads_filed_in_parts_leave_what_filing_them_whole_leaves() {
        let mut ws = VirtualWorkspace::new_with_init_std_lib();
        ws.enable_full_diagnostic();
        ws.def_file(
            "lua/autorun/provider.lua",
            "Provider = {}
---@return string
function Provider.Describe() end
",
        );
        let readers = (0..4)
            .map(|reader| {
                ws.def_file(
                    &format!("lua/autorun/reader{reader}.lua"),
                    "local described = Provider.Describe()
print(described:upper())
",
                )
            })
            .collect::<Vec<_>>();
        for file_id in ws
            .analysis
            .compilation
            .get_db()
            .get_vfs()
            .get_all_file_ids()
        {
            ws.analysis
                .diagnose_file(file_id, tokio_util::sync::CancellationToken::new());
        }
        let stale_after_edit = |mut analysis: crate::EmmyLuaAnalysis| {
            let uri = ws.virtual_url_generator.new_uri("lua/autorun/provider.lua");
            let provider = analysis
                .update_file_text_only(
                    &uri,
                    "Provider = {}
---@return number
function Provider.Describe() end
"
                    .to_string(),
                )
                .expect("provider file id");
            analysis.reindex_files(vec![provider])
        };

        let mut in_parts = ws.analysis.fork();
        while in_parts.compilation.file_some_diagnostic_reads(1) {}
        let whole = stale_after_edit(ws.analysis.fork());
        let parts = stale_after_edit(in_parts);

        assert!(
            readers.iter().all(|reader| whole.contains(reader)),
            "an edit the readers read left {whole:?} stale"
        );
        assert_eq!(parts, whole);
    }

    /// The property name candidates are recomputed at every index revision,
    /// so a `@version` write — and its removal — reaches files diagnosed
    /// warm, not only a cold build.
    #[test]
    fn property_name_candidates_follow_version_writes_between_revisions() {
        let mut ws = VirtualWorkspace::new();
        let plain = "ReviewVersioned = 1\n";
        let versioned = "---@version > 5.4\nReviewVersioned = 1\n";
        ws.def_file("lua/autorun/review_api.lua", plain);
        ws.def_file(
            "lua/autorun/review_user.lua",
            "local x = ReviewVersioned\nprint(x)\n",
        );
        let cache = crate::SharedDiagnosticComponentCache::new();
        let reports_version_gate = |ws: &VirtualWorkspace| {
            cache
                .shared_data(&ws.analysis.compilation)
                .property_name_candidates
                .access_invisible
                .contains("ReviewVersioned")
        };

        assert!(!reports_version_gate(&ws));
        let uri = ws
            .virtual_url_generator
            .new_uri("lua/autorun/review_api.lua");
        ws.analysis
            .update_file_by_uri(&uri, Some(versioned.to_string()));
        assert!(
            reports_version_gate(&ws),
            "a warm version write must reach the candidates"
        );
        ws.analysis
            .update_file_by_uri(&uri, Some(plain.to_string()));
        assert!(
            !reports_version_gate(&ws),
            "removing the version must leave the candidates"
        );
    }
}
