//! Phrases the workspace's `resource/localization/<language>/*.properties`
//! files define, which Garry's Mod loads for `#phrase` strings and
//! `language.GetPhrase`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::LuaFileInfo;

pub const LOCALIZATION_FILES: &str = "**/*.[pP][rR][oO][pP][eE][rR][tT][iI][eE][sS]";

/// One phrase a `.properties` file defines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalizationFilePhrase {
    pub path: PathBuf,
    /// Zero-based line of the phrase.
    pub line: u32,
    /// The language folder the file is in, such as `en`.
    pub language: String,
    pub text: String,
}

#[derive(Debug, Clone, Default)]
pub struct LocalizationFiles {
    keys_by_path: BTreeMap<PathBuf, Vec<String>>,
    phrases: BTreeMap<String, Vec<LocalizationFilePhrase>>,
}

impl LocalizationFiles {
    pub fn from_files(files: impl IntoIterator<Item = LuaFileInfo>) -> Self {
        let mut localization = Self::default();
        for file in files {
            localization.add_file(Path::new(&file.path), &file.content);
        }
        localization
    }

    /// Replaces the phrases the file at `path` defines with those `content`
    /// defines, or drops them when the file is gone.
    pub fn set_file(&mut self, path: &Path, content: Option<&str>) {
        if let Some(keys) = self.keys_by_path.remove(path) {
            for key in keys {
                if let Some(definitions) = self.phrases.get_mut(&key) {
                    definitions.retain(|phrase| phrase.path != path);
                    if definitions.is_empty() {
                        self.phrases.remove(&key);
                    }
                }
            }
        }
        if let Some(content) = content {
            self.add_file(path, content);
        }
    }

    fn add_file(&mut self, path: &Path, content: &str) {
        let Some(language) = language_of(path) else {
            return;
        };
        let keys = self.keys_by_path.entry(path.to_owned()).or_default();
        for (line, key, text) in parse_properties(content) {
            keys.push(key.to_owned());
            let phrase = LocalizationFilePhrase {
                path: path.to_path_buf(),
                line,
                language: language.clone(),
                text: text.to_string(),
            };
            let definitions = self.phrases.entry(key.to_string()).or_default();
            let at = definitions.partition_point(|defined| {
                (&defined.language, &defined.path, defined.line)
                    <= (&phrase.language, &phrase.path, phrase.line)
            });
            definitions.insert(at, phrase);
        }
    }

    pub fn paths_under<'a>(&'a self, root: &'a Path) -> impl Iterator<Item = &'a PathBuf> {
        self.keys_by_path
            .keys()
            .filter(move |path| path.starts_with(root))
    }

    pub fn phrases(&self, key: &str) -> &[LocalizationFilePhrase] {
        self.phrases.get(key).map_or(&[], Vec::as_slice)
    }

    /// Every phrase key, sorted, with its definitions.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &[LocalizationFilePhrase])> {
        self.phrases
            .iter()
            .map(|(key, phrases)| (key.as_str(), phrases.as_slice()))
    }
}

/// Whether `path` is a localization file Garry's Mod reads:
/// `resource/localization/<language>/<file>.properties`.
pub fn is_localization_file(path: &Path) -> bool {
    let folder_named = |path: Option<&Path>, name: &str| {
        path.and_then(Path::file_name)
            .is_some_and(|folder| folder.eq_ignore_ascii_case(name))
    };
    let localization = path.parent().and_then(Path::parent);
    path.extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("properties"))
        && folder_named(localization, "localization")
        && folder_named(localization.and_then(Path::parent), "resource")
}

fn language_of(path: &Path) -> Option<String> {
    path.parent()
        .and_then(Path::file_name)
        .map(|name| name.to_string_lossy().to_string())
}

/// The `key=value` lines of a `.properties` file, with their zero-based line.
/// Lines starting with `#` or `!` are comments.
fn parse_properties(content: &str) -> impl Iterator<Item = (u32, &str, &str)> {
    content.lines().enumerate().filter_map(|(line, text)| {
        let text = text.trim_start_matches('\u{feff}').trim();
        if text.is_empty() || text.starts_with('#') || text.starts_with('!') {
            return None;
        }
        let (key, value) = text.split_once('=')?;
        let key = key.trim();
        (!key.is_empty()).then(|| (line as u32, key, value.trim()))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(path: &str, content: &str) -> LuaFileInfo {
        LuaFileInfo {
            path: path.to_string(),
            content: content.to_string(),
        }
    }

    #[test]
    fn phrases_are_read_with_their_language_and_line() {
        let files = LocalizationFiles::from_files([
            file(
                "addon/resource/localization/en/addon.properties",
                "# comment\nmy_addon.title=My Addon\n\nmy_addon.hint = Press E\n",
            ),
            file(
                "addon/resource/localization/de/addon.properties",
                "my_addon.title=Mein Addon\n",
            ),
        ]);

        let title = files
            .phrases("my_addon.title")
            .iter()
            .map(|phrase| (phrase.language.as_str(), phrase.line, phrase.text.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(title, [("de", 0, "Mein Addon"), ("en", 1, "My Addon")]);
        assert_eq!(files.phrases("my_addon.hint")[0].text, "Press E");
    }

    #[test]
    fn an_edited_file_replaces_its_phrases_and_a_deleted_one_drops_them() {
        let en = "addon/resource/localization/en/addon.properties";
        let mut files = LocalizationFiles::from_files([
            file(en, "my_addon.title=My Addon\nmy_addon.old=Old\n"),
            file(
                "addon/resource/localization/de/addon.properties",
                "my_addon.title=Mein Addon\n",
            ),
        ]);

        files.set_file(Path::new(en), Some("my_addon.title=Renamed\n"));
        let after_edit = (
            files.phrases("my_addon.title").len(),
            files.phrases("my_addon.title")[1].text.clone(),
            files.phrases("my_addon.old").is_empty(),
        );
        files.set_file(Path::new(en), None);
        let after_delete = files
            .iter()
            .map(|(key, phrases)| (key, phrases.len()))
            .collect::<Vec<_>>();

        assert_eq!(after_edit, (2, "Renamed".to_string(), true));
        assert_eq!(after_delete, [("my_addon.title", 1)]);
    }

    #[test]
    fn nested_workspace_collects_only_localization_properties() {
        let root = std::env::temp_dir().join(format!("gluals-localization-{}", std::process::id()));
        let language = root.join("Resource/Localization/en");
        std::fs::create_dir_all(&language).unwrap();
        std::fs::write(language.join("hud.PROPERTIES"), "title=HUD").unwrap();
        std::fs::write(root.join("other.properties"), "other=ignored").unwrap();
        for folder in [&root, &root.join("Resource"), &language] {
            let files = crate::collect_workspace_files_matching(
                &vec![crate::WorkspaceFolder::new(folder.clone(), false)],
                &crate::Emmyrc::default(),
                None,
                None,
                is_localization_file,
            );
            assert_eq!(files.len(), 1);
            assert_eq!(files[0].content, "title=HUD");
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn only_files_in_a_language_folder_of_resource_localization_are_read() {
        assert!(is_localization_file(Path::new(
            "addons/x/resource/localization/en/x.properties"
        )));
        assert!(!is_localization_file(Path::new(
            "addons/x/resource/en/x.properties"
        )));
        assert!(!is_localization_file(Path::new(
            "addons/x/resource/localization/en/x.txt"
        )));
    }
}
