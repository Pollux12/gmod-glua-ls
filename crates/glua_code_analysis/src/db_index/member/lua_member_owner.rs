use std::cmp::Ordering;

use internment::ArcIntern;
use rowan::{TextRange, TextSize};
use smol_str::SmolStr;

use crate::{FileId, GlobalId, InFiled, LuaTypeDeclId, db_index::LuaTypeIdentifier};

#[derive(Debug, Hash, PartialEq, Eq, Clone)]
pub enum LuaMemberOwner {
    LocalUnresolve,
    Type(LuaTypeDeclId),
    Element(InFiled<TextRange>),
    GlobalPath(GlobalId),
}

impl From<LuaTypeDeclId> for LuaMemberOwner {
    fn from(decl_id: LuaTypeDeclId) -> Self {
        Self::Type(decl_id)
    }
}

impl From<InFiled<TextRange>> for LuaMemberOwner {
    fn from(range: InFiled<TextRange>) -> Self {
        Self::Element(range)
    }
}

impl From<SmolStr> for LuaMemberOwner {
    fn from(path: SmolStr) -> Self {
        Self::GlobalPath(GlobalId::new(&path))
    }
}

impl From<ArcIntern<SmolStr>> for LuaMemberOwner {
    fn from(path: ArcIntern<SmolStr>) -> Self {
        Self::GlobalPath(GlobalId(path.clone()))
    }
}

impl From<GlobalId> for LuaMemberOwner {
    fn from(global_id: GlobalId) -> Self {
        Self::GlobalPath(global_id)
    }
}

impl LuaMemberOwner {
    /// An order by what an owner names, the same however the owners were made.
    pub(crate) fn cmp_content(&self, other: &Self) -> Ordering {
        self.content().cmp(&other.content())
    }

    fn content(&self) -> (u8, Option<FileId>, &str, TextSize, TextSize) {
        let start = TextSize::default();
        match self {
            Self::LocalUnresolve => (0, None, "", start, start),
            Self::Type(id) => match id.get_id() {
                LuaTypeIdentifier::Global(name) => (1, None, name, start, start),
                LuaTypeIdentifier::Local(file_id, name) => (1, Some(*file_id), name, start, start),
            },
            Self::Element(table) => {
                let range = table.value;
                (2, Some(table.file_id), "", range.start(), range.end())
            }
            Self::GlobalPath(id) => (3, None, id.get_name(), start, start),
        }
    }

    pub fn get_type_id(&self) -> Option<&LuaTypeDeclId> {
        match self {
            LuaMemberOwner::Type(id) => Some(id),
            _ => None,
        }
    }

    pub fn get_element_range(&self) -> Option<&InFiled<TextRange>> {
        match self {
            LuaMemberOwner::Element(range) => Some(range),
            _ => None,
        }
    }

    pub fn get_path(&self) -> Option<&GlobalId> {
        match self {
            LuaMemberOwner::GlobalPath(path) => Some(path),
            _ => None,
        }
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self, LuaMemberOwner::LocalUnresolve)
    }
}
