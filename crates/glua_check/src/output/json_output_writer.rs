use std::{
    fs::File,
    io::{BufWriter, Write},
};

use glua_code_analysis::{DbIndex, FileId};
use lsp_types::Diagnostic;
use serde_json::json;

use crate::cmd_args::OutputDestination;

use super::OutputWriter;

#[derive(Debug)]
pub struct JsonOutputWriter {
    output: Option<BufWriter<File>>,
    first_write: bool,
}

impl JsonOutputWriter {
    pub fn new(output: OutputDestination) -> Self {
        let output = match output {
            OutputDestination::Stdout => None,
            OutputDestination::File(path) => {
                if let Some(parent) = path.parent()
                    && !parent.exists()
                {
                    std::fs::create_dir_all(parent).unwrap();
                }

                Some(BufWriter::new(File::create(path).unwrap()))
            }
        };
        JsonOutputWriter {
            output,
            first_write: true,
        }
    }
}

impl OutputWriter for JsonOutputWriter {
    fn write(&mut self, db: &DbIndex, file_id: FileId, diagnostics: Vec<Diagnostic>) {
        let file_path = db.get_vfs().get_file_path(&file_id).unwrap();
        let file_path = file_path.to_str().unwrap();
        let mut json_diagnostics = Vec::new();
        for diagnostic in diagnostics {
            let json_diagnostic = serde_json::to_value(diagnostic).unwrap();
            json_diagnostics.push(json_diagnostic);
        }
        let json_file = json!({
            "file": file_path,
            "diagnostics": json_diagnostics,
        });

        let json_file = serde_json::to_string_pretty(&json_file).unwrap();
        let first_write = std::mem::replace(&mut self.first_write, false);
        if let Some(output) = self.output.as_mut() {
            // One element of a pretty-printed array: a level deeper than on
            // its own.
            let separator = if first_write { "[" } else { "," };
            let json_file = json_file.replace('\n', "\n  ");
            write!(output, "{separator}\n  {json_file}").unwrap();
        } else {
            println!("{}", if first_write { "[" } else { "," });
            println!("{json_file}");
        }
    }

    fn finish(&mut self) {
        if let Some(output) = self.output.as_mut() {
            let end = if self.first_write { "[]" } else { "\n]" };
            output.write_all(end.as_bytes()).unwrap();
            output.flush().unwrap();
        } else if !self.first_write {
            println!("\n]");
        }
    }
}
