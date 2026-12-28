//! Write the C that this compiler emits for each program, for `native.py --base`.
//!
//!     emitted OUT FILE...
use makoto_cgen::{emit_c_for_target, emit_library, target::Target, Mode};
use makoto_core::Program;
use std::collections::BTreeSet;

fn front(text: &str) -> Result<Program, String> {
    let text = if text.contains("fn main(") { text.to_owned() } else { format!("{text}\nfn main() {{}}\n") };
    let o = makoto_front::Options { package: "cdiff".into(), granted: None };
    let mut last = String::new();
    for profile in [makoto_front::LanguageProfile::V0_1, makoto_front::LanguageProfile::V0_2] {
        match makoto_front::check_linked_package_as(profile, &[("src/main.mkt", text.as_bytes())], &o, &[]) {
            Ok(x) => return Ok(x.program),
            Err(e) => last = format!("{e:?}").chars().take(200).collect(),
        }
    }
    Err(last)
}

fn main() {
    let mut args = std::env::args().skip(1).map(std::path::PathBuf::from);
    let out = args.next().expect("OUT is required");
    for file in args {
        let name = file.file_name().unwrap().to_string_lossy().into_owned();
        let source = std::fs::read_to_string(&file).unwrap();
        let program = if name.ends_with(".json") { serde_json::from_str::<Program>(&source).map_err(|e| e.to_string()) } else { front(&source) };
        let mut line = serde_json::json!({"program": name});
        match program {
            Err(e) => line["refused"] = e.into(),
            Ok(p) => {
                let modules: BTreeSet<String> = p.fns.iter().filter(|f| f.public).map(|f| f.name.module.clone()).collect();
                let mut texts = vec![
                    ("checked", emit_c_for_target(&p, Mode::Checked, Target::Portable)),
                    ("release", emit_c_for_target(&p, Mode::Release, Target::Portable)),
                    ("arm64", emit_c_for_target(&p, Mode::Release, Target::Arm64)),
                ];
                if !modules.is_empty() {
                    texts.push(("library", emit_library(&p, Mode::Release, &modules, false)));
                    texts.push(("header", emit_library(&p, Mode::Release, &modules, true)));
                }
                for (mode, text) in texts {
                    line[mode] = match text {
                        Err(e) => format!("refused: {e:?}").into(),
                        Ok(text) => {
                            let path = out.join(format!("{name}.{mode}.c"));
                            std::fs::write(&path, text).unwrap();
                            path.to_string_lossy().into_owned().into()
                        }
                    };
                }
            }
        }
        println!("{line}");
    }
}
