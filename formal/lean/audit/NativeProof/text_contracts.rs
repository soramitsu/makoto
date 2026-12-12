//! Export original rules-2 declarations and propositions. No proof search or witness input.
use makoto_front::{check_linked_package_with_std, source_map, LanguageProfile, Options};
use std::{env, fs, path::PathBuf};

fn main() {
    let mut args = env::args_os().skip(1);
    let out = PathBuf::from(args.next().expect("output path"));
    let package = args.next().unwrap().into_string().unwrap();
    let modules = match package.as_str() {
        "makoto_text" => vec!["string".to_owned()],
        "kvstore" => vec!["collections".to_owned(), "string".to_owned()],
        _ => panic!("unexpected package"),
    };
    let mut sources: Vec<_> = args
        .map(|p| {
            let path = PathBuf::from(p);
            let name = path.file_name().unwrap().to_str().unwrap();
            (format!("src/{name}"), fs::read(&path).unwrap())
        })
        .collect();
    // Model the library entry point exactly as kamotsu/src/package/local.rs.
    let std = if package == "makoto_text" {
        sources.push(("src/main.mkt".to_owned(), b"fn main() {}\n".to_vec()));
        Default::default()
    } else {
        modules.iter().cloned().collect()
    };
    sources.sort_by(|a, b| a.0.cmp(&b.0));
    let files: Vec<_> = sources
        .iter()
        .map(|(n, b)| (n.as_str(), b.as_slice()))
        .collect();
    let program = check_linked_package_with_std(
        LanguageProfile::V0_2,
        &files,
        &Options {
            package,
            granted: None,
        },
        &modules,
        &std,
    )
    .unwrap_or_else(|e| panic!("{}", e.render(&source_map(&files))))
    .program;
    makoto_validate::validate(&program).unwrap();
    let obs = ukehi::enumerate_with(&program, ukehi::Rules::V2).unwrap();
    let bundle = ukehi::emit_with_jobs(&program, &obs, 1).unwrap();
    for g in &bundle.goal_names {
        let Some(item) = g.id.strip_prefix("string::string::String::") else {
            continue;
        };
        if !item.contains(".postcondition.") && !item.contains(".assert.") {
            continue;
        }
        let index = g.number;
        fs::write(out.join(format!("{index}.goal")), &g.statement).unwrap();
        println!("{index} {} {}", g.id, g.digest);
    }
    fs::write(out.join("Defs.lean"), bundle.defs).unwrap();
}
