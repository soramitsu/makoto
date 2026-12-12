// Observe the real linked package through the public compiler interfaces.
use makoto_front::{check_linked_package_with_std, source_map, LanguageProfile, Options};
use std::{env, fs};

fn main() {
    let mut args = env::args_os().skip(1);
    let out = std::path::PathBuf::from(args.next().expect("temporary output directory"));
    let files = args
        .map(|path| {
            let name = std::path::Path::new(&path).file_name().unwrap().to_str().unwrap();
            (format!("src/{name}"), fs::read(&path).unwrap())
        })
        .collect::<Vec<_>>();
    let input = files
        .iter()
        .map(|(name, bytes)| (name.as_str(), bytes.as_slice()))
        .collect::<Vec<_>>();
    let libraries = ["collections".to_string(), "string".to_string()];
    let checked = check_linked_package_with_std(
        LanguageProfile::V0_2,
        &input,
        &Options {
            package: "kvstore".into(),
            granted: None,
        },
        &libraries,
        &libraries.iter().cloned().collect(),
    )
    .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&input))));
    let p = &checked.program;
    makoto_validate::validate(p).unwrap();
    let obs = ukehi::enumerate_with(p, ukehi::Rules::V2).unwrap();
    let bundle = ukehi::emit_with_jobs(p, &obs, 1).unwrap();
    assert_eq!(bundle.goal_names.len(), 340);
    for item in ["view", "restore", "replay", "origin"] {
        let id = format!("kvstore::{item}#d.refinement.1");
        let goal = bundle.goal(&id).expect("missing store refinement");
        fs::write(
            out.join(format!("{item}.goal")),
            format!("{}\n{}", goal.digest, goal.statement),
        )
        .unwrap();
    }
    print!("{}", bundle.defs);
}
