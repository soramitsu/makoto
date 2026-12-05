//! Adapter used by the end-to-end comparison fixtures.
#![allow(dead_code)]

use makoto_front::{surface, FrontOutput, Options};
use std::collections::BTreeMap;
use ukehi::compat;

pub fn check(files: &[(&str, &str)]) -> FrontOutput {
    let inputs: Vec<_> = files.iter().map(|(p, s)| (*p, s.as_bytes())).collect();
    makoto_front::check_package(&inputs, &Options { package: "fixture".into(), granted: None })
        .unwrap_or_else(|d| panic!("{}", d.render(&makoto_front::source_map(&inputs))))
}

pub fn owners(f: &FrontOutput) -> BTreeMap<String, String> {
    f.interfaces.iter().map(|m| (m.module.clone(), f.program.package.clone())).collect()
}

fn subject(s: &surface::Subject) -> compat::Subject {
    use surface::Subject::*;
    match s {
        Function(i) => compat::Subject::Function(*i),
        SpecFunction(i) => compat::Subject::SpecFunction(*i),
        Lemma(i) => compat::Subject::Lemma(*i),
        Type(t) => compat::Subject::Type(t.clone()),
        InferredResult(t) => compat::Subject::InferredResult(t.clone()),
        Example(i) => compat::Subject::Example(*i),
    }
}

/// Both owner maps in these fixtures assign all modules to their own root package.
pub fn comparison(old: &FrontOutput, new: &FrontOutput) -> (surface::Comparison, compat::Context) {
    let (a, b) = (owners(old), owners(new));
    let delta = surface::compare(&old.surface, &a, &new.surface, &b).unwrap();
    let requests: Vec<_> = delta.entries.iter().filter(|e| !e.skipped).map(|e| compat::Request {
        key: e.key.clone(), slot: e.slot.clone(), old: subject(&e.old), new: subject(e.new.as_ref().unwrap()),
    }).collect();
    let ctx = compat::build(&old.program, &a, &new.program, &b, &requests).unwrap();
    makoto_validate::validate(&ctx.program).unwrap();
    (delta, ctx)
}

/// Start each side from the repository's examples, with edits confined to its owned buffer.
pub fn example(package: &str, edit: impl FnOnce(&mut String)) -> (FrontOutput, String) {
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples").join(package).join("src");
    let mut files = BTreeMap::new();
    for file in std::fs::read_dir(src).unwrap() {
        let path = file.unwrap().path();
        if path.extension().and_then(|s| s.to_str()) == Some("mkt") {
            files.insert(format!("src/{}", path.file_name().unwrap().to_str().unwrap()), std::fs::read_to_string(path).unwrap());
        }
    }
    let spec = files.iter_mut().find(|(p, _)| p.ends_with(".spec.mkt")).unwrap().1;
    edit(spec);
    let spec = spec.clone();
    let files: Vec<_> = files.iter().map(|(p,s)| (p.as_str(), s.as_bytes())).collect();
    let f = makoto_front::check_package(&files, &Options { package: package.into(), granted: None })
        .unwrap_or_else(|d| panic!("{}", d.render(&makoto_front::source_map(&files))));
    (f, spec)
}

pub fn weaken_transfer(s: &mut String) {
    let line = "    ensures !result ==> from == old(from) && to == old(to)\n";
    assert!(s.contains(line));
    *s = s.replace(line, "");
}

pub fn weaken_sorted(s: &mut String) {
    let body = "forall |i in 0..a.len(), j in i..a.len()| a[i] <= a[j]";
    assert!(s.contains(body));
    *s = s.replace(body, "true");
}
