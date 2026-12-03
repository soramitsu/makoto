//! Robustness: the front end is in the trusted computing base and must never panic on user
//! input, and must never emit Core that fails validation (an internal error, `E0890`). Every
//! acceptance package is mutated line by line and token by token; each mutant must be either
//! accepted (with valid Core) or rejected with at least one error, and never with `E0890`.

mod common;

use common::*;
use makoto_front::{check_package, codes};

fn check_mutant(files: &[(String, Vec<u8>)], what: &str) -> bool {
    let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, b)| (p.as_str(), b.as_slice())).collect();
    let r = std::panic::catch_unwind(|| check_package(&inputs, &options()));
    match r {
        Err(_) => panic!("the front end panicked on {what}"),
        Ok(Ok(out)) => {
            makoto_validate::validate(&out.program).unwrap_or_else(|d| panic!("{what}: invalid Core: {d:?}"));
            true
        }
        Ok(Err(d)) => {
            assert!(d.has_errors(), "{what}: rejected without an error");
            if let Some(x) = d.iter().find(|x| x.code == codes::INTERNAL) {
                panic!("{what}: internal error: {}", x.message);
            }
            false
        }
    }
}

const SWAPS: &[(&str, &str)] = &[
    ("u64", "u32"),
    ("usize", "u64"),
    ("&mut ", "&"),
    ("&", ""),
    ("old(", "("),
    ("+=", "-="),
    ("<", "<="),
    ("==", "!="),
    ("let mut", "let"),
    ("result", "0"),
    ("ghost let", "let"),
    ("return", "return;"),
    (" as int", ""),
    (" as u64", ""),
    ("pub ", ""),
    ("decreases", "invariant"),
    ("[", "("),
    ("Some(", "("),
    ("int", "nat"),
    ("true", "1"),
];

#[test]
fn mutants_of_the_acceptance_packages() {
    let mut accepted = 0;
    let mut rejected = 0;
    for name in ["search", "transfer", "codec", "fill", "divrem", "mask", "ledger"] {
        let files = load_dir(&package_dir(name));
        for (fi, (path, bytes)) in files.iter().enumerate() {
            if !path.ends_with(".mkt") {
                continue;
            }
            let text = String::from_utf8(bytes.clone()).unwrap();
            let lines: Vec<&str> = text.lines().collect();
            let mut mutants: Vec<(String, String)> = Vec::new();
            for i in 0..lines.len() {
                let mut del = lines.clone();
                del.remove(i);
                mutants.push((format!("{name}/{path}: line {} deleted", i + 1), del.join("\n")));
                let mut dup = lines.clone();
                dup.insert(i, lines[i]);
                mutants.push((format!("{name}/{path}: line {} duplicated", i + 1), dup.join("\n")));
            }
            for (from, to) in SWAPS {
                let mut start = 0;
                while let Some(k) = text[start..].find(from) {
                    let at = start + k;
                    let m = format!("{}{}{}", &text[..at], to, &text[at + from.len()..]);
                    mutants.push((format!("{name}/{path}: `{from}` -> `{to}` at byte {at}"), m));
                    start = at + from.len();
                }
            }
            for (what, m) in mutants {
                let mut fs = files.clone();
                fs[fi].1 = m.into_bytes();
                if check_mutant(&fs, &what) {
                    accepted += 1;
                } else {
                    rejected += 1;
                }
            }
        }
    }
    assert!(rejected > 100 && accepted > 10, "accepted {accepted}, rejected {rejected}");
}
