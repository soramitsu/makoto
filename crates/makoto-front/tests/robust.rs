//! Robustness: the front end is in the trusted computing base and must never panic on user
//! input, and must never emit Core that fails validation (an internal error, `E0890`). Every
//! acceptance package is mutated line by line and token by token; each mutant must be either
//! accepted (with valid Core) or rejected with at least one error, and never with `E0890`.

mod common;

use common::*;
use makoto_front::{check_linked_package_as, codes, LanguageProfile};

fn check_mutant(profile: LanguageProfile, files: &[(String, Vec<u8>)], what: &str) -> bool {
    let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, b)| (p.as_str(), b.as_slice())).collect();
    let r = std::panic::catch_unwind(|| check_linked_package_as(profile, &inputs, &options(), &[]));
    match r {
        Err(_) => panic!("the front end panicked on {what}"),
        Ok(Ok(out)) => {
            let validate = if profile == LanguageProfile::V0_1 { makoto_validate::validate } else { makoto_validate::validate_02 };
            validate(&out.program).unwrap_or_else(|d| panic!("{what}: invalid Core: {d:?}"));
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

fn mutants(profile: LanguageProfile, name: &str, files: &[(String, Vec<u8>)], swaps: &[(&str, &str)]) -> (usize, usize) {
    let (mut accepted, mut rejected) = (0, 0);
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
        for (from, to) in swaps {
            let mut start = 0;
            while let Some(k) = text[start..].find(from) {
                let at = start + k;
                let m = format!("{}{}{}", &text[..at], to, &text[at + from.len()..]);
                mutants.push((format!("{name}/{path}: `{from}` -> `{to}` at byte {at}"), m));
                start = at + from.len();
            }
        }
        for (what, m) in mutants {
            let mut fs = files.to_vec();
            fs[fi].1 = m.into_bytes();
            if check_mutant(profile, &fs, &what) {
                accepted += 1;
            } else {
                rejected += 1;
            }
        }
    }
    (accepted, rejected)
}

#[test]
fn mutants_of_the_acceptance_packages() {
    let (mut accepted, mut rejected) = (0, 0);
    for name in ["search", "transfer", "codec", "fill", "divrem", "mask", "ledger"] {
        let (a, r) = mutants(LanguageProfile::V0_1, name, &load_dir(&package_dir(name)), SWAPS);
        accepted += a;
        rejected += r;
    }
    assert!(rejected > 100 && accepted > 10, "accepted {accepted}, rejected {rejected}");
}

/// Vectors, payloads, subslices, drops, methods, loops with exits and struct invariants.
const DATA_02: &str = include_str!("data_02.mkt");

const SWAPS_02: &[(&str, &str)] = &[
    ("v[i]", "v[j]"),
    ("o[i]", "o[j]"),
    ("w", "v"),
    ("v", "w"),
    ("1", "{ v = vec_new(); 1 }"),
    ("2", "{ o[j] = None; 2 }"),
    ("3", "{ return; }"),
    ("break", "continue"),
    ("break;", ""),
    ("return;", ""),
    ("&mut ", ""),
    ("&mut ", "&"),
    ("&", "&mut "),
    ("move ", ""),
    ("None", "Some(Cell { v: w, n: 0 })"),
    ("vec_new()", "w"),
    ("..", "..="),
    ("else", "else if c {} else"),
    ("Some(x)", "_"),
    ("=>", "if c =>"),
    ("self", "v"),
    ("if ", "while "),
    ("while ", "if "),
    ("mut ", ""),
    ("= ", "^= "),
    ("<", ">"),
];

#[test]
fn mutants_of_the_0_2_data_package() {
    let files = vec![("src/main.mkt".to_string(), DATA_02.as_bytes().to_vec())];
    assert!(check_mutant(LanguageProfile::V0_2, &files, "the package itself"));
    let swaps: Vec<(&str, &str)> = SWAPS.iter().chain(SWAPS_02).copied().collect();
    let (accepted, rejected) = mutants(LanguageProfile::V0_2, "data_02", &files, &swaps);
    assert!(rejected > 100 && accepted > 10, "accepted {accepted}, rejected {rejected}");
}
