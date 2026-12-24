//! No fixed C identifier the code generator can put in a translation unit or link with it
//! (the preludes in its Rust string constants, the embedded `.h` and `.c` files, the host
//! runtime and the Windows recipe files) has a name that a generated family can produce.
//! The 128-bit prelude once declared `mk_s128`, the C name of the struct with Core type
//! id 128, and clang refused every unit that had both (compiler fix 6 of
//! docs/services-host-additions.md). This scans `src/` as text, so a fixed name added
//! anywhere later is checked too; and every name template in the sources must belong to a
//! family listed here, so a new family cannot be added without being checked.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Generated families whose index follows the prefix directly (`mk_s{N}`, `mk_a{n}_{elem}`, …).
const NUMBERED: &[&str] = &[
    "mk_s", "mk_e", "mk_fn", "mk_reuse_fn", "mk_project_fn", "mk_const", "mk_table", "mk_task",
    "mk_task_entry", "mk_break_s", "mk_continue_s", "mk_a", "mk_bulk_map", "mk_pending_fault_",
    "mk_pending_copy_", "mk_pending_read_", "mk_resume", "mk_device_", "mk_batch", "mk_integer", "mk_limbs",
];
/// Generated families followed by a word from a fixed list (`mk_bulk_{copy,backcopy,fill}{bits}`).
const KINDS: &[&str] = &["mk_bulk_"];
/// Generated families followed by the C name of a type (`mk_vec_{pointee}`, …).
const TYPED: &[&str] = &[
    "mk_slice_", "mk_opt_", "mk_box_", "mk_vec_", "mk_rc_", "mk_shared_", "mk_mutex_", "mk_atomic_",
    "mk_drop_", "mk_dropv_", "mk_keep_",
];
/// Templates over closed key sets whose results are the fixed names themselves: host
/// externs `mk_{op}` and `mk_test_{op}`, world tables `mk_world_{steady,unix}`, and the
/// Windows provider's renamed C library calls `mk_win_{exit,stdin,…}`.
const CLOSED: &[&str] = &["mk_", "mk_test_", "mk_world_", "mk_win_"];

#[derive(Default)]
struct Scan {
    fixed: BTreeMap<String, BTreeSet<String>>,
    templates: BTreeMap<String, BTreeSet<String>>,
}

fn is_ident(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// Record every `mk_…` identifier in `text`; in a Rust string, one followed by a single `{`
/// is a template prefix.
fn words(text: &str, rust_string: bool, file: &str, scan: &mut Scan) {
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if is_ident(chars[i]) && (i == 0 || !is_ident(chars[i - 1])) {
            let start = i;
            while i < chars.len() && is_ident(chars[i]) {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            if !word.starts_with("mk_") {
                continue;
            }
            let template = rust_string && chars.get(i) == Some(&'{') && chars.get(i + 1) != Some(&'{');
            let map = if template { &mut scan.templates } else { &mut scan.fixed };
            map.entry(word).or_default().insert(file.to_owned());
        } else {
            i += 1;
        }
    }
}

/// The string literals of Rust source outside `#[cfg(test)]` and `#[test]` items, comments
/// skipped. The compiler drops both kinds of item from a build that can emit C.
fn rust_strings(source: &str) -> Vec<String> {
    #[derive(PartialEq)]
    enum Tok {
        Str(String),
        Punct(char),
        Word(String),
    }
    let c: Vec<char> = source.chars().collect();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let prev_ident = i > 0 && is_ident(c[i - 1]);
        if c[i] == '/' && c.get(i + 1) == Some(&'/') {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else if c[i] == '/' && c.get(i + 1) == Some(&'*') {
            let mut depth = 0;
            while i < c.len() {
                if c[i] == '/' && c.get(i + 1) == Some(&'*') {
                    depth += 1;
                    i += 2;
                } else if c[i] == '*' && c.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if !prev_ident && (c[i] == 'r' || (c[i] == 'b' && c.get(i + 1) == Some(&'r')))
            && {
                let mut j = i + if c[i] == 'b' { 2 } else { 1 };
                while c.get(j) == Some(&'#') {
                    j += 1;
                }
                c.get(j) == Some(&'"')
            }
        {
            let mut j = i + if c[i] == 'b' { 2 } else { 1 };
            let mut hashes = 0;
            while c[j] == '#' {
                hashes += 1;
                j += 1;
            }
            j += 1;
            let start = j;
            loop {
                if c[j] == '"' && (0..hashes).all(|k| c.get(j + 1 + k) == Some(&'#')) {
                    break;
                }
                j += 1;
            }
            toks.push(Tok::Str(c[start..j].iter().collect()));
            i = j + 1 + hashes;
        } else if c[i] == '"' {
            let mut j = i + 1;
            let mut body = String::new();
            while c[j] != '"' {
                if c[j] == '\\' {
                    body.push(c[j]);
                    j += 1;
                }
                body.push(c[j]);
                j += 1;
            }
            toks.push(Tok::Str(body));
            i = j + 1;
        } else if c[i] == '\'' {
            // A char literal ('x', '\n', '\u{..}') or a lifetime ('a).
            if c.get(i + 1) == Some(&'\\') {
                let mut j = i + 2;
                while c[j] != '\'' {
                    j += 1;
                }
                i = j + 1;
            } else if c.get(i + 2) == Some(&'\'') {
                i += 3;
            } else {
                i += 1;
            }
        } else if is_ident(c[i]) {
            let start = i;
            while i < c.len() && is_ident(c[i]) {
                i += 1;
            }
            toks.push(Tok::Word(c[start..i].iter().collect()));
        } else {
            if !c[i].is_whitespace() {
                toks.push(Tok::Punct(c[i]));
            }
            i += 1;
        }
    }
    // A standalone `#[test]` function can sit next to production code.
    let test_only = |t: &[Tok]| {
        use Tok::{Punct, Word};
        matches!(t, [Punct('#'), Punct('['), Word(attr), Punct(']'), ..] if attr == "test")
            || matches!(t, [Punct('#'), Punct('['), Word(attr), Punct('('), Word(flag), Punct(')'), Punct(']'), ..]
                if attr == "cfg" && flag == "test")
    };
    let mut out = Vec::new();
    let mut k = 0;
    while k < toks.len() {
        if test_only(&toks[k..]) {
            // Skip the attributes, then the item up to `;` or its matching `}`.
            while k + 1 < toks.len() && toks[k] == Tok::Punct('#') && toks[k + 1] == Tok::Punct('[') {
                let mut depth = 0;
                loop {
                    match toks[k] {
                        Tok::Punct('[') => depth += 1,
                        Tok::Punct(']') => {
                            depth -= 1;
                            if depth == 0 {
                                k += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    k += 1;
                }
            }
            let mut depth = 0;
            while k < toks.len() {
                match toks[k] {
                    Tok::Punct(';') if depth == 0 => {
                        k += 1;
                        break;
                    }
                    Tok::Punct('{') => depth += 1,
                    Tok::Punct('}') => {
                        depth -= 1;
                        if depth == 0 {
                            k += 1;
                            break;
                        }
                    }
                    _ => {}
                }
                k += 1;
            }
            continue;
        }
        if let Tok::Str(s) = &toks[k] {
            out.push(s.clone());
        }
        k += 1;
    }
    out
}

fn scan(root: &Path) -> Scan {
    let mut scan = Scan::default();
    let mut stack = vec![root.to_path_buf()];
    let mut files: Vec<PathBuf> = Vec::new();
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).expect("read source directory") {
            let path = entry.expect("directory entry").path();
            if path.is_dir() {
                if path.file_name().is_some_and(|n| n == "emission_tests") {
                    continue; // test expectations, never emitted
                }
                stack.push(path);
            } else {
                files.push(path);
            }
        }
    }
    files.sort();
    for path in files {
        let name = path.strip_prefix(root).unwrap().to_string_lossy().into_owned();
        let Ok(text) = std::fs::read_to_string(&path) else { continue };
        match path.extension().and_then(|e| e.to_str()) {
            Some("rs") if !name.ends_with("_tests.rs") => {
                for s in rust_strings(&text) {
                    words(&s, true, &name, &mut scan);
                }
            }
            Some("h" | "c") => words(&text, false, &name, &mut scan),
            _ => {}
        }
    }
    scan
}

/// Whether the C name of some type could be `rest` (scalars, `__int128`, or a generated name).
fn type_name(rest: &str) -> bool {
    rest.starts_with("mk_") || rest.starts_with("__") || rest.ends_with("_t") || matches!(rest, "bool" | "void" | "char")
}

/// The families that could produce `name`.
fn reachable(name: &str) -> Vec<String> {
    let mut hits = Vec::new();
    for family in NUMBERED {
        if name.strip_prefix(family).is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit())) {
            hits.push(format!("{family}{{N}}"));
        }
    }
    for family in KINDS {
        if name.strip_prefix(family).is_some_and(|rest| !rest.is_empty()) {
            hits.push(format!("{family}{{kind}}{{bits}}"));
        }
    }
    for family in TYPED {
        if name.strip_prefix(family).is_some_and(type_name) {
            hits.push(format!("{family}{{type}}"));
        }
    }
    hits
}

fn collisions(scan: &Scan) -> Vec<String> {
    let prefixes: BTreeSet<&str> = NUMBERED.iter().chain(KINDS).chain(TYPED).chain(CLOSED).copied().collect();
    let mut found = Vec::new();
    for (name, files) in &scan.fixed {
        if prefixes.contains(name.as_str()) {
            continue; // the prefix itself, used to build names
        }
        for family in reachable(name) {
            found.push(format!("{name} ({}) is a {family} name", files.iter().cloned().collect::<Vec<_>>().join(", ")));
        }
    }
    found
}

#[test]
fn fixed_c_names_stay_outside_the_generated_families() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let scan = scan(&root);
    let known: BTreeSet<&str> = NUMBERED.iter().chain(KINDS).chain(TYPED).chain(CLOSED).copied().collect();
    let unknown: Vec<_> = scan.templates.keys().filter(|t| !known.contains(t.as_str())).collect();
    assert!(unknown.is_empty(), "name templates of no listed family: {unknown:?}");
    // The scan sees the names that matter (a sanity floor, not an exact count).
    for name in ["mk_u128", "mk_unit", "mk_rt_spawn", "mk_os_open", "mk_world_random", "mk_pending_copy", "mk_vec_grow"] {
        assert!(scan.fixed.contains_key(name), "{name} not found by the scan");
    }
    for template in ["mk_s", "mk_e", "mk_fn", "mk_a", "mk_vec_", "mk_bulk_", "mk_resume", "mk_device_", "mk_batch"] {
        assert!(scan.templates.contains_key(template), "template {template} not found by the scan");
    }
    let found = collisions(&scan);
    assert!(found.is_empty(), "fixed names a generated family can reach:\n{}", found.join("\n"));
    eprintln!("{} fixed mk_ names, {} templates, none reachable", scan.fixed.len(), scan.templates.len());
}

#[test]
fn generated_resume_labels_and_metal_functions_are_checked() {
    let mut scan = Scan::default();
    words("mk_resume0: mk_device_42(); mk_batch64_42(); mk_resume_task();", false, "test.c", &mut scan);
    assert_eq!(
        collisions(&scan),
        [
            "mk_batch64_42 (test.c) is a mk_batch{N} name",
            "mk_device_42 (test.c) is a mk_device_{N} name",
            "mk_resume0 (test.c) is a mk_resume{N} name",
        ]
    );
}

#[test]
fn standalone_test_does_not_hide_adjacent_production_names() {
    let source = r#"
        const BEFORE: &str = "mk_s128";
        #[test]
        #[ignore]
        fn fixture() { if true { check("mk_opt_mk_a2_mk_s0"); } check("mk_s0"); }
        #[cfg(not(test))]
        fn emit() -> &'static str { "mk_s256" }
    "#;
    assert_eq!(rust_strings(source), ["mk_s128", "mk_s256"]);
}

/// The scan finds the name that caused compiler fix 6, and ignores test-only strings.
#[test]
fn the_old_prelude_name_is_found() {
    let dir = std::env::temp_dir().join(format!("makoto-fixed-names-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("int128.rs"),
        "/// \"mk_s7\" in a comment\npub const P: &str = r#\"typedef unsigned __int128 mk_u128;\ntypedef __int128 mk_s128;\n\"#;\n\
         fn f() -> String { format!(\"mk_s{}\", 3) }\nfn g() -> char { '\"' }\n\
         #[test]\nfn t() { assert_eq!(\"mk_a5\", \"\"); }\n\
         #[cfg(test)]\nmod tests { const T: &str = \"mk_e4 {\"; }\n",
    )
    .unwrap();
    std::fs::write(dir.join("rt.h"), "typedef struct { int x; } mk_vec_uint8_t;\nint mk_rt_ok(void);\n").unwrap();
    let scan = scan(&dir);
    std::fs::remove_dir_all(&dir).unwrap();
    let found = collisions(&scan);
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(found[0].starts_with("mk_s128 (int128.rs) is a mk_s{N} name"), "{found:?}");
    assert!(found[1].starts_with("mk_vec_uint8_t (rt.h) is a mk_vec_{type} name"), "{found:?}");
    assert!(scan.templates.contains_key("mk_s"));
    for hidden in ["mk_s7", "mk_a5", "mk_e4"] {
        assert!(!scan.fixed.contains_key(hidden), "{hidden} is not emitted");
    }
}

/// A `#[test]` function beside emitting code needs no `#[cfg(test)]` module around it.
/// Only that item is skipped, and only for an attribute that means test builds alone.
#[test]
fn a_bare_test_function_hides_only_its_own_strings() {
    let strings = rust_strings(
        "const A: &str = \"mk_s1\";\n\
         #[test]\n#[should_panic(expected = \"mk_s2\")]\nfn t() { if x { f(\"mk_s3\"); } g(\"mk_s4\"); }\n\
         const B: &str = \"mk_s5\";\n\
         #[ignore]\n#[test]\nfn u() { h(\"mk_s6\"); }\n\
         #[cfg(not(test))]\nconst C: &str = \"mk_s7\";\n\
         #[cfg(any(test, unix))]\nconst D: &str = \"mk_s8\";\n\
         #[inline]\nfn test() -> &'static str { \"mk_s9\" }\n",
    );
    assert_eq!(strings, ["mk_s1", "mk_s5", "mk_s7", "mk_s8", "mk_s9"]);
}
