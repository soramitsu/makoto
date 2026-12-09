use super::*;
use codes::*;
#[test]
fn inaccessible_fields_are_private_in_all_three_expression_contexts() {
    let data = "pub struct Record { hidden:u8 } pub const VALUE:Record=Record { hidden:7 };";
    let package = |module: &str, item: &str| {
        let root = format!("mod data; use data::Record; use data::VALUE; {item} fn main() {{}}");
        check(&[("src/main.mkt", &root), ("src/data.mkt", module)])
    };
    for expr in ["VALUE.hidden", "Record { hidden:2 }.hidden"] {
        for item in
            [format!("const V:u8={expr};"), format!("spec fn f()->u8{{ {expr} }}"), format!("fn f()->u8{{ {expr} }}")]
        {
            let errors = package(data, &item).unwrap_err();
            assert!(errors.iter().any(|d| d.code == PRIVATE_FIELD), "{item}: {errors:?}");
            package(&data.replace("hidden:u8", "pub hidden:u8"), &item).unwrap();
        }
    }
}

#[test]
fn declarations_and_proof_calls_respect_namespaces_and_call_graphs() {
    reject("fn other() {}", BAD_MAIN);
    reject("const main:u8=0;", BAD_MAIN);
    rejected_items(
        "struct S {} fn run() {} spec fn truth()->bool { true }",
        &[
            ("fn scratch_bytes() {}", DUPLICATE_DEFINITION),
            ("fn println() {}", DUPLICATE_DEFINITION),
            ("const run:u8=1;", DUPLICATE_DEFINITION),
            ("type X=run;", NOT_A_TYPE),
            ("type X=S where true;", BAD_TYPE_POSITION),
            ("type X=[S;1];", BAD_TYPE_POSITION),
            ("type X=Option<S>;", BAD_TYPE_POSITION),
            ("struct T { invalid:Option<u8> }", BAD_TYPE_POSITION),
            ("struct T { invalid:() }", BAD_TYPE_POSITION),
            ("struct T { invalid:Missing }", UNKNOWN_NAME),
            ("type X=Option<Missing>;", UNKNOWN_NAME),
            ("type X=[Missing;1];", UNKNOWN_NAME),
            ("fn f(){ missing::run(); }", UNKNOWN_NAME),
            ("fn f(){ main::missing(); }", UNKNOWN_NAME),
            ("lemma l(){ run(); }", EXEC_IN_SPEC),
            ("lemma l(){ truth(); }", WRONG_KIND),
            ("lemma l(){ assert true by unfold(run); }", WRONG_KIND),
            ("lemma l() requires missing ensures true {}", UNKNOWN_NAME),
            ("lemma l() ensures missing {}", UNKNOWN_NAME),
            ("lemma l() decreases missing {}", UNKNOWN_NAME),
            ("fn f() requires missing {}", UNKNOWN_NAME),
            ("fn f() ensures missing {}", UNKNOWN_NAME),
            ("fn f() decreases missing {}", UNKNOWN_NAME),
            ("spec fn f()->bool requires missing {true}", UNKNOWN_NAME),
            ("spec fn f()->bool decreases missing {true}", UNKNOWN_NAME),
            ("fn f(){ g(); } fn g(){ f(); }", UNSUPPORTED_MUTUAL_RECURSION),
            ("spec fn f()->bool { g() } spec fn g()->bool { f() }", UNSUPPORTED_MUTUAL_RECURSION),
            ("lemma f(){ g(); } lemma g(){ f(); }", UNSUPPORTED_MUTUAL_RECURSION),
            ("#[inline(always)] fn f(n:u8) decreases n { if n>0 { f(n-1); } }", RECURSIVE_INLINE),
        ],
    );
}

#[test]
fn malformed_modules_fail_at_loading_or_dependency_resolution() {
    let root = ("src/main.mkt", "fn main() {}");
    for (files, code) in [
        (vec![("src/lib.mkt", "pub fn lib() {}")], UNSUPPORTED_LIBRARY),
        (vec![root, root], DUPLICATE_FILE),
        (vec![root, ("src/sub/file.mkt", "")], MISPLACED_SOURCE),
        (vec![root, ("src/one.two.mkt", "")], BAD_MODULE_NAME),
        (
            vec![
                ("src/main.mkt", "mod a; mod b; fn main() {}"),
                ("src/a.mkt", "use b::g; pub fn f() {}"),
                ("src/b.mkt", "use a::f; pub fn g() {}"),
            ],
            MODULE_CYCLE,
        ),
    ] {
        let errors = check(&files).unwrap_err();
        assert!(errors.iter().any(|d| d.code == code), "{files:?}: {errors:?}");
    }
    let invalid = &b"// line\n\xff"[..];
    let errors = check_package(&[("src/main.mkt", invalid)], &Options::default()).unwrap_err();
    let first = errors.iter().next().unwrap();
    assert_eq!(first.code, makoto_syntax::codes::INVALID_UTF8);
    assert_eq!((first.span.lo, first.span.hi), (8, 9));
}

#[test]
fn linked_modules_keep_old_examples_only_when_the_target_stays_with_its_owner() {
    let files = [
        ("src/main.mkt", b"use data::read; fn main() -> u8 { read(1) }".as_slice()),
        ("src/data.mkt", b"pub fn read(n: u8) -> u8 { n }".as_slice()),
        ("src/data.spec.mkt", b"pub fn read(n: u8) -> u8 ensures result == n; example read(1) == 1;".as_slice()),
    ];
    let options = Options { package: "probe".into(), ..Options::default() };
    let orphan = check_package(&files, &options).unwrap_err();
    assert!(orphan.iter().any(|d| d.code == ORPHAN_FILE));
    let linked = ["data".into()];
    let original = check_linked_package(&files, &options, &linked).unwrap();
    let owners = |owner: &str| BTreeMap::from([("main".into(), "app".into()), ("data".into(), owner.into())]);
    let old = owners("library");
    let moved = surface::compare(&original.surface, &old, &original.surface, &owners("replacement")).unwrap();
    assert_eq!(moved.added_modules, [("replacement".into(), "data".into())]);
    assert!(moved.breaks.iter().any(|d| d.rule == "module" && d.old == "library" && d.new == "replacement"));
    assert!(!moved.entries.iter().any(|e| matches!(e.old, surface::Subject::Example(_))));

    // The deleted example still applies to the retained implementation.
    let changed = check_linked_package(&files[..2], &options, &linked).unwrap();
    let delta = surface::compare(&original.surface, &old, &changed.surface, &old).unwrap();
    assert!(delta.breaks.iter().any(|d| d.rule == "spec-file-access"));
    let example = delta.entries.iter().find(|e| e.old == surface::Subject::Example(0)).unwrap();
    assert!(!example.skipped);
    assert_eq!(example.new_digest, None);
    let Some(surface::Subject::Function(id)) = example.new else { panic!("lost old example target") };
    assert_eq!(changed.program.fns[id.index()].name.to_string(), "data::read");
}

#[test]
fn compatibility_distinguishes_breaks_from_changes_requiring_semantic_checks() {
    let source = r#"
        pub type Digit=u8 where self<=9;
        pub struct Visible { pub a:u8, pub b:u8 }
        pub struct Hidden { a:u8, b:bool }
        pub const COUNT:u8=1;
        pub fn get(x:Digit, bytes:&[u8;2])->u8 { x }
        fn main() {}
    "#;
    let old = accept(source);
    let owners = BTreeMap::from([("main".into(), "app".into())]);
    for (from, to, rule, unknown) in [
        ("pub a:u8, pub b:u8", "pub a:u8, b:u8", "constructor", false),
        ("a:u8, b:bool", "a:u16, b:bool", "representation", true),
        ("COUNT:u8", "COUNT:u16", "constant-type", false),
        ("const COUNT:u8=1;", "type COUNT=u8;", "kind", false),
        ("bytes:&[u8;2]", "bytes:&[u8;2], y:u8", "arity", false),
        ("bytes:&[u8;2]", "bytes:&[u8]", "parameter-type/1", true),
        ("x:Digit", "x:u8", "parameter-type/0", true),
    ] {
        let new = accept(&source.replace(from, to));
        let change = surface::compare(&old.surface, &owners, &new.surface, &owners).unwrap();
        assert_eq!(change.breaks.iter().any(|d| d.rule == rule), !unknown, "{from}: {change:?}");
        assert_eq!(change.unknown.iter().any(|d| d.finding.rule == rule), unknown, "{from}: {change:?}");
    }
}
