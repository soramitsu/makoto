use super::*;

fn check(declaration: &str, implementation: &str) -> Result<FrontOutput, Diagnostics> {
    check_linked_package_as(
        LanguageProfile::V0_2,
        &[
            ("src/main.spec.mkt", declaration.as_bytes()),
            ("src/main.mkt", implementation.as_bytes()),
        ],
        &Options { package: "probe".into(), ..Options::default() },
        &[],
    )
}

const READ: &str = "#[err_only_on_alloc_failure] pub fn read(x: bool) -> Result<u8, AllocError> uses alloc;";

fn rejected(decl: &str, body: &str) {
    match check(decl, body) {
        Ok(_) => panic!("accepted {body}"),
        Err(d) => assert!(d.iter().any(|e| e.code == codes::UNJUSTIFIED_ALLOC_ERROR), "{body}: {d:?}"),
    }
}

#[test]
fn reservation_guard_and_forwarding() {
    let body = "
        fn reserve() -> Result<u8, AllocError> uses alloc {
            let mut v: Vec<u8> = vec_new();
            let room = vec_try_reserve(&mut v, 1);
            if !room { return Err(AllocError); }
            Ok(7)
        }
        pub fn read(x: bool) -> Result<u8, AllocError> {
            let b = reserve()?;
            if x { return Ok(b); }
            reserve()
        }
        fn main() {}";
    check(READ, body).unwrap();
    rejected(READ, &body.replace("!room", "room"));
    rejected(READ, &body.replace("Ok(7)", "Err(AllocError)"));
    rejected(READ, &body.replace("Ok(b)", "Err(AllocError)"));
    rejected(READ, &body.replace("reserve()\n", "Err(AllocError)\n"));
}

#[test]
fn mutable_calls_and_payloads_do_not_preserve_success_facts() {
    let signature = "pub fn read(x: bool) -> Result<u8, AllocError>";
    for body in [
        "fn mutate(b: &mut bool) { b = false; }
         HEADER {
            let mut v: Vec<u8> = vec_new();
            let mut room = vec_try_reserve(&mut v, 1);
            mutate(&mut room);
            if !room { return Err(AllocError); }
            Ok(7)
         }",
        "fn mutate(r: &mut Result<u8, AllocError>) { r = Err(AllocError); }
         HEADER {
            let mut r: Result<u8, AllocError> = Ok(7);
            mutate(&mut r);
            r
         }",
        "HEADER {
            let mut r: Result<u8, AllocError> = Ok(7);
            if x { r = Err(AllocError); }
            r
         }",
        "HEADER {
            let nested: Result<Result<u8, AllocError>, AllocError> = Ok(Err(AllocError));
            let inner = nested?;
            inner
         }",
    ] {
        rejected(READ, &format!("{} fn main() {{}}", body.replace("HEADER", signature)));
    }
    rejected("#[err_only_on_alloc_failure] fn number() -> u8;", "fn number() -> u8 { 1 } fn main() {}");
}

#[test]
fn removing_the_guarantee_changes_the_reviewed_interface() {
    let body = "pub fn read(x: bool) -> Result<u8, AllocError> { Ok(7) } fn main() {}";
    let before = check(READ, body).unwrap();
    let after = check(READ.trim_start_matches("#[err_only_on_alloc_failure] "), body).unwrap();
    let owners = BTreeMap::from([("main".into(), "probe".into())]);
    let diff = surface::compare(&before.surface, &owners, &after.surface, &owners).unwrap();
    assert!(diff.breaks.iter().any(|e| e.rule == "err-only-on-alloc-failure"));
}

#[test]
fn old_profile_refuses_the_new_attribute() {
    let files = [
        ("src/main.spec.mkt", b"#[err_only_on_alloc_failure] fn f();".as_slice()),
        ("src/main.mkt", b"fn f() {} fn main() {}"),
    ];
    let errors = check_package(&files, &Options::default()).unwrap_err();
    assert!(errors.iter().any(|e| e.code == makoto_syntax::codes::BAD_ATTRIBUTE));
}
