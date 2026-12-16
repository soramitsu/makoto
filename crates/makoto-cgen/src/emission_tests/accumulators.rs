use super::{function, program};
use crate::{emit::INLINE_ALWAYS, emit_library_pair, Mode};

const SOURCE: &str = r#"
#[derive(Copy)]
pub struct Tally { pub value: u8 }
pub fn step(t: &mut Tally, x: u8) -> u8 {
    t.value = t.value +% x;
    t.value
}
pub fn batch(n: usize) -> u8 {
    let mut t = Tally { value: 0 };
    let mut i = 0usize;
    while i < n decreases n - i {
        let code = step(&mut t, i as% u8);
        i += 1;
    }
    t.value
}
fn main() {}
"#;

fn hinted(source: &str) -> bool {
    let p = program(source);
    let (c, _) = emit_library_pair(&p, Mode::Release, &["main".into()].into()).unwrap();
    let sig = format!("{INLINE_ALWAYS}uint8_t mk_fn{}(", function(&p, "step").0);
    c.contains(&sig)
}

#[test]
fn public_update_gets_only_the_private_release_hint() {
    let mut p = program(SOURCE);
    let id = function(&p, "step");
    let modules = ["main".into()].into();
    let checked = emit_library_pair(&p, Mode::Checked, &modules).unwrap();
    let release = emit_library_pair(&p, Mode::Release, &modules).unwrap();
    let sig = format!("{INLINE_ALWAYS}uint8_t mk_fn{}(", id.0);
    assert_eq!(release.0.matches(&sig).count(), 2);
    assert!(!checked.0.contains(&sig));
    assert!(release.0.contains("4main_step("));
    assert!(release.1.contains("4main_step("));
    assert_eq!(checked.1, release.1);

    p.fns[id.index()].inline_always = true;
    assert_eq!(
        emit_library_pair(&p, Mode::Checked, &modules).unwrap(),
        checked
    );
    assert_eq!(
        emit_library_pair(&p, Mode::Release, &modules).unwrap(),
        release
    );
}

#[test]
fn one_production_site_and_bounded_test_expansion() {
    let extra =
        "fn extra() -> u8 { let mut t = Tally { value: 0 }; let code = step(&mut t, 1); code }";
    assert!(!hinted(&format!("{SOURCE}\n{extra}")));
    let tests = |n| {
        let calls = "code = step(&mut t, 1);".repeat(n);
        format!("{SOURCE}\n#[test] fn samples() {{ let mut t = Tally {{ value: 0 }}; let mut code = 0u8; {calls} }}")
    };
    assert!(hinted(&tests(11)));
    assert!(!hinted(&tests(12)));
    let once = SOURCE.replace("while i < n decreases n - i", "if i < n");
    assert!(!hinted(&once));
    assert!(hinted(
        &once.replace("pub fn step", "#[inline(always)] pub fn step")
    ));
}

#[test]
fn only_local_records_and_bounded_loop_free_helpers_qualify() {
    let input = SOURCE
        .replace("batch(n: usize)", "batch(n: usize, t: &mut Tally)")
        .replace("let mut t = Tally { value: 0 };", "");
    assert!(!hinted(&input));
    let field = SOURCE
        .replace("pub fn batch", "struct Pair { tally: Tally }\npub fn batch")
        .replace(
            "let mut t = Tally { value: 0 };",
            "let mut a = Pair { tally: Tally { value: 0 } };",
        )
        .replace("step(&mut t,", "step(&mut a.tally,")
        .replace("    t.value\n}\nfn main", "    a.tally.value\n}\nfn main");
    assert!(!hinted(&field));
    let nested = SOURCE.replace("+% x", "+% mix(x)");
    for body in [
        "let mut i = 0u8; while i < x decreases x - i { i += 1; } i",
        "let table: [u8; 513] = [x; 513]; table[0]",
    ] {
        assert!(!hinted(&format!(
            "{nested}\nfn mix(x: u8) -> u8 {{ {body} }}"
        )));
    }
    let io = SOURCE
        .replace("-> u8 {", "-> u8 uses io {")
        .replace("t.value =", "print_bool(true); t.value =");
    assert!(!hinted(&io));
}
