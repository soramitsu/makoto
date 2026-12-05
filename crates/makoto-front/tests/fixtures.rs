//! The soundness-regression fixtures of `kotowari/06-bootstrap.md` §4 that concern the front
//! end. Those refused by the front end are in `reject.rs`; the ones below must be *accepted*
//! here (their refusal, where there is one, is an obligation of Ukehi or a check of Saniwa),
//! and the Core they rely on is checked.

mod common;

use common::*;
use makoto_core::*;

fn spec_str(p: &Program, locals: &[LocalDecl], e: &Spec) -> String {
    makoto_validate::pretty::spec(p, locals, e)
}

#[test]
fn accepted_soundness_fixtures() {
    // Termination goals and the emitted definitions decide these; the front end keeps the
    // unused `let` and the wildcard-only `match` scrutinee.
    let o = ok("spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { let unused = f(n); f(n - 1) } }\nfn main() {}");
    let s = &o.program.spec_fns[0];
    assert!(s.recursive);
    assert!(spec_str(&o.program, &s.locals, &s.body).contains("let unused$0: int = main::f(n#0)"), "{}", spec_str(&o.program, &s.locals, &s.body));
    let o = ok("spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { match f(n) { _ => f(n - 1) } } }\nfn main() {}");
    assert!(spec_str(&o.program, &o.program.spec_fns[0].locals, &o.program.spec_fns[0].body).contains("match main::f(n#0)"));
    ok("spec fn any(n: int) -> bool decreases n { n > 0 && exists |i in 0..n| any(i) }\nfn main() {}");
    // Exactly one result refinement goal is Ukehi's; the front end just lowers it.
    ok("spec fn id(x: u8) -> u8 { x }\nfn main() {}");
    // Completeness of joins.
    ok("fn f(b: bool) { if b { return; } assert !b; }\nfn main() {}");
    // Well-definedness goals stay open; the clauses are lowered as written (chains strict).
    ok("fn f(x: u8) requires 1 / x == 1 {}\nfn main() {}");
    let o = ok("fn f(x: u8) requires 1 < 0 < (1 / 0) {}\nfn main() {}");
    let f = &o.program.fns[5];
    assert!(spec_str(&o.program, &f.locals, &f.requires[0].prop).starts_with("(let chain$0: int = 1;"));
    // A wildcard-free match listing all 256 values of a `u8` in a spec function.
    let arms: Vec<String> = (0..256).map(|v| format!("{v} => {v}")).collect();
    ok(&format!("spec fn m(x: u8) -> int {{ match x {{ {} }} }}\nfn main() {{}}", arms.join(", ")));
    // `fn lie() ensures false {}` used to justify an `unreachable`: a postcondition goal.
    ok("fn lie() ensures false {}\nfn f() { lie(); unreachable }\nfn main() {}");
    // A loop whose head assigns the variable its measure reads.
    ok("fn f() { let mut i: u8 = 0; while ({ i = 0; i < 1 }) decreases 1 - i {} }\nfn main() {}");
    // `exists |n: nat| n < 0` and `assert 0 - 1 == 0;`: open assertions.
    ok("fn f() { assert exists |n: nat| n < 0; assert 0 - 1 == 0; }\nfn main() {}");
    // A lemma that calls itself with an equal measure inside an `assert … by` block.
    ok("lemma l(n: nat) decreases n { assert true by { l(n); }; }\nfn main() {}");
    // A negative example whose outcome changes a slice's length: the example goal refuses it.
    ok("pub fn z(a: &mut [u8]) { }\nfn main() {}\nexample z([1, 2] => [1]) != ();");
}

#[test]
fn coercions_at_constructions_raise_the_refinement_where_the_value_is_built() {
    // A `Seq<nat>` spec function pushing `-1`: a `Coerce` at the push.
    let o = ok("spec fn bad(s: Seq<nat>) -> Seq<nat> { s.push(-1) }\nfn main() {}");
    let f = &o.program.spec_fns[0];
    assert_eq!(spec_str(&o.program, &f.locals, &f.body), "s#0.push(coerce<nat>(-1))");
    // A struct, array and `Some` with refined components: a `Coerce` per component.
    let o = ok("type Pct = u8 where self <= 100;
struct S { p: Pct }
fn f(x: u8) -> u8 {
    let s = S { p: x };
    let a: [Pct; 1] = [x];
    let o: Option<Pct> = Some(x);
    x
}
fn main() {}");
    let txt = pretty_fn(&o.program, "main::f");
    assert_eq!(txt.matches("coerce(x#0)").count(), 3, "{txt}");
}

#[test]
fn constants_used_and_unused_are_checked_and_recorded() {
    let o = ok("type Pos = u8 where self > 0;\nconst A: [Pos; 2] = [1, 2];\nconst E: [Pos; 0] = [1u8; 0];\nfn main() {}");
    assert_eq!(o.program.consts.len(), 2);
    // The interpreter's redundant self-check agrees.
    let r = makoto_interp::Interpreter::new(&o.program).unwrap().check_constants().unwrap();
    assert!(r.ok(), "{:?}", r.inconsistencies);
}

#[test]
fn ghost_parameters_and_examples() {
    let o = ok("pub fn f(x: u8, ghost g: int) -> u8 requires g == x ensures result == x { x }
fn main() { let y = f(3, 3); }
example f(1, 1) == 1;
example f(1, 1) != 2;");
    let main = &o.program.fns[6];
    let txt = makoto_validate::pretty::pretty_stmt(&o.program, &main.locals, &main.body.as_ref().unwrap()[0]);
    assert!(txt.contains("call main::f(3u8, ghost 3)"), "{txt}");
    assert_eq!(o.program.examples[0].args.len(), 2);
    let interp = makoto_interp::Interpreter::new(&o.program).unwrap();
    let ex = interp.run_examples(&mut Vec::new()).unwrap();
    assert!(ex.examples.iter().all(|e| e.passed()), "{:#?}", ex.examples);
}
