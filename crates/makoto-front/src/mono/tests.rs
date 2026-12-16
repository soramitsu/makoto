//! The checked public entry point exercises validation, effects, the source-reference
//! index and the compatibility surface, as well as monomorphisation itself.
use crate::{check_linked_package_as, codes, FrontOutput, LanguageProfile, Options};
use makoto_core::{Effect, Ty};
use makoto_interp::Interpreter;

fn check(files: &[(&str, &str)]) -> Result<FrontOutput, makoto_base::Diagnostics> {
    let inputs: Vec<_> = files.iter().map(|(path, source)| (*path, source.as_bytes())).collect();
    let options = Options { package: "mono".into(), ..Options::default() };
    check_linked_package_as(LanguageProfile::V0_2, &inputs, &options, &[])
}

#[track_caller]
fn ok(source: &str) -> FrontOutput {
    check(&[("src/main.mkt", source)]).unwrap_or_else(|d| panic!("{source}\n{d:?}"))
}

#[track_caller]
fn refused(source: &str, code: &str) {
    let d = check(&[("src/main.mkt", source)]).expect_err("accepted invalid generic program");
    assert!(d.iter().any(|e| e.code == code), "expected {code}\n{source}\n{d:?}");
}

#[track_caller]
fn execute(out: &FrontOutput, status: u8) {
    let interp = Interpreter::new(&out.program).unwrap();
    let entry = interp.run_entry(&mut Vec::new()).unwrap();
    assert_eq!(entry.exit_status, Some(status), "{entry:?}");
    assert!(entry.run.contracts_ok(), "{entry:?}");
}

#[test]
fn instances_are_sorted_deduplicated_and_executed_with_their_contracts() {
    let src = "
fn id<T>(x: T) -> T ensures result == x { let y: T = x; y }
fn spare<T>(x: T) -> T { x }
fn wrap<U>(x: U) -> U { id::<U>(x) }
fn main() -> u8 {
    let x = wrap(7u8);
    let y = id::<u16>(8);
    let z: bool = id(true);
    if z && y == 8 { id(id(x)) } else { 0 }
}";
    let out = ok(src);
    let p = &out.program;
    assert_eq!(p.to_canonical_json().unwrap(), ok(src).program.to_canonical_json().unwrap());
    let names: Vec<_> = p.fns.iter().skip(5).map(|f| f.name.name.as_str()).collect();
    assert_eq!(names, ["id<bool>", "id<u16>", "id<u8>", "wrap<u8>", "main"]);
    for f in &p.fns[5..8] {
        assert_eq!(f.ret, f.locals[0].ty);
        assert_eq!(f.ensures.len(), 1);
    }
    execute(&out, 7);
}

#[test]
fn concrete_call_uses_the_declaring_module_and_example_only_instances() {
    let files = [
        ("src/main.mkt", "mod ops; use ops::pass; struct Key { value: u8 } fn main() -> u8 { let k = pass(Key { value: 23 }); k.value }"),
        ("src/ops.mkt", "pub fn pass<T>(x: T) -> T { x }"),
        ("src/ops.spec.mkt", "pub fn pass<T>(x: T) -> T ensures result == x; example pass(7u16) == 7u16; example pass(7u16) != 8u16;"),
    ];
    let out = check(&files).unwrap();
    let p = &out.program;
    assert_eq!(p.fns[6].name.to_string(), "ops::pass<main::Key>");
    assert_eq!(p.func(p.examples[0].callee).name.to_string(), "ops::pass<u16>");
    assert!(out.public_without_contract.is_empty());
    let refs = &out.references;
    assert!(refs.references.iter().any(|r| refs.items[r.target].name.to_string() == "ops::pass"));
    execute(&out, 23);
    let reports = Interpreter::new(p).unwrap().run_examples(&mut Vec::new()).unwrap();
    assert_eq!(reports.examples.len(), 2);
    assert!(reports.examples.iter().all(|e| e.passed()), "{reports:?}");
}

#[test]
fn const_substitution_reaches_array_types_contracts_and_nested_calls() {
    let out = ok("
fn count<T, const N: usize>(a: &[T; N]) -> usize ensures result == N { N }
fn size<T, const N: usize>(x: &[T; N]) -> usize { count::<T, N>(&x) }
fn main() -> u8 {
    let a: [u8; 3] = [9, 8, 7];
    if size(&a) == count::<u8, 3>(&a) { 17 } else { 0 }
}");
    assert_eq!(out.program.fns[5].name.name, "count<u8,3>");
    assert_eq!(out.program.fns[6].name.name, "size<u8,3>");
    execute(&out, 17);
}

#[test]
fn structural_inference_includes_result_hints_option_tuple_and_slices() {
    let out = ok("
fn empty<T>() -> Option<T> { None }
fn pick<A: Copy, B>(p: (A, B)) -> A { p.0 }
fn head<T: Copy>(s: &[T]) -> T requires s.len() > 0 { s[0] }
fn main() -> u8 {
    let n: Option<u32> = empty();
    let bytes: [u8; 2] = [9, 7];
    pick((head(&bytes), n))
}");
    assert_eq!(out.program.fns[5].name.name, "empty<u32>");
    assert_eq!(out.program.fns[6].name.name, "pick<u8,Option<u32>>");
    execute(&out, 9);
}

#[test]
fn effect_and_optional_intrinsic_ids_survive_reordering() {
    let out = ok("
fn read<T>(fallback: T) -> T uses io { let b = read_byte(); fallback }
fn keep<T>(x: T) -> T { x }
fn main() -> u8 uses io { let b = read(9u8); keep(b) }
");
    assert_eq!(out.program.fns[5].name.name, "read<u8>");
    assert_eq!(out.effects.per_fn[0].charged, [Effect::Io]);
    assert_eq!(out.effects.reachable.into_iter().collect::<Vec<_>>(), [Effect::Io]);
    assert_eq!(out.program.fns.last().unwrap().name.name, "read_byte");
}

#[test]
fn generic_call_keeps_the_ordinary_type_loan_and_effect_checks() {
    refused("fn f<T>(x: T, y: T) {} fn main() { f(true, 3u8); }", codes::TYPE_MISMATCH);
    refused("fn f<T>(x: &mut T, y: &T) {} fn main() { let mut n = 3u8; f(&mut n, &n); }", codes::LOAN_CONFLICT);
    refused("fn f<T>(x: T) uses io { println(); } fn main() { f(true); }", codes::EFFECT_NOT_DECLARED);
    refused("struct Key { v: u8 } fn f<T: Copy>(x: T) {} fn main() { f(Key { v: 1 }); }", codes::UNSATISFIED_BOUND);
    refused("fn f<T>(x: T) -> T { true } fn main() { let x = f(true); let y = f(9u8); }", codes::TYPE_MISMATCH);
    refused("fn f<T, const N: usize>(x: &[T; N]) {} fn main() { let a = [1u8, 2u8]; f::<u8, 3>(&a); }", codes::LOAN_TYPE);
}

#[test]
fn refuses_missing_extra_and_out_of_scope_parameters() {
    refused("fn f<T>() {} fn main() { f(); }", codes::CANNOT_INFER_TYPE_ARGUMENTS);
    refused("fn f<T>(x: T) {} fn main() { f::<u8, bool>(3); }", codes::WRONG_TYPE_ARGUMENT_COUNT);
    refused("fn f() {} fn main() { f::<u8>(); }", codes::WRONG_TYPE_ARGUMENT_COUNT);
    refused("fn f<T>(x: T) {} fn main() { f::<T>(true); }", codes::UNKNOWN_NAME);
    refused("fn f<T, T>() {} fn main() {}", codes::DUPLICATE_MEMBER);
    refused("fn main<T>() {}", codes::BAD_MAIN);
    refused("fn f<T>() {} fn main() { f::<int>(); }", codes::BAD_TYPE_POSITION);
    refused("fn f<const N: usize>() {} fn main() { f::<65536>(); }", codes::BAD_ARRAY_LENGTH);
}

#[test]
fn shared_demand_does_not_hide_polymorphic_recursion() {
    // S2-26. This must stop before the next instance is placed on the worklist.
    refused("fn depth<T>(x: T) { let v: Vec<T> = vec_new(); depth::<Vec<T>>(v); } fn main() { depth(1u64); }", codes::INSTANTIATION_LIMIT);
    refused("fn f<T>(x: T) { f::<Option<T>>(Some(x)); } fn main() { f(3u8); }", codes::INSTANTIATION_LIMIT);
    refused("fn f<T>(x: T) { g(x); } fn g<U>(x: U) { f(Some(x)); } fn main() { g(3u8); f(3u8); }", codes::INSTANTIATION_LIMIT);
    refused("fn f<T>(x: T) { f(x); } fn main() { f(3u8); }", codes::RECURSION_WITHOUT_DECREASES);
    let out = ok("fn f<T>(x: T, n: u64) -> T decreases n { if n == 0 { x } else { f(x, n - 1) } } fn main() -> u8 { f(9u8, 3) }");
    assert!(matches!(out.program.fns[5].ret, Ty::Int(_)));
    execute(&out, 9);
}

#[test]
fn exact_depth_limit_applies_to_reused_instances_too() {
    let chain = |n: usize| {
        let mut source = String::from("fn main() { gen32(1u8); gen1(1u8); }");
        for i in 1..n {
            source.push_str(&format!("fn gen{i}<T>(x: T) {{ gen{}(x); }}", i + 1));
        }
        source.push_str(&format!("fn gen{n}<T>(x: T) {{}}"));
        source
    };
    let out = ok(&chain(64));
    assert_eq!(out.program.fns.len(), 5 + 1 + 64);
    refused(&chain(65), codes::INSTANTIATION_LIMIT);
}

#[test]
fn trait_methods_use_concrete_dispatch_and_inherit_contracts_by_position() {
    let out = ok("
trait Meter { fn read(&self, value: u8) -> u8 requires value <= 10 ensures result == value; }
struct A { n: u8 }
struct B { n: u8 }
impl Meter for A { fn read(&self, x: u8) -> u8 { x } }
impl Meter for B { fn read(&self, y: u8) -> u8 requires y <= 20 ensures result == y { y } }
fn run<T: Meter>(x: &T) -> u8 { x.read(7) }
fn main() -> u8 {
    let a = A { n: 0 };
    let b = B { n: 0 };
    run(&a) + run(&b)
}");
    let p = &out.program;
    let method = |ty: &str| p.fns.iter().find(|f| f.name.name == format!("<main::{ty} as main::Meter>::read")).unwrap();
    assert_eq!(method("A").requires.len(), 1);
    assert_eq!(method("A").ensures.len(), 1);
    assert!(method("A").trait_contract.is_none());
    assert_eq!(method("B").trait_contract.as_ref().unwrap().ensures.len(), 1);
    execute(&out, 14);
}

#[test]
fn trait_coherence_bounds_and_visibility_are_checked_before_dispatch() {
    let setup = "struct A { n: u8 } trait T { fn val(&self) -> u8; }";
    let implementation = "impl T for A { fn val(&self) -> u8 { self.n } }";
    refused(&format!("{setup} {implementation} {implementation} fn main() {{}}"), codes::CONFLICTING_IMPLS);
    refused(&format!("{setup} impl T for A {{}} fn main() {{}}"), codes::MISSING_TRAIT_METHOD);
    for bad in ["fn val(&mut self) -> u8 { 1 }", "fn val(&self) -> u64 { 1 }",
                "partial fn val(&self) -> u8 { 1 }", "fn val(&self) -> u8 uses io { 1 }"] {
        refused(&format!("{setup} impl T for A {{ {bad} }} fn main() {{}}"), codes::IMPL_SIGNATURE_MISMATCH);
    }
    refused(&format!("{setup} fn need<U: T>(x: U) {{}} fn main() {{ need(A {{ n: 0 }}); }}"), codes::UNSATISFIED_BOUND);
    refused(&format!("{setup} {implementation} trait U {{ fn val(&self) -> u8; }}
        impl U for A {{ fn val(&self) -> u8 {{ 1 }} }} fn main() {{ let a = A {{ n: 0 }}; let x = a.val(); }}"),
        codes::UNKNOWN_TRAIT_METHOD);
    let out = ok(&format!("{setup} {implementation} impl A {{ fn val(&self) -> u8 {{ 9 }} }}
        fn main() -> u8 {{ let a = A {{ n: 3 }}; a.val() }}"));
    execute(&out, 9);
}

#[test]
fn trait_logic_is_specialized_and_missing_proofs_are_rejected() {
    let setup = "
trait Ranked {
    spec fn le(x: Self, y: Self) -> bool;
    lemma refl(x: Self) ensures Self::le(x, x);
}
struct Key { rank: u8 }
";
    let definition = "spec fn le(a: Key, b: Key) -> bool { a.rank <= b.rank }";
    let law = "lemma refl(k: Key) {}";
    refused(&format!("{setup} impl Ranked for Key {{ {definition} }} fn main() {{}}"), codes::MISSING_TRAIT_LEMMA_PROOF);
    refused(&format!("{setup} impl Ranked for Key {{ {law} }} fn main() {{}}"), codes::MISSING_TRAIT_SPEC_FN);
    refused(&format!("{setup} impl Ranked for Key {{ {definition} lemma refl(k: u8) {{}} }} fn main() {{}}"),
        codes::IMPL_SIGNATURE_MISMATCH);
    let out = ok(&format!("{setup} impl Ranked for Key {{ {definition} {law} }}
        fn use_law<T: Ranked>(x: &T) {{ proof {{ T::refl(x); }} assert T::le(x, x); }}
        fn main() {{ let key = Key {{ rank: 2 }}; use_law(&key); }}"));
    assert_eq!(out.program.spec_fns[0].name.name, "<main::Key as main::Ranked>::le");
    assert_eq!(out.program.lemmas[0].name.name, "<main::Key as main::Ranked>::refl");
    assert!(!out.program.lemmas[0].is_axiom());
    assert_eq!(out.program.lemmas[0].ensures.len(), 1);
}

#[test]
fn trait_defaults_are_specialized_and_parent_implementations_are_mandatory() {
    let base = "
trait Base { fn val(&self) -> u8; }
trait Read: Base { fn read(&self) -> u8 { self.val() } }
struct Key { rank: u8 }
impl Read for Key {}
";
    refused(&format!("{base} fn main() {{}}"), codes::UNSATISFIED_BOUND);
    refused("trait A: B {} trait B: A {} fn main() {}", codes::UNSATISFIED_BOUND);
    refused("trait A: Copy {} struct X { n: u8 } impl A for X {} fn main() {}", codes::UNSATISFIED_BOUND);
    let out = ok(&format!("{base}
        impl Base for Key {{ fn val(&self) -> u8 {{ self.rank }} }}
        fn main() -> u8 {{ let k = Key {{ rank: 4 }}; k.read() }}"));
    execute(&out, 4);
}

#[test]
fn generic_trait_dispatch_does_not_create_a_back_edge_to_the_callers_module() {
    let out = check(&[
        ("src/main.mkt", "
mod api;
use api::Read;
struct Gauge { value: u8 }
impl Read for Gauge {
    fn read(&self) -> u8 { self.value }
    spec fn positive(x: Gauge) -> bool { x.value > 0 }
}
fn main() -> u8 {
    let g = Gauge { value: 8 };
    api::run(&g)
}"),
        ("src/api.mkt", "
pub trait Read {
    fn read(&self) -> u8;
    spec fn positive(x: Self) -> bool;
}
pub fn run<T: Read>(x: &T) -> u8 requires T::positive(x) { x.read() }"),
    ]).unwrap();
    execute(&out, 8);
}

#[test]
fn trait_member_references_distinguish_contract_from_body() {
    use crate::refs::Site;
    let out = ok("
const LIMIT: u8 = 9;
pub trait Read { fn read(&self) -> u8; }
struct Gauge { value: u8 }
impl Read for Gauge {
    fn read(&self) -> u8 ensures result == LIMIT { LIMIT }
}
fn main() {}");
    let refs = &out.references;
    let member = refs.items.iter().position(|item| item.name.name == "<main::Gauge as main::Read>::read").unwrap();
    let sites = refs.references.iter().filter(|r| refs.items[r.target].name.name == "LIMIT").map(|r| r.site).collect::<Vec<_>>();
    assert_eq!(sites, [Site::Declaration(member), Site::Body(member)]);
}

#[test]
fn spec_and_lemma_instances_share_checked_ids_and_recursion() {
    let source = r#"
spec fn equal<T>(x: T, y: T) -> bool { x == y }
spec fn plain(x: u8) -> bool { equal::<u8>(x, x) }
spec fn count<T>(s: Seq<T>, x: T) -> int decreases s.len() {
    if s.len() == 0 { 0 } else {
        count(s.subrange(0, s.len() - 1), x) + (if s[s.len() - 1] == x { 1 } else { 0 })
    }
}
lemma refl<T>(x: T) ensures equal(x, x) {}
lemma concrete(x: u8) ensures plain(x) { refl(x); }
fn id<T>(x: T) -> T ensures equal(result, x) {
    proof { refl(x); }
    x
}
fn main() -> u8 {
    let a: [u8; 2] = [2, 3];
    assert count(a@, 2u8) == 1;
    proof { concrete(7u8); }
    if id(true) { id(9u8) } else { 0 }
}"#;
    let out = ok(source);
    let p = &out.program;
    // The u8 instance was demanded first. Both tables must use the source
    // declaration positions and sort instances by canonical name.
    let names: Vec<_> = p.spec_fns.iter().map(|f| f.name.name.as_str()).collect();
    assert_eq!(names, ["equal<bool>", "equal<u8>", "plain", "count<u8>"]);
    assert!(p.spec_fns.iter().any(|f| f.recursive && f.name.name == "count<u8>"));
    let lemmas: Vec<_> = p.lemmas.iter().map(|l| l.name.name.as_str()).collect();
    assert_eq!(lemmas, ["refl<bool>", "refl<u8>", "concrete"]);
    assert_eq!(p.to_canonical_json().unwrap(), ok(source).program.to_canonical_json().unwrap());
    execute(&out, 9);
}

#[test]
fn generic_proof_calls_keep_type_bound_and_recursion_checks() {
    refused("spec fn eq<T>(x: T, y: T) -> bool { x == y } fn main() { assert eq(true, 2u8); }", codes::TYPE_MISMATCH);
    refused("spec fn again<T>(x: T) -> bool { again(Some(x)) } fn main() { assert again(0u8); }", codes::INSTANTIATION_LIMIT);
    refused("spec fn again<T>(x: T) -> bool { again(x) } fn main() { assert again(0u8); }", codes::RECURSION_WITHOUT_DECREASES);
    refused("spec fn q<T>() -> bool { true } fn main() { assert q(); }", codes::CANNOT_INFER_TYPE_ARGUMENTS);
    refused("lemma again<T>(x: T) { again(Some(x)); } fn main() { proof { again(1u8); } }", codes::INSTANTIATION_LIMIT);
    refused("trait Mark {} lemma only<T: Mark>(x: T) {} fn main() { proof { only(1u8); } }", codes::UNSATISFIED_BOUND);
}

fn sorted_check() -> Result<FrontOutput, makoto_base::Diagnostics> {
    const CMP: &[u8] = include_bytes!("../../../../std/cmp.mkt");
    const CMP_SPEC: &[u8] = include_bytes!("../../../../std/cmp.spec.mkt");
    let files: &[(&str, &[u8])] = &[
        ("src/main.mkt", include_bytes!("../../../../examples/0.2/sorted/src/main.mkt")),
        ("src/key.mkt", include_bytes!("../../../../examples/0.2/sorted/src/key.mkt")),
        ("src/key.spec.mkt", include_bytes!("../../../../examples/0.2/sorted/src/key.spec.mkt")),
        ("src/sorted.mkt", include_bytes!("../../../../examples/0.2/sorted/src/sorted.mkt")),
        ("src/sorted.spec.mkt", include_bytes!("../../../../examples/0.2/sorted/src/sorted.spec.mkt")),
        ("src/sorted.proof.mkt", include_bytes!("../../../../examples/0.2/sorted/src/sorted.proof.mkt")),
        ("src/cmp.mkt", CMP),
        ("src/cmp.spec.mkt", CMP_SPEC),
    ];
    let cmp = "cmp".to_owned();
    crate::check_linked_package_with_std(LanguageProfile::V0_2, files, &Options::default(), &[cmp.clone()], &[cmp].into_iter().collect())
}

#[test]
fn sorted_uses_concrete_order_laws_for_u64_and_record() {
    let out = sorted_check().unwrap_or_else(|ds| {
        panic!("{}", ds.iter().map(|d| format!("{} {:?} {}", d.code, d.span, d.message)).collect::<Vec<_>>().join("\n"))
    });
    for ty in ["u64", "key::Key"] {
        for name in ["sorted_by", "count", "same_counts"] {
            assert!(out.program.spec_fns.iter().any(|f| f.name.name == format!("{name}<{ty}>")));
        }
        for name in ["sorted_le", "sink_step", "below_mid", "above_mid"] {
            assert!(out.program.lemmas.iter().any(|l| l.name.name == format!("{name}<{ty}>")));
        }
        for law in ["le_refl", "le_total", "le_trans", "le_antisym"] {
            assert!(out.program.lemmas.iter().any(|l| l.name.name == format!("<{ty} as cmp::Ord>::{law}") && l.body.is_some()));
        }
    }
    let interpreter = Interpreter::new(&out.program).unwrap();
    let run = interpreter.run_entry(&mut Vec::new()).unwrap();
    assert_eq!(run.exit_status, Some(0));
    assert_eq!(run.run.output, b"3\n1\n");
    assert!(run.run.contracts_ok());
    let tests = interpreter.run_tests(&mut Vec::new()).unwrap();
    assert_eq!(tests.tests.len(), 3);
    assert!(tests.tests.iter().all(|t| t.passed()), "{tests:?}");
    let examples = interpreter.run_examples(&mut Vec::new()).unwrap();
    assert_eq!(examples.examples.len(), 16);
    let mut clone_examples = out.program.examples.iter().filter_map(|example| {
        let name = &out.program.func(example.callee).name;
        (name.module == "key" && name.name == "<key::Key as cmp::Clone>::clone")
            .then_some(example.positive)
    }).collect::<Vec<_>>();
    clone_examples.sort_unstable();
    assert_eq!(clone_examples, [false, true]);
    assert!(examples.examples.iter().all(|e| e.passed()), "{examples:?}");
}
