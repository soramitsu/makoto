use super::*;

fn assertions(src: &str, expected: bool) {
    let (program, _) = ok02(src);
    let entry = makoto_interp::Interpreter::new(&program)
        .unwrap()
        .run_entry(&mut Vec::new())
        .unwrap();
    assert!(entry.run.unknown.is_empty(), "{:?}", entry.run);
    assert_eq!(entry.run.violations.is_empty(), expected, "{:?}", entry.run);
}

#[test]
fn maps_replace_values_and_return_optional_views() {
    let source = "
spec fn initial() -> Map<Seq<u8>, Seq<u8>> {
    Map::empty().insert([107], [1]).insert([107], [2])
}
fn main() {
    assert initial().get([107]) == Some([2]);
    assert initial().contains_key([107]);
    assert initial().remove([107]) == Map::empty();
    assert initial().dom().len() == 1;
}";
    assertions(source, true);
    assertions(&source.replace("Some([2])", "Some([1])"), false);
}

#[test]
fn finite_collections_use_extensional_equality() {
    assertions(
        "
spec fn one() -> Set<int> { Set::empty().insert(1).insert(1) }
spec fn get(m: Map<int, Set<int>>, key: int) -> Option<Set<int>> { m.get(key) }
fn main() {
    assert one().len() == 1;
    assert one().insert(2).remove(1).contains(2);
    assert one().remove(3).remove(1) == Set::empty();
    assert one().insert(2) == Set::empty().insert(2).insert(1);
    assert Map::empty::<int, bool>().insert(1, false).insert(2, true) ==
           Map::empty().insert(2, true).insert(1, false);
    assert get(Map::empty().insert(2, one()), 2) == Some(one());
    assert get(Map::empty(), 2) == None;
}",
        true,
    );
}

#[test]
fn collection_operations_check_types_arity_and_positions() {
    err02(
        "fn f(m: Map<u8, bool>) {} fn main() {}",
        codes::BAD_TYPE_POSITION,
    );
    err02(
        "fn f(x: Option<Set<u8>>) {} fn main() {}",
        codes::BAD_TYPE_POSITION,
    );
    err02(
        "spec fn f() -> Map<bool> { Map::empty() } fn main() {}",
        codes::WRONG_TYPE_ARGUMENT_COUNT,
    );
    err02(
        "spec fn f() -> Set<bool> { Set::empty(1) } fn main() {}",
        codes::BAD_ARGUMENTS,
    );
    err02(
        "spec fn f(m: Map<bool,u8>) -> bool { m.contains_key(1u8) } fn main() {}",
        codes::TYPE_MISMATCH,
    );
    err02(
        "spec fn f(m: Map<u8,bool>) -> Map<u8,bool> { m.insert(1, 1u8) } fn main() {}",
        codes::TYPE_MISMATCH,
    );
    err02(
        "spec fn f(s: Set<bool>) -> bool { s.contains(true, false) } fn main() {}",
        codes::BAD_ARGUMENTS,
    );
    err02(
        "fn main() { assert Map::empty() == Map::empty(); }",
        codes::CANNOT_INFER,
    );
}

#[test]
fn a_collection_view_calls_the_checked_spec_method() {
    let src = "
struct Entry { key: u8, value: bool }
impl Entry {
    spec fn view(&self) -> Map<u8, bool> {
        Map::empty().insert(self.key, self.value)
    }
}
fn main() {
    let entry = Entry { key: 8, value: true };
    assert entry@.get(8) == Some(true);
    assert entry.view().remove(8) == Map::empty();
}";
    assertions(src, true);
    assertions(&src.replace("Some(true)", "Some(false)"), false);
    err02(
        &src.replace("view(&self)", "view(&mut self)"),
        codes::BAD_ARGUMENTS,
    );
    err02(
        &src.replace(
            "fn main()",
            "impl Entry { spec fn view(&self) -> bool { true } } fn main()",
        ),
        codes::DUPLICATE_DEFINITION,
    );
    let files = [
        (
            "src/main.mkt",
            "mod hidden; spec fn f(t: hidden::T) -> bool { t@ } fn main() {}",
        ),
        (
            "src/hidden.mkt",
            "pub struct T { value: bool } impl T { spec fn view(&self) -> bool { self.value } }",
        ),
    ];
    let ds = lower_02(&files).unwrap_err();
    assert!(ds.iter().any(|d| d.code == codes::PRIVATE_ITEM), "{ds:?}");
}

#[test]
fn concrete_record_layouts_require_consistent_specializations() {
    let source = "
struct Pair<K,V> { key: K, values: Vec<V> }
impl Pair<bool,u8> {
    fn new(k: bool) -> Self { Pair { key: k, values: vec_new() } }
}
fn main() {
    let pair: Pair<bool,u8> = Pair::new(true);
    assert pair.key && pair.values.len() == 0;
}";
    assertions(source, true);
    let (p, _) = ok02(source);
    let TypeDef::Struct(pair) = &p.types[0] else {
        panic!()
    };
    assert_eq!(pair.origin, Some(TypeOrigin::Instance));
    assert_eq!(pair.name.name, "Pair<bool,u8>");
    assert!(p
        .fns
        .iter()
        .any(|f| f.name.name == "main::Pair<bool,u8>::new"));
    assert_eq!(pair.fields[0].ty, Ty::Bool);
    assert_eq!(pair.fields[1].ty, Ty::Vec(Box::new(Ty::Int(IntTy::U8))));
    for wrong in ["Pair<bool, u64>", "Pair<u8, bool>"] {
        err02(
            &source.replace("pair: Pair<bool,u8>", &format!("pair: {wrong}")),
            codes::TYPE_MISMATCH,
        );
    }
    for wrong in ["Pair", "Pair<bool>", "Pair<bool, u8, u8>"] {
        err02(
            &source.replace("pair: Pair<bool,u8>", &format!("pair: {wrong}")),
            codes::WRONG_TYPE_ARGUMENT_COUNT,
        );
    }
    err02(&source.replace("key: k", "key: 1u8"), codes::TYPE_MISMATCH);
    err02(
        &format!("{source} impl Pair<u8,u8> {{ fn value() -> u8 {{ 1 }} }}"),
        codes::TYPE_MISMATCH,
    );
    err02(
        &source.replace("Pair<K,V>", "Pair<K: Copy,V>"),
        makoto_syntax::codes::Unsupported::Generics.code(),
    );
    err02(
        &source.replace("Pair<K,V>", "Pair<K,K>"),
        codes::DUPLICATE_MEMBER,
    );
    err02(
        &source.replace("Pair<bool,u8>", "Pair<bool,Seq<u8>>"),
        codes::BAD_TYPE_POSITION,
    );
    err02(
        "struct S { k: u8 } fn f(s: S<u8>) {} fn main() {}",
        codes::WRONG_TYPE_ARGUMENT_COUNT,
    );
}

#[test]
fn heap_removal_and_replacement_use_the_old_owner() {
    use makoto_interp::{candidate::evaluate, Interpreter, SpecValue as V};
    let (p, _) = ok02(
        "
fn main() -> u8 uses alloc {
    let mut v: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut v, 3);
    if !ok { return 42; }
    vec_push(&mut v, 1);
    vec_push(&mut v, 2);
    vec_push(&mut v, 3);
    let removed = vec_remove(&mut v, 1);
    assert v@ == [1,3] && removed == 2;
    let former = mem_replace(&mut v[0], 4u8);
    assert former == 1 && v@ == [4,3];
    0
}",
    );
    let entry = Interpreter::new(&p)
        .unwrap()
        .run_entry(&mut Vec::new())
        .unwrap();
    assert_eq!(entry.exit_status, Some(0));
    assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty());
    let op = |which| {
        p.fns
            .iter()
            .find(|f| f.intrinsic == Some(Intrinsic::Heap(which)))
            .unwrap()
    };
    let remove = op(HeapOp::VecRemove);
    let replace = op(HeapOp::MemReplace);
    assert_eq!((remove.requires.len(), remove.ensures.len()), (1, 3));
    assert_eq!((replace.requires.len(), replace.ensures.len()), (0, 2));
    for f in [remove, replace] {
        assert!(f
            .requires
            .iter()
            .chain(&f.ensures)
            .all(|c| c.origin == ClauseOrigin::Intrinsic));
    }
    let seq = |xs: &[i128]| V::seq(xs.iter().copied().map(V::int).collect());
    for (i, valid) in [(0, true), (1, true), (2, true), (3, false)] {
        let before = [(LocalId(0), seq(&[1, 2, 3])), (LocalId(1), V::int(i))];
        assert_eq!(
            evaluate(&p, &remove.requires[0].prop, &before, &[], None),
            Some(V::Bool(valid))
        );
    }
    for (result, after, correct) in [
        (2, [1, 3], [true, true]),
        (1, [1, 3], [false, true]),
        (2, [1, 2], [true, false]),
        (2, [3, 1], [true, false]),
    ] {
        let before = [(LocalId(0), seq(&[1, 2, 3])), (LocalId(1), V::int(1))];
        let final_values = [(LocalId(0), seq(&after))];
        for (k, is_true) in correct.into_iter().enumerate() {
            assert_eq!(
                evaluate(
                    &p,
                    &remove.ensures[k].prop,
                    &before,
                    &final_values,
                    Some(&V::int(result))
                ),
                Some(V::Bool(is_true))
            );
        }
    }
    for (result, after, correct) in [
        (1, 4, [true, true]),
        (4, 4, [false, true]),
        (1, 1, [true, false]),
    ] {
        let before = [(LocalId(0), V::int(1)), (LocalId(1), V::int(4))];
        let final_values = [(LocalId(0), V::int(after))];
        for (k, is_true) in correct.into_iter().enumerate() {
            assert_eq!(
                evaluate(
                    &p,
                    &replace.ensures[k].prop,
                    &before,
                    &final_values,
                    Some(&V::int(result))
                ),
                Some(V::Bool(is_true))
            );
        }
    }
}

#[test]
fn owned_utf8_map_handles_collisions_and_each_allocation_failure() {
    use makoto_interp::{AllocFailure, Interpreter};
    let client = include_str!("../../../../std/collections/tests/owned.mkt");
    let source = include_str!("../../../../std/collections/src/collections.mkt");
    let check = |main: &str, implementation: &str| {
        let files = [
            ("src/main.mkt", main.as_bytes()),
            ("src/collections.mkt", implementation.as_bytes()),
            (
                "src/collections.proof.mkt",
                include_bytes!("../../../../std/collections/src/collections.proof.mkt"),
            ),
            (
                "src/collections.spec.mkt",
                include_bytes!("../../../../std/collections/src/collections.spec.mkt"),
            ),
            (
                "src/string.mkt",
                include_bytes!("../../../../std/text/src/string.mkt"),
            ),
            (
                "src/string.proof.mkt",
                include_bytes!("../../../../std/text/src/string.proof.mkt"),
            ),
            (
                "src/string.spec.mkt",
                include_bytes!("../../../../std/text/src/string.spec.mkt"),
            ),
        ];
        let std = ["collections".to_string(), "string".to_string()];
        check_linked_package_with_std(
            LanguageProfile::V0_2,
            &files,
            &Options::default(),
            &std,
            &std.iter().cloned().collect(),
        )
        .map(|output| output.program)
    };
    let p = check(client, source).unwrap();
    let run = |p: &Program, failure| {
        Interpreter::new(p)
            .unwrap()
            .with_alloc_failure(failure)
            .run_entry(&mut Vec::new())
            .unwrap()
    };
    let complete = run(&p, AllocFailure::Never);
    assert_eq!(complete.exit_status, Some(0));
    assert!(complete.run.allocations > 0);
    assert!(
        complete.run.contracts_ok() && complete.run.unknown.is_empty(),
        "{complete:?}"
    );
    for i in 0..complete.run.allocations {
        let tested = run(&p, AllocFailure::At(i));
        assert_eq!(tested.exit_status, Some(42), "allocation {i}");
        assert!(
            tested.run.contracts_ok() && tested.run.unknown.is_empty(),
            "allocation {i}: {tested:?}"
        );
    }
    // A mutated implementation routes every key to the same chain. It
    // must fail even when linear lookup still reports the right values.
    let wrong = source.replace("    h\n}", "    0\n}");
    assert_ne!(source, wrong);
    let bad = run(&check(client, &wrong).unwrap(), AllocFailure::Never);
    assert!(!bad.run.violations.is_empty());
    for (text, code) in [
        (
            client.replace("HashMap<String, Vec<u8>>", "HashMap<u8, Vec<u8>>"),
            codes::TYPE_MISMATCH,
        ),
        (
            client.replace("let k1 =", "let hidden = table.buckets; let k1 ="),
            codes::PRIVATE_FIELD,
        ),
        (
            client.replace("String::try_from(\"A\")?", "bytes(b\"A\")?"),
            codes::TYPE_MISMATCH,
        ),
    ] {
        let ds = check(&text, source).unwrap_err();
        assert!(ds.iter().any(|d| d.code == code), "{ds:?}");
    }
}

#[test]
fn nested_record_arguments_are_canonical_in_either_declaration_order() {
    let first = "struct Wrap<T> { field: T } impl Wrap<Result<Slot<u8>,bool>> { fn from(value: Result<Slot<u8>,bool>) -> Self { Wrap { field: value } } }";
    let second =
        "struct Slot<U> { item: U } impl Slot<u8> { fn new() -> Self { Slot { item: 5 } } }";
    for (a, b) in [(first, second), (second, first)] {
        let source = format!("{a} {b} fn main() {{ let w = Wrap::from(Ok(Slot::new())); }}");
        let (p, _) = ok02(&source);
        assert!(p
            .types
            .iter()
            .any(|d| d.name().name == "Wrap<prelude::Result<main::Slot<u8>,bool>>"));
    }
    err02(
        "struct S<T> { val: T } impl S<S<u8>> { fn test() {} } fn main() {}",
        codes::TYPE_CYCLE,
    );
}

#[test]
fn record_depth_includes_previously_checked_aliases() {
    let mut source = "fn main() {} type A0 = u8;".to_owned();
    for n in 1..=65 {
        let prev = n - 1;
        source.push_str(&format!(
            "
struct R{n}<T> {{ item: T }}
impl R{n}<A{prev}> {{ fn tag() -> u8 {{ 0 }} }}
type A{n} = R{n}<A{prev}>;"
        ));
    }
    err02(&source, codes::INSTANTIATION_LIMIT);
}

#[test]
fn string_clone_preserves_utf8_and_embedded_zeroes_on_every_exit() {
    use makoto_interp::{AllocFailure, Interpreter};
    let main = r#"use std::string::String;
use std::string::utf8;

fn duplicate(key: &String) -> Result<String, AllocError>
    uses alloc
    ensures match result { Ok(copy) => copy@ == key@, Err(_) => true }
{
    let k: String = key.try_clone()?;
    Ok(k)
}

fn main() -> u8 uses alloc {
    match String::try_from("水\0") {
        Ok(original) => {
            let cloned = duplicate(&original);
            assert original@ == [230, 176, 180, 0] && utf8(original@);
            match cloned {
                Ok(copy) => {
                    assert copy@ == original@ && utf8(copy@);
                    let mut changed = copy;
                    // Exercise all four scalar widths after an embedded zero.
                    let appended = changed.try_push_str("!¢水😀");
                    assert original@ == [230, 176, 180, 0];
                    match appended {
                        Ok(_) => {
                            assert changed@ == [230, 176, 180, 0, 33, 194, 162,
                                                230, 176, 180, 240, 159, 152, 128];
                            assert utf8(changed@);
                            0
                        }
                        Err(_) => {
                            assert changed@ == original@;
                            3
                        }
                    }
                }
                Err(_) => 2,
            }
        }
        Err(_) => 1,
    }
}
"#;
    let implementation = include_str!("../../../../std/text/src/string.mkt");
    let check = |body: &str| {
        let files = [
            ("src/main.mkt", main.as_bytes()),
            ("src/string.mkt", body.as_bytes()),
            (
                "src/string.proof.mkt",
                include_bytes!("../../../../std/text/src/string.proof.mkt"),
            ),
            (
                "src/string.spec.mkt",
                include_bytes!("../../../../std/text/src/string.spec.mkt"),
            ),
        ];
        let std = ["string".to_string()];
        check_linked_package_with_std(
            LanguageProfile::V0_2,
            &files,
            &Options::default(),
            &std,
            &std.iter().cloned().collect(),
        )
        .unwrap()
        .program
    };
    let run = |p: &Program, failure| {
        Interpreter::new(p)
            .unwrap()
            .with_alloc_failure(failure)
            .run_entry(&mut Vec::new())
            .unwrap()
    };
    let p = check(implementation);
    // Construction, cloning and appending each have their own failure path.
    for (failure, expected) in [
        (AllocFailure::Never, 0),
        (AllocFailure::At(0), 1),
        (AllocFailure::At(1), 2),
        (AllocFailure::At(2), 3),
    ] {
        let entry = run(&p, failure);
        assert_eq!(entry.exit_status, Some(expected));
        assert!(
            entry.run.contracts_ok() && entry.run.unknown.is_empty(),
            "{entry:?}"
        );
    }
    let missing_copy =
        implementation.replace("vec_extend_from_slice(&mut copy, &self.storage);", "");
    assert_ne!(missing_copy, implementation);
    let bad = run(&check(&missing_copy), AllocFailure::Never);
    assert!(bad.run.violations.iter().any(|failure| {
        failure.id.item.name == "string::String::try_clone"
            && failure.id.class == makoto_interp::CheckClass::Postcondition
    }));
}

const STORE_SPEC: &str = include_str!("../../../../examples/0.2/kvstore/src/kvstore.spec.mkt");
const STORE_MAIN: &str = include_str!("../../../../examples/0.2/kvstore/src/main.mkt");
const STORE_BODY: &str = include_str!("../../../../examples/0.2/kvstore/src/kvstore.mkt");
const LINKED_STORE_EXAMPLES: usize = 13 + 12 + 9;

fn store_program(spec: &str) -> Program {
    check_store(spec, STORE_BODY, STORE_MAIN).unwrap()
}

fn check_store(spec: &str, body: &str, main: &str) -> Result<Program, Diagnostics> {
    let files = [
        ("src/main.mkt", main.as_bytes()),
        (
            "src/main.proof.mkt",
            include_bytes!("../../../../examples/0.2/kvstore/src/main.proof.mkt"),
        ),
        ("src/kvstore.mkt", body.as_bytes()),
        (
            "src/kvstore.proof.mkt",
            include_bytes!("../../../../examples/0.2/kvstore/src/kvstore.proof.mkt"),
        ),
        ("src/kvstore.spec.mkt", spec.as_bytes()),
        (
            "src/collections.mkt",
            include_bytes!("../../../../std/collections/src/collections.mkt"),
        ),
        (
            "src/collections.proof.mkt",
            include_bytes!("../../../../std/collections/src/collections.proof.mkt"),
        ),
        (
            "src/collections.spec.mkt",
            include_bytes!("../../../../std/collections/src/collections.spec.mkt"),
        ),
        (
            "src/string.mkt",
            include_bytes!("../../../../std/text/src/string.mkt"),
        ),
        (
            "src/string.proof.mkt",
            include_bytes!("../../../../std/text/src/string.proof.mkt"),
        ),
        (
            "src/string.spec.mkt",
            include_bytes!("../../../../std/text/src/string.spec.mkt"),
        ),
    ];
    let modules = ["collections".to_string(), "string".to_string()];
    let program = check_linked_package_with_std(
        LanguageProfile::V0_2,
        &files,
        &Options::default(),
        &modules,
        &modules.iter().cloned().collect(),
    )?.program;
    makoto_validate::validate(&program).unwrap();
    Ok(program)
}

#[test]
fn kvstore_get_cannot_invent_an_allocation_error() {
    let original = "let k: String = String::try_from(&key)?;\n    s.map.try_get_clone(&k)";
    assert_eq!(STORE_BODY.matches(original).count(), 1);
    for replacement in [
        "Err(AllocError)",
        "let k: String = String::try_from(&key)?;\n    Err(AllocError)",
    ] {
        let changed = STORE_BODY.replace(original, replacement);
        let errors = check_store(STORE_SPEC, &changed, STORE_MAIN).unwrap_err();
        assert!(errors.iter().any(|d| d.code == codes::UNJUSTIFIED_ALLOC_ERROR), "{errors:?}");
    }
}

#[test]
fn kvstore_demo_rejects_a_different_value_of_the_same_length() {
    let changed = STORE_MAIN.replace(r#""colour", b"green""#, r#""colour", b"black""#);
    let program = check_store(STORE_SPEC, STORE_BODY, &changed).unwrap();
    let mut bytes = vec![];
    let entry = makoto_interp::Interpreter::new(&program).unwrap().run_entry(&mut bytes).unwrap();
    assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty());
    assert_eq!(entry.exit_status, Some(1));
    assert_eq!(bytes, b"black\n");
}

#[test]
fn store_examples_place_each_key_in_its_bucket_and_reject_invalid_utf8() {
    use makoto_interp::{Interpreter, Verdict};
    for byte in b'h'..=b'k' {
        let changed = STORE_SPEC
            .replace("[107]", &format!("[{byte}]"))
            .replace("\"k\"", &format!("\"{}\"", char::from(byte)));
        let p = store_program(&changed);
        let examples = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut std::io::sink())
            .unwrap();
        assert_eq!(examples.examples.len(), LINKED_STORE_EXAMPLES);
        for example in examples.examples {
            assert!(
                example.passed() && example.run.as_ref().is_some_and(|r| r.unknown.is_empty()),
                "byte {byte}: {example:?}"
            );
        }
    }
    let invalid = store_program(&STORE_SPEC.replace("[107]", "[255]"));
    let reports = Interpreter::new(&invalid)
        .unwrap()
        .run_examples(&mut std::io::sink())
        .unwrap();
    assert!(reports.examples.iter().any(|e| !e.passed()
        && e.checks.iter().any(
            |c| matches!(&c.verdict, Verdict::IllDefined(msg) if msg.contains("string::from_bytes"))
        )));
}

#[test]
fn kvstore_runs_the_owned_examples_and_every_test_allocation_failure() {
    use makoto_interp::{AllocFailure, Interpreter};
    let program = store_program(STORE_SPEC);
    let interpreter = Interpreter::new(&program).unwrap();
    let mut output = vec![];
    let entry = interpreter.run_entry(&mut output).unwrap();
    assert!(
        entry.run.contracts_ok() && entry.run.unknown.is_empty(),
        "{entry:?}"
    );
    assert_eq!(entry.exit_status, Some(0));
    assert_eq!(output, b"green\n-\ngreen\n");
    // A read that fails after delete must not be mistaken for a missing
    // key. The first put must also succeed, even though the second replaces it.
    assert!(entry.run.allocations > 0);
    for index in 0..entry.run.allocations {
        let mut bytes = vec![];
        let fault = Interpreter::new(&program).unwrap()
            .with_alloc_failure(AllocFailure::At(index))
            .run_entry(&mut bytes).unwrap();
        assert_eq!(fault.exit_status, Some(1), "allocation {}: {bytes:?}", index + 1);
        assert_eq!(fault.run.allocations, index + 1, "continued after allocation failure");
        assert!(fault.run.contracts_ok() && fault.run.unknown.is_empty()
            && fault.run.conformance.is_empty(), "{fault:?}");
        assert_ne!(bytes, output, "success transcript after failure {}", index + 1);
    }
    let examples = interpreter.run_examples(&mut std::io::sink()).unwrap();
    assert_eq!(examples.examples.len(), LINKED_STORE_EXAMPLES);
    for example in examples.examples {
        assert!(
            example.passed()
                && example
                    .run
                    .as_ref()
                    .is_some_and(|run| run.unknown.is_empty()),
            "{example:?}"
        );
    }
    let run = |failure| {
        let results = Interpreter::new(&program)
            .unwrap()
            .with_alloc_failure(failure)
            .run_tests(&mut std::io::sink())
            .unwrap();
        assert_eq!(results.tests.len(), 3);
        for test in &results.tests {
            assert!(
                test.passed() && test.run.unknown.is_empty(),
                "{failure:?}: {test:?}"
            );
        }
        results
            .tests
            .iter()
            .map(|test| test.run.allocations)
            .max()
            .unwrap()
    };
    let attempts = run(AllocFailure::Never);
    assert!(attempts > 0);
    for i in 0..attempts {
        run(AllocFailure::At(i));
    }
}

#[test]
fn spec_vector_literals_keep_the_element_type_and_do_not_allocate() {
    let source = "
spec fn singleton(v: u8) -> Vec<u8> { [v] }
fn main() { assert singleton(9)@ == [9]; }";
    let (mut p, _) = ok02(source);
    let entry = makoto_interp::Interpreter::new(&p)
        .unwrap()
        .run_entry(&mut Vec::new())
        .unwrap();
    assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty());
    assert_eq!(entry.run.allocations, 0);
    assert!(makoto_validate::validate::require_profile_01(&p).is_err());
    let f = p
        .spec_fns
        .iter_mut()
        .find(|f| f.name.name == "singleton")
        .unwrap();
    let SpecKind::SeqLit(items) = &mut f.body.kind else {
        panic!("vector literal")
    };
    items[0].kind = SpecKind::Bool(false);
    items[0].ty = Ty::Bool;
    let errors = makoto_validate::validate(&p).unwrap_err();
    assert!(errors.iter().any(|d| d.code == "E0903"), "{errors:?}");
    err02(&source.replace("[v]", "[false]"), codes::TYPE_MISMATCH);
    assert!(lower("fn main() { let v: Vec<u8> = [1]; }").is_err());
}
