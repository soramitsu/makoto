use super::tests::program;
use super::*;
use makoto_interp::Interpreter;

fn records() -> Program {
    program(
        r#"
        pub fn put(input: Record, out: &mut Record, flag: &Tag, ghost certificate: int) -> Option<Tag> {
            out.small = input.small;
            out.tags[1] = flag;
            Some(flag)
        }
        "#,
        r#"
        pub enum Tag { Empty, Busy }
        pub type Small = i16 where -16 <= self && self <= 16;
        pub struct Record { pub small: Small, pub tags: [Tag; 2] }
        pub fn put(input: Record, out: &mut Record, flag: &Tag, ghost certificate: int) -> Option<Tag>
            ensures result == Some(flag);
        example put(
            Record { small: -7, tags: [Tag::Busy, Tag::Busy] },
            Record { small: 9, tags: [Tag::Empty, Tag::Empty] } =>
                Record { small: -7, tags: [Tag::Empty, Tag::Busy] },
            Tag::Busy,
            9999,
        ) == Some(Tag::Busy);
        "#,
    )
}

#[test]
fn harness_keeps_only_mutable_referents_and_renders_their_nominal_fields() {
    let mut p = records();
    let reports = Interpreter::new(&p)
        .unwrap()
        .run_examples(&mut Vec::new())
        .unwrap();
    let report = &reports.examples[0];
    let example = p.examples[report.index].clone();
    let (harness, observed) = example_harness(&mut p, &example, &report.inputs).unwrap();
    assert_eq!(observed, [1]);
    let mut body = harness.body.as_ref().unwrap().iter();
    assert!(body.any(|s| matches!(
        &s.kind,
        StmtKind::Let {
            rv: Rvalue::Coerce(_),
            ..
        }
    )));
    let (args, ghost) = body
        .find_map(|s| match &s.kind {
            StmtKind::Call {
                callee: Callee::Fn(id),
                args,
                ghost_args,
                ..
            } if *id == p.examples[0].callee => Some((args, ghost_args)),
            _ => None,
        })
        .unwrap();
    assert!(matches!(
        args.as_slice(),
        [Arg::Value(Operand::Move(_)), Arg::Mut(_), Arg::Shared(_)]
    ));
    assert_eq!(ghost.as_slice(), &[p.examples[0].args[3].before.clone()]);

    let id = append_case(&mut p, harness);
    let run = Interpreter::new(&p)
        .unwrap()
        .run_function(id, &[], &[], &mut Vec::new())
        .unwrap();
    assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
    assert_eq!(
        run.output,
        b"\n#makoto-observations result=Some(v1) ref0={-7,[v0,v1]}"
    );
    let example = report.run.as_ref().unwrap();
    assert_eq!(example.output, b"");
    let mut independently_rendered = Vec::new();
    render(
        example.referents[1].as_ref().unwrap(),
        &mut independently_rendered,
    );
    assert_eq!(independently_rendered, b"{-7,[v0,v1]}");
}

#[test]
fn invalid_example_inputs_refuse_harnessing_without_renumbering_the_suite() {
    let mut p = records();
    let reports = Interpreter::new(&p)
        .unwrap()
        .run_examples(&mut Vec::new())
        .unwrap();
    let example = &p.examples[0].clone();
    let error = example_harness(&mut p, example, &[]).unwrap_err();
    assert!(error.contains("missing evaluated example argument"));
    let mut unfit = reports.examples[0].inputs.clone();
    unfit[0] = SpecValue::Bool(false);
    let error = example_harness(&mut p, example, &unfit).unwrap_err();
    assert!(error.contains("an argument does not fit"));
    let mut entry = example.clone();
    entry.callee = p.entry.unwrap();
    assert_eq!(
        example_harness(&mut p, &entry, &[]).unwrap_err(),
        "the callee is the entry point"
    );
    assert_eq!(
        test_harness(&p, entry.callee).unwrap_err(),
        "the test is the entry point"
    );

    let (good, _) = example_harness(&mut p, example, &reports.examples[0].inputs).unwrap();
    let next = p.fns.len();
    let someone = example.callee;
    p.fns[someone.index()].name = QName::new("main", format!("harness_{next}"));
    let existing = p.fns[someone.index()].name.clone();
    let id = append_case(&mut p, good);
    assert_eq!(id.index(), next);
    assert_eq!(p.fns[someone.index()].name, existing);
    assert_eq!(
        p.fns[id.index()].name,
        QName::new("main", format!("harness_{}", next + 1))
    );
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
#[test]
#[cfg_attr(
    not(feature = "linux-recipe-tests"),
    ignore = "requires the Linux release toolchain"
)]
fn configured_native_harness_judges_values_fault_identity_and_raw_output_separately() {
    let mut p = records();
    let stdlib_builders = makoto_validate::build::intrinsic_id;
    let mut fail = b::FnBuilder::new("main", "fails_after_output", Ty::Unit);
    fail.uses(Effect::Io).test();
    let f = fail.finish(vec![
        b::print_str(stdlib_builders(Intrinsic::PrintStr), b"before"),
        b::unreachable(),
    ]);
    let fn_id = FnId(p.fns.len() as u32);
    p.fns.push(f);
    let interpreter = Interpreter::new(&p).unwrap();
    let examples = interpreter.run_examples(&mut Vec::new()).unwrap();
    let fault = interpreter
        .run_function(fn_id, &[], &[], &mut Vec::new())
        .unwrap();
    assert!(matches!(fault.outcome, Outcome::Fault(_)));
    assert_eq!(fault.output, b"before");
    let normal = examples.examples[0].run.as_ref().unwrap();
    let example = p.examples[0].clone();
    let (first, observed) =
        example_harness(&mut p, &example, &examples.examples[0].inputs).unwrap();
    let second = test_harness(&p, fn_id).unwrap();
    let ids = [append_case(&mut p, first), append_case(&mut p, second)];
    let recipe = crate::native::recipe().unwrap();
    let work = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
    let artifact = crate::native::build_checked_core(&p, &ids, &recipe, work.path()).unwrap();

    let check = |index, expected: &Run, observed: &[usize]| {
        judge(&artifact.path, index, work.path(), expected, observed).unwrap()
    };
    assert_eq!(check(0, normal, &observed), None);
    assert_eq!(check(1, &fault, &[]), None);
    assert!(
        check(2, normal, &observed)
            .unwrap()
            .contains("ended with status Some(2)")
    );
    assert!(
        check(0, normal, &[99])
            .unwrap()
            .contains("observations differ")
    );
    let mut wrong = fault.clone();
    wrong.output.push(0);
    assert!(
        check(1, &wrong, &[])
            .unwrap()
            .contains("output before the fault differs")
    );
    let Outcome::Fault(wrong_fault) = &mut wrong.outcome else {
        unreachable!()
    };
    wrong_fault.site = Site(wrong_fault.site.0 + 1);
    assert!(check(1, &wrong, &[]).unwrap().contains("fault record"));
    let mut limited = normal.clone();
    limited.outcome = Outcome::ResourceLimit(makoto_interp::ResourceLimit::Steps(1));
    assert!(
        check(0, &limited, &observed)
            .unwrap()
            .contains("nothing to compare")
    );
    let missing = judge(
        &work.path().join("absent"),
        0,
        work.path(),
        normal,
        &observed,
    )
    .unwrap_err();
    assert!(
        missing
            .iter()
            .any(|d| d.code == codes::IO && d.message.contains("cannot run the native harness"))
    );
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
#[test]
#[cfg_attr(
    not(feature = "linux-recipe-tests"),
    ignore = "requires the Linux release toolchain"
)]
fn configured_native_suite_counts_disagreements_but_skips_unrunnable_cases() {
    let root = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
    let path = root.path();
    std::fs::create_dir(path.join("src")).unwrap();
    std::fs::write(
        path.join("Kamotsu.toml"),
        r#"
        [package]
        name = "native-harness"
        version = "0.1.0"
        edition = "2027"
        [toolchain]
        makoto = "0.1.0"
    "#,
    )
    .unwrap();
    std::fs::write(
        path.join("src/main.mkt"),
        r#"
        mod m;
        #[test]
        fn covered() {}
        fn main() {}
    "#,
    )
    .unwrap();
    std::fs::write(
        path.join("src/m.mkt"),
        "pub fn pick(input: u8) -> u8 { input }\n",
    )
    .unwrap();
    std::fs::write(
        path.join("src/m.spec.mkt"),
        r#"
        pub fn pick(input: u8) -> u8 ensures result == input;
        example pick(7) == 7;
        example pick(9) != 8;
    "#,
    )
    .unwrap();
    let reporter = Reporter::silent();
    let ctx = crate::commands::Ctx::new(path.to_path_buf(), &reporter);
    let pkg = ctx.load().expect("load fixture");
    let verified = crate::compiler::check(&ctx, &pkg).unwrap();
    let interpreter = Interpreter::new(verified.program()).unwrap();
    let mut tests = interpreter.run_tests(&mut Vec::new()).unwrap();
    let mut examples = interpreter.run_examples(&mut Vec::new()).unwrap();
    assert_eq!(
        compare(&verified, &tests, &examples, path, &reporter, None, None).unwrap(),
        0
    );
    assert_eq!(reporter.error_count(), 0);

    let retained = examples.examples[0].run.as_mut().unwrap();
    retained.output.push(13);
    examples.examples[1].run = None;
    tests.tests[0].func = verified.program().entry.unwrap();
    assert_eq!(
        compare(&verified, &tests, &examples, path, &reporter, None, None).unwrap(),
        1
    );
    assert_eq!(reporter.error_count(), 1);

    examples.examples[0].inputs.clear();
    assert_eq!(
        compare(&verified, &tests, &examples, path, &reporter, None, None).unwrap(),
        0
    );
    assert_eq!(
        reporter.error_count(),
        1,
        "skips must not be recorded as disagreements"
    );
}
