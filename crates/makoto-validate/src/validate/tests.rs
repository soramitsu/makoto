use super::*;
use crate::build::*;

const U8: Ty = Ty::Int(IntTy::U8);

#[test]
fn ownership_queries_expand_shared_payloads_once_without_recursive_calls() {
    let mut b = ProgramBuilder::new("payloads");
    let mut ty = U8;
    for i in 0..8192 {
        ty = Ty::Enum(b.add_payload_enum("m", &format!("E{i}"), &[
            ("Left", vec![ty.clone()]), ("Right", vec![ty]),
        ]));
    }
    b.add_struct("m", "Value", &[("field", ty.clone())], true);
    let p = b.finish();
    validate_partial(&p).unwrap();
    assert!(is_copy(&p, &ty));
    assert!(!needs_drop(&p, &ty));
    assert!(!is_linear(&p, &ty));
    assert!(!V::new(&p).contains_handle(&ty));
}

#[test]
fn ownership_queries_distinguish_cycles_sharing_and_wrong_tags() {
    let mut b = ProgramBuilder::new("ownership");
    let e = b.add_enum("m", "Plain", &["A", "B"]);
    let bad = b.add_payload_enum("m", "Bad", &[("Case", vec![Ty::Enum(e), Ty::Refined(e)])]);
    let cycle = TypeId(b.program().types.len() as u32);
    b.add_payload_enum("m", "Cycle", &[("Again", vec![Ty::Enum(cycle)]), ("End", vec![Ty::Task(Box::new(U8))])]);
    let plain = TypeId(b.program().types.len() as u32);
    b.add_payload_enum("m", "PlainCycle", &[("Again", vec![Ty::Enum(plain)]), ("End", vec![U8])]);
    let p = b.finish();
    assert!(!is_copy(&p, &Ty::Enum(bad)));
    assert!(!is_copy(&p, &Ty::Enum(plain)));
    assert!(!is_linear(&p, &Ty::Enum(plain)));
    assert!(!is_copy(&p, &Ty::Enum(cycle)));
    assert!(needs_drop(&p, &Ty::Enum(cycle)));
    assert!(is_linear(&p, &Ty::Enum(cycle)));
    assert!(V::new(&p).contains_handle(&Ty::Enum(cycle)));
}

#[test]
fn by_value_cycles_report_only_members_in_declaration_order() {
    let mut b = ProgramBuilder::new("cycles");
    for (name, target) in [("Prefix", 3), ("A", 3), ("SelfLoop", 2), ("B", 1)] {
        b.add_struct("main", name, &[("next", Ty::Struct(TypeId(target)))], false);
    }
    b.add_struct("main", "Boxed", &[("next", Ty::Box(Box::new(Ty::Struct(TypeId(4)))))], false);
    let errors = validate_partial(&b.finish()).unwrap_err();
    assert_eq!(errors.len(), 3);
    for (d, name) in errors.iter().zip(["A", "SelfLoop", "B"]) {
        assert_eq!(d.code, E_TYPE_FORMATION);
        assert!(d.message.contains(&format!("struct main::{name} contains itself by value")));
    }
}

#[test]
fn refinement_cycles_also_report_each_chain_leading_to_them() {
    let mut b = ProgramBuilder::new("chains");
    for (name, target) in [("Prefix", 3), ("A", 3), ("SelfLoop", 2), ("B", 1), ("Tail", 0)] {
        b.add_refine("main", name, Ty::Refined(TypeId(target)), s_bool(true));
    }
    b.add_refine("main", "Valid", U8, s_bool(true));
    let errors = validate_partial(&b.finish()).unwrap_err();
    assert_eq!(errors.len(), 5);
    for (d, name) in errors.iter().zip(["Prefix", "A", "SelfLoop", "B", "Tail"]) {
        assert_eq!(d.code, E_TYPE_FORMATION);
        assert!(d.message.ends_with(&format!("refinement main::{name} is cyclic")));
    }
}

#[test]
fn long_forward_refinement_chains_are_valid() {
    let mut b = ProgramBuilder::new("chain");
    for i in 0..8192 {
        let base = if i == 8191 { U8 } else { Ty::Refined(TypeId(i + 1)) };
        b.add_refine("main", &format!("T{i}"), base, s_bool(true));
    }
    validate_partial(&b.finish()).unwrap();
}

#[test]
fn spec_dependencies_reject_a_refinement_in_its_own_call_argument() {
    let mut b = ProgramBuilder::new("calls");
    let positive = b.reserve_spec_fn();
    let r = Ty::Refined(b.add_refine("main", "R", U8, s_bool(true)));
    let mut f = SpecFnBuilder::new("main", "positive", Ty::Bool);
    f.param("n", r.clone());
    b.define_spec_fn(positive, f.finish(None, s_bool(true)));
    let mut p = b.finish();
    validate_partial(&p).unwrap();
    let TypeDef::Refine(def) = &mut p.types[0] else { unreachable!() };
    def.pred = s_call(positive, vec![s_coerce(s_self(U8), r)], Ty::Bool);
    rejects(&p, E_CALL_GRAPH, "cyclic specification dependency");
}

#[test]
fn spec_dependencies_distinguish_a_decreasing_call_from_a_hidden_self_call() {
    let mut b = ProgramBuilder::new("calls");
    let down = b.reserve_spec_fn();
    let r = Ty::Refined(b.add_refine("main", "R", U8, s_bool(true)));
    let mut f = SpecFnBuilder::new("main", "down", Ty::Bool);
    let n = f.param("n", Ty::MathInt);
    let n = f.var(n);
    f.decreases(n.clone());
    let step = s_call(down, vec![s_sub(n.clone(), s_int(1))], Ty::Bool);
    let body = s_if(s_le(n, s_int(0)), s_bool(true), step);
    b.define_spec_fn(down, f.finish(Some(down), body));
    let mut p = b.finish();
    let TypeDef::Refine(def) = &mut p.types[0] else { unreachable!() };
    def.pred = s_call(down, vec![s_lift(s_self(U8))], Ty::Bool);
    validate_partial(&p).unwrap();
    // A typed guard applies R's predicate even though the binder is unused.
    let guard = s_forall(vec![Binder { id: BoundId(0), name: "v".into(), ty: r, range: None }], s_bool(true));
    p.spec_fns[down.index()].requires.push(Clause { prop: guard, origin: ClauseOrigin::Inline, span: Span::DUMMY });
    rejects(&p, E_CALL_GRAPH, "cyclic specification dependency");
}

#[test]
fn spec_dependencies_reject_indirect_cycles_through_a_coercion() {
    let mut b = ProgramBuilder::new("calls");
    let positive = b.reserve_spec_fn();
    let r = Ty::Refined(b.add_refine("main", "R", U8, s_call(positive, vec![s_self(U8)], Ty::Bool)));
    let mut f = SpecFnBuilder::new("main", "positive", Ty::Bool);
    let n = f.param("n", U8);
    let mut g = SpecFnBuilder::new("main", "test", Ty::Bool);
    let x = g.param("x", U8);
    let coerced = s_coerce(g.var(x), r);
    let body = s_let(g.binder("unused", coerced.ty.clone()), coerced, s_bool(true));
    let test = b.add_spec_fn(g.finish(None, body));
    let body = s_call(test, vec![f.var(n)], Ty::Bool);
    b.define_spec_fn(positive, f.finish(None, body));
    rejects(&b.finish(), E_CALL_GRAPH, "spec function call cycle");
}

#[track_caller]
fn rejects(program: &Program, code: &str, message: &str) {
    let diagnostics = validate_partial(program).expect_err("mutated Core was accepted");
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == code && d.message.contains(message)),
        "expected {code} containing {message:?}, got {diagnostics:#?}",
    );
}

fn edit_body(program: &Program, function: FnId, edit: impl FnOnce(&mut Block)) -> Program {
    let mut changed = program.clone();
    edit(changed.fns[function.index()].body.as_mut().unwrap());
    changed
}

fn ghost_let(dst: LocalId, value: Spec) -> GhostStmt {
    step(GhostKind::Let { dst, value })
}

#[test]
fn ghost_match_joins_initialization_and_scopes_its_payload() {
    let mut builder = ProgramBuilder::new("ghost_match");
    let mut f = FnBuilder::new("main", "choose", Ty::Unit);
    let input = f.param("input", Ty::Option(Box::new(U8)), ParamMode::Value);
    let result = f.ghost_local("result", U8);
    let payload = f.binder("payload", U8);
    let matched = GhostKind::Match {
        scrutinee: f.var(input),
        arms: vec![
            GhostArm {
                pattern: SpecPattern::Some(Some(payload.clone())),
                steps: vec![ghost_let(result, s_bound(&payload))],
            },
            GhostArm {
                pattern: SpecPattern::None,
                steps: vec![ghost_let(result, s_mint(0, IntTy::U8))],
            },
        ],
    };
    let prop = s_le(s_lift(f.var(result)), s_int(255));
    let function = builder.add_fn(f.finish(vec![ghost(matched), assert_(prop), ret_unit()]));
    let program = builder.finish();
    validate_partial(&program).unwrap();

    let missed_arm = edit_body(&program, function, |body| {
        let StmtKind::Ghost(GhostKind::Match { arms, .. }) = &mut body[0].kind else {
            unreachable!();
        };
        arms[1].steps[0].kind = GhostKind::Assume { prop: s_bool(true) };
    });
    rejects(
        &missed_arm,
        E_INIT,
        "local is not definitely initialized here",
    );

    let mistyped_binder = edit_body(&program, function, |body| {
        let StmtKind::Ghost(GhostKind::Match { arms, .. }) = &mut body[0].kind else {
            unreachable!();
        };
        let SpecPattern::Some(Some(binder)) = &mut arms[0].pattern else {
            unreachable!();
        };
        binder.ty = Ty::Bool;
        arms[0].steps[0].kind = GhostKind::Let {
            dst: result,
            value: s_mint(0, IntTy::U8),
        };
    });
    rejects(
        &mistyped_binder,
        E_PATTERNS,
        "payload binder `payload` has type `bool`, the payload is `u8`",
    );

    let escaped_binder = edit_body(&program, function, |body| {
        let StmtKind::Ghost(GhostKind::Assert { prop, .. }) = &mut body[1].kind else {
            unreachable!();
        };
        *prop = s_eq(s_bound(&payload), s_mint(0, IntTy::U8));
    });
    rejects(
        &escaped_binder,
        E_SPEC_TYPING,
        "bound variable $0 is not in scope",
    );
}

#[test]
fn nested_lemma_steps_are_checked_in_preorder_and_proof_locals_do_not_escape() {
    let mut builder = ProgramBuilder::new("lemma_steps");
    let mut identity = LemmaBuilder::new("main", "identity");
    let value = identity.param("value", Ty::MathInt);
    identity.ensures(s_eq(identity.var(value), identity.var(value)));
    let identity = builder.add_lemma(identity.finish(Some(vec![])));

    let mut proof = LemmaBuilder::new("main", "proof");
    let within = proof.ghost_local("within", Ty::MathInt);
    let index = proof.range_binder("i", s_int(0), s_int(3));
    let prop = s_eq(s_bound(&index), s_bound(&index));
    let proof_steps = vec![
        step(GhostKind::AssertForall {
            binders: vec![index],
            guard: Some(s_bool(true)),
            prop,
            steps: vec![step(GhostKind::If {
                cond: s_bool(true),
                then_steps: vec![step(GhostKind::AssertBy {
                    prop: s_bool(true),
                    steps: vec![
                        ghost_let(within, s_int(17)),
                        step(GhostKind::LemmaCall {
                            lemma: identity,
                            args: vec![proof.var(within)],
                        }),
                    ],
                })],
                else_steps: vec![step(GhostKind::Assume { prop: s_bool(true) })],
            })],
        }),
        step(GhostKind::Assert {
            prop: s_bool(true),
            hint: Hint::Auto,
        }),
    ];
    let id = builder.add_lemma(proof.finish(Some(proof_steps)));
    let program = builder.finish();
    validate_partial(&program).unwrap();

    let edit_proof = |edit: fn(&mut [GhostStmt])| {
        let mut changed = program.clone();
        edit(changed.lemmas[id.index()].body.as_mut().unwrap());
        changed
    };
    let wrong_site = edit_proof(|body| {
        let GhostKind::AssertForall { steps, .. } = &mut body[0].kind else {
            unreachable!();
        };
        let GhostKind::If { else_steps, .. } = &mut steps[0].kind else {
            unreachable!();
        };
        else_steps[0].site = Site(2);
    });
    rejects(&wrong_site, E_SITES, "statement 5 in pre-order has site s2");

    let mut escaped = program.clone();
    let body = escaped.lemmas[id.index()].body.as_mut().unwrap();
    let GhostKind::Assert { prop, .. } = &mut body[1].kind else {
        unreachable!();
    };
    *prop = s_eq(s_local(within, Ty::MathInt), s_int(17));
    rejects(&escaped, E_INIT, "local is not definitely initialized here");

    let wrong_call = edit_proof(|body| {
        let GhostKind::AssertForall { steps, .. } = &mut body[0].kind else {
            unreachable!();
        };
        let GhostKind::If { then_steps, .. } = &mut steps[0].kind else {
            unreachable!();
        };
        let GhostKind::AssertBy { steps, .. } = &mut then_steps[0].kind else {
            unreachable!();
        };
        let GhostKind::LemmaCall { args, .. } = &mut steps[1].kind else {
            unreachable!();
        };
        args.clear();
    });
    rejects(
        &wrong_call,
        E_SPEC_TYPING,
        "lemma main::identity takes 1 arguments, given 0",
    );
}

#[test]
fn ghost_argument_reads_inside_a_range_alias_a_mutable_loan_unless_under_old() {
    let mut builder = ProgramBuilder::new("ghost_loan");
    let slice = Ty::Slice(Box::new(U8));
    let mut callee = FnBuilder::new("main", "check", Ty::Unit);
    callee.param("buffer", slice.clone(), ParamMode::RefMut);
    callee.param("proof", Ty::Bool, ParamMode::Ghost);
    let callee = builder.add_fn(callee.finish(vec![ret_unit()]));

    let mut caller = FnBuilder::new("main", "ask", Ty::Unit);
    let buffer = caller.param("buffer", slice.clone(), ParamMode::RefMut);
    let old_len = s_len(s_view(s_old(caller.var(buffer))));
    let index = caller.range_binder("i", s_int(0), old_len);
    let prop = s_le(s_int(0), s_bound(&index));
    let quantified = s_forall(vec![index], prop);
    let caller = builder.add_fn(caller.finish(vec![
        call_ghost(None, callee, vec![Arg::Mut(pl(buffer))], vec![quantified]),
        ret_unit(),
    ]));
    let program = builder.finish();
    validate_partial(&program).unwrap();

    let aliases = edit_body(&program, caller, |body| {
        let StmtKind::Call { ghost_args, .. } = &mut body[0].kind else {
            unreachable!();
        };
        let SpecKind::Forall(binders, _) = &mut ghost_args[0].kind else {
            unreachable!();
        };
        binders[0].range.as_mut().unwrap().1 = s_len(s_view(s_local(buffer, slice)));
    });
    rejects(
        &aliases,
        E_LOANS,
        "is lent `&mut` or moved and also occurs elsewhere in the same argument list",
    );
}

#[test]
fn byte_workspaces_require_bounded_capacity_effect_and_an_ordinary_callee() {
    let mut builder = ProgramBuilder::new("scratch");
    let slice = Ty::Slice(Box::new(U8));
    let mut callee = FnBuilder::new("main", "scratch_user", Ty::Int(IntTy::I64));
    callee.param("workspace", slice.clone(), ParamMode::RefMut);
    let callee = builder.add_fn(callee.finish(vec![ret(cint(0, IntTy::I64))]));
    let host_wipe = builder.add_fn(intrinsic_func(Intrinsic::Host(HostOp::Wipe)));

    let mut caller = FnBuilder::new("main", "scratch_owner", Ty::Unit);
    caller.uses(Effect::Io);
    let buffer = caller.param("buffer", slice, ParamMode::RefMut);
    let status = caller.temp(Ty::Int(IntTy::I64));
    let wiped = caller.temp(Ty::Int(IntTy::I64));
    let caller = builder.add_fn(caller.finish(vec![
        call(Some(status), callee, vec![Arg::Scratch(MAX_SCRATCH_BYTES)]),
        call(Some(wiped), host_wipe, vec![Arg::Mut(pl(buffer))]),
        ret_unit(),
    ]));
    let program = builder.finish();
    validate_partial(&program).unwrap();

    let scratch_arg = |at: usize, arg: Arg| {
        edit_body(&program, caller, |body| {
            let StmtKind::Call { args, .. } = &mut body[at].kind else {
                unreachable!();
            };
            args[0] = arg;
        })
    };
    validate_partial(&scratch_arg(0, Arg::Scratch(1))).unwrap();
    for size in [0, MAX_SCRATCH_BYTES + 1] {
        rejects(
            &scratch_arg(0, Arg::Scratch(size)),
            E_STRUCTURE,
            "invalid call-scoped byte workspace",
        );
    }
    rejects(
        &scratch_arg(1, Arg::Scratch(64)),
        E_STRUCTURE,
        "scratch workspaces require an ordinary function",
    );

    let mut wrong_formal = program.clone();
    wrong_formal.fns[callee.index()].locals[0].ty = Ty::Slice(Box::new(Ty::Int(IntTy::U16)));
    rejects(
        &wrong_formal,
        E_STRUCTURE,
        "invalid call-scoped byte workspace",
    );

    let mut wrong_effect = program;
    wrong_effect.fns[caller.index()].effects.clear();
    rejects(
        &wrong_effect,
        E_EFFECTS,
        "scratch_bytes requires the io effect",
    );
}

#[test]
fn scratch_charge_follows_the_source_profile_or_whole_core_profile() {
    let mut builder = ProgramBuilder::new("scratch");
    let mut callee = FnBuilder::new("main", "use_bytes", Ty::Unit);
    callee.param("buf", Ty::Slice(Box::new(U8)), ParamMode::RefMut);
    let callee = builder.add_fn(callee.finish(vec![ret_unit()]));
    let other = builder.add_fn(FnBuilder::new("main", "other", Ty::Unit).finish(vec![ret_unit()]));
    let mut main = FnBuilder::new("main", "main", Ty::Unit);
    main.uses(Effect::Io);
    let main = builder.add_fn(main.finish(vec![call(None, callee, vec![Arg::Scratch(1)]), ret_unit()]));
    builder.set_entry(main);
    let mut program = builder.finish();

    // The same Core with no profile tag is a valid legacy program.
    validate(&program).unwrap();
    require_profile_01(&program).unwrap();
    let diagnostics = validate_02(&program).unwrap_err();
    assert!(diagnostics.iter().any(|d| d.code == E_EFFECTS && d.message.contains("scratch_bytes requires the alloc effect")));

    // A 0.2 construct elsewhere in the program rules out that legacy charge.
    program.fns[other.index()].partial = true;
    rejects(&program, E_EFFECTS, "scratch_bytes requires the alloc effect");
    program.fns[other.index()].partial = false;
    program.fns[main.index()].effects = vec![Effect::Alloc];
    validate(&program).unwrap();
    validate_02(&program).unwrap();
    assert!(require_profile_01(&program).is_err());
}

#[test]
fn scratch_cannot_be_passed_as_a_lock_capture() {
    let mut builder = ProgramBuilder::new("scratch");
    let slice = Ty::Slice(Box::new(U8));
    let mut callback = FnBuilder::new("main", "under_lock", Ty::Unit);
    callback.param("content", U8, ParamMode::RefMut);
    callback.param("buf", slice.clone(), ParamMode::RefMut);
    let callback = builder.add_fn(callback.finish(vec![ret_unit()]));
    let mut caller = FnBuilder::new("main", "work", Ty::Unit);
    caller.uses(Effect::Alloc);
    caller.uses(Effect::Thread);
    let lock = caller.param("lock", Ty::Mutex(Box::new(U8)), ParamMode::Ref);
    let buf = caller.param("buf", slice, ParamMode::RefMut);
    let caller = builder.add_fn(caller.finish(vec![
        with_lock(None, pl(lock), callback, vec![Arg::Mut(pl(buf))]),
        ret_unit(),
    ]));
    let program = builder.finish();
    validate_partial(&program).unwrap();
    let changed = edit_body(&program, caller, |body| {
        let StmtKind::WithLock { args, .. } = &mut body[0].kind else { unreachable!() };
        args[0] = Arg::Scratch(8);
    });
    rejects(&changed, E_STRUCTURE, "scratch workspaces require an ordinary function");
}

#[test]
fn executable_aggregate_constructors_check_the_declared_layout_and_payload() {
    let mut builder = ProgramBuilder::new("aggregates");
    let record = builder.add_struct("main", "Header", &[("flag", Ty::Bool), ("byte", U8)], true);
    let kind = builder.add_enum("main", "Kind", &["Request", "Response"]);
    let byte = || cint(7, IntTy::U8);
    let mut f = FnBuilder::new("main", "construct", Ty::Unit);
    let header = f.temp(Ty::Struct(record));
    let pair = f.temp(Ty::Array(Box::new(U8), 2));
    let repeated = f.temp(Ty::Array(Box::new(U8), 2));
    let maybe = f.temp(Ty::Option(Box::new(U8)));
    let empty = f.temp(Ty::Option(Box::new(U8)));
    let tag = f.temp(Ty::Enum(kind));
    let function = builder.add_fn(f.finish(vec![
        let_(
            header,
            Rvalue::Struct {
                ty: record,
                fields: vec![cbool(true), byte()],
            },
        ),
        let_(pair, Rvalue::Array(vec![byte(), byte()])),
        let_(
            repeated,
            Rvalue::Repeat {
                elem: byte(),
                len: 2,
            },
        ),
        let_(maybe, Rvalue::Some(byte())),
        let_(empty, Rvalue::None),
        let_(tag, Rvalue::Variant { ty: kind, index: 1, fields: Vec::new() }),
        ret_unit(),
    ]));
    let program = builder.finish();
    validate_partial(&program).unwrap();

    let mistakes = [
        (
            0,
            Rvalue::Struct {
                ty: record,
                fields: vec![cbool(true)],
            },
            "has 2 fields, given 1",
        ),
        (
            0,
            Rvalue::Struct {
                ty: record,
                fields: vec![byte(), byte()],
            },
            "field `flag` has type `u8`, expected `bool`",
        ),
        (1, Rvalue::Array(vec![byte()]), "array of the wrong length"),
        (
            1,
            Rvalue::Array(vec![byte(), cbool(false)]),
            "element has type `bool`, expected `u8`",
        ),
        (
            2,
            Rvalue::Repeat {
                elem: byte(),
                len: 3,
            },
            "repeat of the wrong length",
        ),
        (
            3,
            Rvalue::Some(cbool(false)),
            "payload has type `bool`, expected `u8`",
        ),
        (5, Rvalue::None, "`None` into a non-Option destination"),
        (
            5,
            Rvalue::Variant { ty: kind, index: 2, fields: Vec::new() },
            "has no variant 2",
        ),
        (
            5,
            Rvalue::Variant {
                ty: record,
                index: 0,
                fields: Vec::new(),
            },
            "is not an enum",
        ),
    ];
    for (at, replacement, message) in mistakes {
        let changed = edit_body(&program, function, |body| {
            let StmtKind::Let { rv, .. } = &mut body[at].kind else {
                unreachable!();
            };
            *rv = replacement;
        });
        rejects(&changed, E_EXEC_TYPING, message);
    }
}

#[test]
fn example_observations_must_match_the_callee_even_when_every_value_is_closed() {
    let original = crate::samples::transfer();
    validate(&original).unwrap();
    let changed = |edit: fn(&mut Example)| {
        let mut p = original.clone();
        edit(&mut p.examples[0]);
        p
    };
    rejects(
        &changed(|e| e.name.name = "@example2".into()),
        E_EXAMPLE,
        "must be named",
    );
    rejects(
        &changed(|e| e.callee = FnId(u32::MAX)),
        E_STRUCTURE,
        "does not exist",
    );
    rejects(
        &changed(|e| e.callee = FnId(0)),
        E_EXAMPLE,
        "example of an intrinsic",
    );
    rejects(&changed(|e| e.args.clear()), E_EXAMPLE, "example gives 0");
    rejects(
        &changed(|e| e.args[0].before = s_bool(true)),
        E_EXAMPLE,
        "argument 0 has type",
    );
    rejects(
        &changed(|e| e.args[0].after = None),
        E_EXAMPLE,
        "needs `before => after`",
    );
    rejects(
        &changed(|e| e.args[0].after = Some(s_bool(true))),
        E_EXAMPLE,
        "outcome of argument 0 has type",
    );
    rejects(
        &changed(|e| e.args[2].after = Some(e.args[2].before.clone())),
        E_EXAMPLE,
        "cannot have an outcome",
    );
    rejects(
        &changed(|e| e.outcome = None),
        E_EXAMPLE,
        "needs an outcome",
    );
    rejects(
        &changed(|e| e.outcome = Some(s_int(0))),
        E_SPEC_TYPING,
        "example outcome",
    );
}

#[test]
fn switch_validation_checks_the_domain_before_accepting_a_default_arm() {
    use Pattern::{Bool, Int, Variant, Wildcard};
    let program = |ty: Ty, patterns: Vec<Pattern>| {
        let mut builder = ProgramBuilder::new("switches");
        builder.add_enum("main", "Light", &["Red", "Green"]);
        let mut f = FnBuilder::new("main", "choose", Ty::Unit);
        let x = f.param("x", ty, ParamMode::Value);
        let arms = patterns
            .into_iter()
            .map(|pattern| (pattern, vec![ret_unit()]))
            .collect();
        builder.add_fn(f.finish(vec![switch(copy(x), arms)]));
        builder.finish()
    };
    let color = Ty::Enum(TypeId(0));
    validate_partial(&program(color.clone(), vec![Variant(0), Variant(1)])).unwrap();
    validate_partial(&program(U8, vec![Int("255".into()), Wildcard])).unwrap();
    for (ty, patterns, message) in [
        (U8, vec![], "no arms"),
        (
            U8,
            vec![Int("01".into()), Wildcard],
            "not a canonical decimal",
        ),
        (U8, vec![Int("-1".into()), Wildcard], "outside"),
        (U8, vec![Int("256".into()), Wildcard], "outside"),
        (U8, vec![Bool(true), Wildcard], "does not fit"),
        (color.clone(), vec![Variant(2), Wildcard], "no variant"),
        (color, vec![Variant(0)], "not exhaustive"),
        (Ty::Bool, vec![Bool(true), Bool(true), Wildcard], "repeats"),
        (Ty::Bool, vec![Wildcard, Bool(true)], "follows a wildcard"),
        (
            Ty::Bool,
            vec![Bool(false), Bool(true), Wildcard],
            "wildcard arm is unreachable",
        ),
    ] {
        rejects(&program(ty, patterns), E_PATTERNS, message);
    }
}

#[test]
fn invalid_type_tables_are_rejected_even_if_no_function_mentions_the_type() {
    let mut builder = ProgramBuilder::new("schema");
    let flag = builder.add_enum("main", "Flag", &["Off", "On"]);
    let pair = builder.add_struct("main", "Pair", &[("flag", Ty::Enum(flag)), ("n", U8)], true);
    let holder = builder.add_struct("main", "Holder", &[("pair", Ty::Struct(pair))], false);
    let original = builder.finish();
    validate_partial(&original).unwrap();

    let mut cyclic = original.clone();
    let TypeDef::Struct(s) = &mut cyclic.types[pair.index()] else {
        unreachable!()
    };
    s.fields[0].ty = Ty::Struct(holder);
    rejects(&cyclic, E_TYPE_FORMATION, "contains itself by value");

    let mut repeated = original.clone();
    let TypeDef::Struct(s) = &mut repeated.types[pair.index()] else {
        unreachable!()
    };
    s.fields[1].name = "flag".into();
    rejects(&repeated, E_TYPE_FORMATION, "duplicate field");

    for (variants, message) in [
        (vec![], "no variants"),
        (vec!["On".into(), "On".into()], "duplicate variant"),
    ] {
        let mut changed = original.clone();
        let TypeDef::Enum(e) = &mut changed.types[flag.index()] else {
            unreachable!()
        };
        e.variants = variants;
        rejects(&changed, E_TYPE_FORMATION, message);
    }
}

#[test]
fn recursive_and_entry_function_metadata_cannot_override_the_body() {
    let original = crate::samples::factorial();
    validate(&original).unwrap();
    let fact = find_fn(&original, "main", "fact").unwrap();
    let changed = |edit: fn(&mut Func)| {
        let mut p = original.clone();
        edit(&mut p.fns[fact.index()]);
        p
    };
    rejects(
        &changed(|f| f.inline_always = true),
        E_CALL_GRAPH,
        "recursive function cannot use",
    );
    rejects(
        &changed(|f| f.decreases.clear()),
        E_CALL_GRAPH,
        "must be present exactly",
    );
    // D-212: clearing registers is allowed on a recursive function, never with inlining.
    validate(&changed(|f| f.clear_registers = true)).unwrap();
    rejects(
        &changed(|f| {
            f.clear_registers = true;
            f.inline_always = true;
        }),
        E_CALL_GRAPH,
        "excludes #[inline(always)]",
    );
    rejects(
        &changed(|f| f.test = true),
        E_STRUCTURE,
        "takes no parameters",
    );
    rejects(&changed(|f| f.body = None), E_STRUCTURE, "has no body");
    rejects(
        &changed(|f| f.body = Some(vec![])),
        E_EXITS,
        "completes without",
    );
    rejects(
        &changed(|f| f.effects = vec![Effect::Io, Effect::Io]),
        E_EFFECTS,
        "without duplicates",
    );
    rejects(
        &changed(|f| f.params[0].local = LocalId(1)),
        E_LOCALS,
        "parameters must be locals",
    );
}

#[test]
fn recursive_specs_and_lemmas_require_measures_on_the_actual_self_calls() {
    let mut builder = ProgramBuilder::new("induction");
    let count = builder.reserve_spec_fn();
    let call = |arg| s_call(count, vec![arg], Ty::MathInt);
    let mut f = SpecFnBuilder::new("main", "count", Ty::MathInt);
    let n = s_local(f.param("n", Ty::MathInt), Ty::MathInt);
    f.public()
        .requires(s_ge(n.clone(), s_int(0)))
        .decreases(n.clone());
    let body = s_if(
        s_eq(n.clone(), s_int(0)),
        s_int(0),
        s_add(s_int(1), call(s_sub(n, s_int(1)))),
    );
    builder.define_spec_fn(count, f.finish(Some(count), body));

    let induction = builder.reserve_lemma();
    let mut lemma = LemmaBuilder::new("main", "identity");
    let n = s_local(lemma.param("n", Ty::MathInt), Ty::MathInt);
    lemma
        .public()
        .requires(s_ge(n.clone(), s_int(0)))
        .ensures(s_eq(call(n.clone()), n.clone()))
        .decreases(n.clone());
    let proof = vec![step(GhostKind::If {
        cond: s_gt(n.clone(), s_int(0)),
        then_steps: vec![step(GhostKind::LemmaCall {
            lemma: induction,
            args: vec![s_sub(n, s_int(1))],
        })],
        else_steps: vec![],
    })];
    builder.define_lemma(induction, lemma.finish(Some(proof)));
    let program = builder.finish();
    validate_partial(&program).unwrap();
    assert_eq!(find_spec_fn(&program, "main", "count"), Some(count));
    assert!(program.spec_fns[count.index()].recursive);

    // Self-reference is valid in the body, but forbidden in argument,
    // precondition and measure positions, even under another expression.
    let mut nested = program.clone();
    nested.spec_fns[count.index()].body = call(s_add(s_int(1), call(s_int(0))));
    rejects(&nested, E_CALL_GRAPH, "arguments of another self-call");
    let mut pre = program.clone();
    pre.spec_fns[count.index()].requires[0].prop = s_eq(call(s_int(0)), s_int(0));
    rejects(&pre, E_CALL_GRAPH, "requires clause calls");
    let mut measure = program.clone();
    measure.spec_fns[count.index()].decreases[0] = s_add(s_int(1), call(s_int(0)));
    rejects(&measure, E_CALL_GRAPH, "measure calls");
    let mut flag = program.clone();
    flag.spec_fns[count.index()].recursive = false;
    rejects(&flag, E_CALL_GRAPH, "`recursive` is false");
    let mut missing = program.clone();
    missing.lemmas[induction.index()].decreases.clear();
    rejects(
        &missing,
        E_CALL_GRAPH,
        "exactly when the lemma calls itself",
    );
    let mut extra = program;
    extra.lemmas[induction.index()].body = Some(vec![]);
    rejects(&extra, E_CALL_GRAPH, "exactly when the lemma calls itself");
}

#[test]
fn refined_array_constants_must_be_fully_evaluated_at_every_leaf() {
    let mut builder = ProgramBuilder::new("digits");
    let byte = |n| s_mint(n, IntTy::U8);
    let digit = builder.add_refine("main", "Digit", U8, s_le(s_lift(s_self(U8)), s_int(9)));
    let ty = Ty::Refined(digit);
    let one = s_coerce(byte(1), ty.clone());
    let value = s_array(ty.clone(), vec![one.clone(), one.clone()]);
    let index = builder.add_const("main", "DIGITS", value.ty.clone(), value);
    let program = builder.finish();
    validate_partial(&program).unwrap();

    // Even equivalent, well-typed expressions aren't canonical constant values.
    let mut repeated = program.clone();
    repeated.consts[index].value = s_repeat(one.clone(), 2);
    rejects(&repeated, E_CONSTANTS, "never `Repeat`");
    let mut conditional = program.clone();
    let computed = s_coerce(s_if(s_bool(true), byte(1), byte(0)), ty.clone());
    conditional.consts[index].value = s_array(ty.clone(), vec![one, computed]);
    rejects(&conditional, E_CONSTANTS, "Coerce");
    let mut cyclic = program;
    let TypeDef::Refine(r) = &mut cyclic.types[digit.index()] else {
        unreachable!()
    };
    r.base = ty;
    rejects(&cyclic, E_TYPE_FORMATION, "is cyclic");
}

#[path = "malformed.rs"]
mod malformed;

#[path = "profile_02.rs"]
mod profile_02;
