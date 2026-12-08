use super::*;
use crate::build::*;

const U8: Ty = Ty::Int(IntTy::U8);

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
        let_(tag, Rvalue::Variant { ty: kind, index: 1 }),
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
            Rvalue::Variant { ty: kind, index: 2 },
            "has no variant 2",
        ),
        (
            5,
            Rvalue::Variant {
                ty: record,
                index: 0,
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
