//! Small lowered Core pairs. Exercise symbolic execution and inspect the
//! generated proof obligations separately. Generation must stay pending.
use super::*;
use crate::{
    equivalence::{prove, Mode},
    refinement::{self, Metric},
    Arg, BinOp, Block, Callee, ConstDef, ConstVal, FieldDef, IntTy, LocalDecl, LocalId,
    LocalOrigin, Operand, Param, Place, Proj, QName, Rvalue, Site, Spec, SpecKind, Stmt, StructDef,
    Ty, TypeDef, TypeId,
};
use makoto_base::Span;
use ParamMode::{RefMut, Value};

const L: FnId = FnId(0);
const R: FnId = FnId(1);
const BYTE: Ty = Ty::Int(IntTy::U8);
const SIZE: Ty = Ty::Int(IntTy::Usize);

fn locals(types: &[Ty]) -> Vec<LocalDecl> {
    types
        .iter()
        .enumerate()
        .map(|(i, ty)| LocalDecl {
            origin: LocalOrigin::Source {
                name: format!("x{i}"),
                shadow: 0,
            },
            ty: ty.clone(),
            ghost: false,
            mutable: false,
            span: Span::DUMMY,
        })
        .collect()
}

fn function(modes: &[ParamMode], types: &[Ty], ret: Ty, body: Block) -> Func {
    Func {
        name: QName::new("test", "left"),
        public: false,
        test: false,
        inline_always: false,
        clear_registers: false,
        contract_cases: vec![],
        params: modes
            .iter()
            .enumerate()
            .map(|(i, &mode)| Param {
                local: LocalId(i as u32),
                mode,
            })
            .collect(),
        ret,
        locals: locals(types),
        requires: vec![],
        ensures: vec![],
        trait_contract: None,
        decreases: vec![],
        effects: vec![],
        body: Some(body),
        intrinsic: None,
        partial: false,
        span: Span::DUMMY,
    }
}

fn pair_program(left: Func, mut right: Func) -> Program {
    right.name = QName::new("test", "right");
    Program {
        package: "test".into(),
        files: vec![],
        types: vec![],
        consts: vec![],
        spec_fns: vec![],
        lemmas: vec![],
        fns: vec![left, right],
        examples: vec![],
        entry: None,
    }
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt {
        kind,
        site: Site(0),
        span: Span::DUMMY,
    }
}

fn copy(id: u32) -> Operand {
    Operand::Copy(LocalId(id))
}

fn byte(n: u8) -> Operand {
    Operand::Const(ConstVal::int(n.into(), IntTy::U8))
}

fn bind(dst: u32, rv: Rvalue) -> Stmt {
    stmt(StmtKind::Let {
        dst: LocalId(dst),
        rv,
    })
}

fn binary(dst: u32, op: BinOp, lhs: Operand, rhs: Operand) -> Stmt {
    bind(dst, Rvalue::Binary { op, lhs, rhs })
}

fn set(id: u32, src: Operand) -> Stmt {
    stmt(StmtKind::Assign {
        place: Place::local(LocalId(id)),
        src,
    })
}

fn ret(value: Option<Operand>) -> Stmt {
    stmt(StmtKind::Return { value })
}

fn loop_stmt(head: Block, cond: Operand, body: Block) -> Stmt {
    stmt(StmtKind::While {
        head,
        cond,
        body,
        invariants: vec![],
        decreases: vec![],
        unroll: false,
    })
}

fn branch(cond: Operand, then_block: Block, else_block: Block) -> Stmt {
    stmt(StmtKind::If {
        cond,
        then_block,
        else_block,
    })
}

fn obligation(p: &Program) -> (String, Json) {
    let (text, report) = generate(p, L, R).unwrap();
    assert_eq!(report["status"], "pending");
    assert_eq!(report["method"], METHOD);
    assert!(text.contains("∃ o, L h args = some o ∧ R h args = some o"));
    assert!(text.ends_with("#print axioms MakotoProof.equivalent\n"));
    (text, report)
}

enum Form {
    Plain,
    ReversedGuard,
    Unrolled,
    PeeledAndUnrolled,
}

// x = 0; while x < limit { x += 1 }. Each peeled or unrolled
// increment includes its own test to keep the odd and zero cases.
fn counter(limit: Operand, form: Form) -> Func {
    let increment = |id| vec![binary(id, BinOp::Add, copy(1), byte(1)), set(1, copy(id))];
    let guarded = |id| {
        vec![
            binary(id, BinOp::Lt, copy(1), limit.clone()),
            branch(copy(id), increment(id + 1), vec![]),
        ]
    };
    let mut code = vec![set(1, byte(0))];
    if matches!(form, Form::PeeledAndUnrolled) {
        code.extend(guarded(4));
    }
    let mut body = increment(3);
    if matches!(form, Form::Unrolled | Form::PeeledAndUnrolled) {
        body.extend(guarded(6));
    }
    let guard = if matches!(form, Form::ReversedGuard) {
        binary(2, BinOp::Gt, limit, copy(1))
    } else {
        binary(2, BinOp::Lt, copy(1), limit)
    };
    code.extend([loop_stmt(vec![guard], copy(2), body), ret(None)]);
    function(
        &[Value, RefMut],
        &[BYTE, BYTE, Ty::Bool, BYTE, Ty::Bool, BYTE, Ty::Bool, BYTE],
        Ty::Unit,
        code,
    )
}

#[test]
fn paired_induction_keeps_guard_direction_and_mutable_answer() {
    let p = pair_program(
        counter(copy(0), Form::Plain),
        counter(copy(0), Form::ReversedGuard),
    );
    let proof = prove(&p, L, R, Mode::Loop).unwrap();
    assert_eq!(proof["method"], "core-inductive-loop-v1");
    assert_eq!(proof["inductive_loops"], 1);
    assert_eq!(proof["return_paths"], 2);
    let (text, report) = obligation(&p);
    assert_eq!(report["lean_loops"], 1);
    assert_eq!(report["mutable_parameters"], json!([1]));
    assert!(text.contains("abbrev Answer := (Nat × Unit × BitVec 8)"));
    assert!(text.contains("abbrev C0 := BitVec 8\nabbrev S0 := (Nat × BitVec 8)"));
    assert!(text.contains("v1 ≤ v0\ndef rank0"));
    assert!(text.contains("(~~~v1).toNat"));
    assert!(text.contains("apply paired _ _"));
    assert!(!text.contains("inductive Event"));
    assert_eq!((text, report), generate(&p, L, R).unwrap());

    let changed = pair_program(p.func(L).clone(), counter(byte(2), Form::Plain));
    assert!(prove(&changed, L, R, Mode::Loop).is_err());
    let mut stalled = p.fns[0].clone();
    let StmtKind::While { body, .. } = &mut stalled.body.as_mut().unwrap()[1].kind else {
        unreachable!()
    };
    body.clear();
    let stuck = pair_program(stalled.clone(), stalled);
    assert!(prove(&stuck, L, R, Mode::Loop).is_err());
    assert!(generate(&stuck, L, R).unwrap_err().contains("safety"));
}

#[test]
fn distinct_iteration_widths_require_a_history_and_residual_loops() {
    let p = pair_program(
        counter(copy(0), Form::Plain),
        counter(copy(0), Form::PeeledAndUnrolled),
    );
    assert!(prove(&p, L, R, Mode::FullState).is_err());
    let (text, report) = obligation(&p);
    assert_eq!(
        report["alignment"]["proof"],
        json!([{"pair":[0,0],"steps":[2,1],"prefix":[1,0]}])
    );
    assert!(text.contains("abbrev Answer := (History × Unit × BitVec 8)"));
    assert!(text.contains("apply pairedStride _ _ 1 0"));
    assert!(text.contains("= resume (Lstep0 h c) 1 s"));
    assert!(!text.contains("theorem startR0"));

    let fixed = pair_program(
        counter(byte(3), Form::Plain),
        counter(byte(3), Form::Unrolled),
    );
    let (text, report) = obligation(&fixed);
    assert_eq!(
        report["alignment"]["proof"],
        json!([{"expose":"L0","steps":4},{"expose":"R0","steps":4}])
    );
    for side in ["L", "R"] {
        assert!(text.contains(&format!("= peel ({side}step0 h c) 4 s")));
    }
}

#[test]
fn deadlines_count_the_last_guard_and_costs_compare_every_backedge() {
    let fast = counter(byte(3), Form::Plain);
    let mut slow = fast.clone();
    let StmtKind::While { body, .. } = &mut slow.body.as_mut().unwrap()[1].kind else {
        unreachable!()
    };
    body.push(set(1, copy(1)));
    let p = pair_program(slow, fast);
    let cost = refinement::Mode::Cost(Metric::Steps);
    let report = refinement::prove(&p, L, R, cost).unwrap();
    assert_eq!(report["inductive_loops"], 1);
    assert!(report.get("candidate_maximum").is_none());
    assert!(refinement::prove(&p, R, L, cost).is_err());

    // Initialization + four (comparison, decision) + three (add, write) + return.
    let timed = |deadline| refinement::Mode::Timed {
        deadline,
        predicate: None,
    };
    let report = refinement::prove(&p, L, R, timed(16)).unwrap();
    assert_eq!(report["fully_executed_loops"], 1);
    assert_eq!(report["teacher_maximum"]["steps"], 19);
    assert_eq!(
        report["candidate_maximum"],
        json!({"steps":16,"branches":4,"writes":4})
    );
    assert!(refinement::prove(&p, L, R, timed(15))
        .unwrap_err()
        .contains("needs 16 Core steps"));
}

#[test]
fn nested_nonlocal_jumps_skip_the_remaining_body_and_rebind_state() {
    use crate::{Pattern, SwitchArm};
    let jump = |pattern, kind| SwitchArm {
        pattern,
        body: vec![stmt(kind)],
    };
    let choices = stmt(StmtKind::Switch {
        scrutinee: copy(0),
        arms: vec![
            jump(Pattern::Int("0".into()), StmtKind::Continue { depth: 1 }),
            jump(Pattern::Int("1".into()), StmtKind::Break { depth: 1 }),
            jump(Pattern::Wildcard, StmtKind::Return { value: None }),
        ],
    });
    let inner = loop_stmt(vec![], Operand::Const(ConstVal::Bool(true)), vec![choices]);
    let mut left = counter(byte(3), Form::Plain);
    let StmtKind::While { body, .. } = &mut left.body.as_mut().unwrap()[1].kind else {
        unreachable!()
    };
    body.push(inner);
    let mut right = left.clone();
    right.body.as_mut().unwrap().insert(2, set(1, copy(1)));
    let mut p = pair_program(left, right);
    let (text, report) = obligation(&p);
    assert_eq!(report["inductive_loops"], 2);
    assert_eq!(report["max_loop_depth"], 2);
    assert_eq!(report["return_paths"], 3);
    assert!(text.contains("| ret (s : Answer)"));
    assert!(text.contains("| .br1 z => (let tick := z; some (.inr (.done (tick, v1))))"));
    assert!(text.contains("| .cont1 z => (let tick := z; some (.inl (tick, v1)))"));
    assert!(text.contains("| .ret z => (some (.inr (.ret z)))"));
    assert!(text.find("theorem check0").unwrap() < text.find("theorem check1").unwrap());

    p.fns[1].body.as_mut().unwrap()[2] = set(1, byte(3));
    assert!(prove(&p, L, R, Mode::FullState).is_err());
    assert!(generate(&p, L, R).unwrap_err().contains("alignment"));
}

fn place(local: u32, proj: Vec<Proj>) -> Place {
    Place {
        local: LocalId(local),
        proj,
    }
}

// while index < state.cells.len() {
//     touch(&mut state.cells[index], index, flag, &YES);
//     break;
// }
fn projected_call() -> Program {
    let cells = place(0, vec![Proj::Field(0)]);
    let state = TypeDef::Struct(StructDef {
        name: QName::new("test", "State"),
        fields: vec![
            FieldDef {
                name: "cells".into(),
                ty: Ty::byte_array(2),
            },
            FieldDef {
                name: "seen".into(),
                ty: Ty::Bool,
            },
        ],
        copy: true,
        linear: false,
        origin: None,
        span: Span::DUMMY,
    });
    let head = vec![
        bind(3, Rvalue::Len(cells.clone())),
        binary(4, BinOp::Lt, copy(1), copy(3)),
    ];
    let body = vec![
        stmt(StmtKind::BoundsCheck {
            dst: LocalId(5),
            place: cells,
            index: copy(1),
        }),
        stmt(StmtKind::Call {
            dst: Some(LocalId(6)),
            callee: Callee::Fn(FnId(2)),
            args: vec![
                Arg::Mut(place(0, vec![Proj::Field(0), Proj::Index(LocalId(5))])),
                Arg::Value(copy(1)),
                Arg::Shared(Place::local(LocalId(2))),
                Arg::Const(0),
            ],
            ghost_args: vec![],
        }),
        stmt(StmtKind::Break { depth: 0 }),
    ];
    let f = function(
        &[RefMut, Value, ParamMode::Ref],
        &[
            Ty::Struct(TypeId(0)),
            SIZE,
            Ty::Bool,
            SIZE,
            Ty::Bool,
            SIZE,
            Ty::Bool,
        ],
        Ty::Unit,
        vec![loop_stmt(head, copy(4), body), ret(None)],
    );
    let mut p = pair_program(f.clone(), f);
    p.types.push(state);
    p.consts.push(ConstDef {
        name: QName::new("test", "YES"),
        ty: Ty::Bool,
        value: Spec::new(SpecKind::Bool(true), Ty::Bool, Span::DUMMY),
        public: false,
        span: Span::DUMMY,
    });
    let mut helper = function(
        &[RefMut, Value, ParamMode::Ref, ParamMode::Ref],
        &[BYTE, SIZE, Ty::Bool, Ty::Bool],
        Ty::Bool,
        vec![set(0, byte(1)), ret(Some(copy(2)))],
    );
    helper.name = QName::new("test", "touch");
    p.fns.push(helper);
    p
}

#[test]
fn projected_calls_share_prestate_and_rebuild_only_the_selected_cell() {
    let mut p = projected_call();
    let (text, report) = obligation(&p);
    assert_eq!(report["matched_calls"], 2);
    assert_eq!(report["return_paths"], 3);
    assert_eq!(report["opaque_helpers"], json!(["test::touch"]));
    assert!(text.contains("const0 : Bool"));
    assert!(text.contains("f2 : Nat → (BitVec 8 × BitVec 64 × Bool × Bool) → (Bool × BitVec 8)"));
    assert!(text.contains("let v5 := v1; if v5.toNat ≥ 2 then none else"));
    assert!(text.contains("let reply := h.f2 tick"));
    assert!(text.contains("v1, v2, h.const0); let tick := tick + 1;"));
    assert!(text.contains("let v0 := (let (_, mktSlot1) := v0; ((let mktNew := (reply).2;"));
    for i in 0..2 {
        assert!(text.contains(&format!(
            "if v5 == ({i} : BitVec 64) then mktNew else mktSlot{i}"
        )));
    }
    assert!(text.contains("let v6 := (reply).1"));

    let mut traced = Body::new(&p, p.func(L), 'L', true);
    traced.entry().unwrap();
    assert!(traced.cuts[0]
        .step
        .contains("let reply := h.f2 tick.length actual; let tick := Event.call2 actual :: tick;"));

    p.fns[1].body.as_mut().unwrap().insert(
        1,
        stmt(StmtKind::Assign {
            place: place(0, vec![Proj::Field(1)]),
            src: Operand::Const(ConstVal::Bool(true)),
        }),
    );
    let observes = |path: &str| prove(&p, L, R, Mode::Observational(&[path.to_owned()]));
    assert!(observes("0.cells.1").is_ok());
    assert!(observes("0.cells.2").is_err());
    assert!(observes("0.seen").is_err());
    assert!(prove(&p, L, R, Mode::FullState).is_err());
    assert!(prove(&p, L, R, Mode::ReturnValue).is_ok());
    assert!(generate(&p, L, R).is_err());

    // The inclusive guard admits a live index equal to the length.
    let mut unsafe_pair = projected_call();
    for f in &mut unsafe_pair.fns[..2] {
        let StmtKind::While { head, .. } = &mut f.body.as_mut().unwrap()[0].kind else {
            unreachable!()
        };
        head[1] = binary(4, BinOp::Le, copy(1), copy(3));
    }
    assert!(generate(&unsafe_pair, L, R).unwrap_err().contains("safety"));
}

#[test]
fn exact_resource_bounds_charge_the_reached_helper_and_fail_closed() {
    use refinement::{Limits, Options, ResourceModel, Resources};
    let p = projected_call();
    let check = |model| {
        refinement::prove_with(
            &p,
            L,
            R,
            refinement::Mode::Cost(Metric::Nanoseconds),
            &Options {
                resources: Some(model),
                ..Default::default()
            },
        )
    };
    let mut model = ResourceModel {
        target: "test".into(),
        statement: Resources {
            nanoseconds: 2,
            ..Default::default()
        },
        calls: Default::default(),
        limits: Limits {
            nanoseconds: Some(18),
            ..Default::default()
        },
    };
    assert!(check(model.clone())
        .unwrap_err()
        .contains("missing resource costs for test::touch"));
    let call = Resources {
        nanoseconds: 4,
        io_bytes: 1,
        memory_bytes: 2,
        allocations: 1,
    };
    model.calls.insert("test::touch".into(), call);
    let report = check(model.clone()).unwrap();
    assert_eq!(
        report["candidate_maximum"],
        json!({"steps":7,"branches":1,"writes":0,"nanoseconds":18,"io_bytes":1,"memory_bytes":2,"allocations":1})
    );
    model.limits.nanoseconds = Some(17);
    assert!(check(model.clone())
        .unwrap_err()
        .contains("cost 18 exceeds 17"));
    model.limits.nanoseconds = None;
    model.calls.get_mut("test::touch").unwrap().nanoseconds = u64::MAX;
    assert!(check(model)
        .unwrap_err()
        .contains("resource counter overflow"));
}

#[test]
fn rebuilding_a_nested_option_preserves_only_active_variant_payloads() {
    use crate::{EnumDef, Pattern, SwitchArm};
    let id = TypeId(0);
    let message = Ty::Enum(id);
    let optional = Ty::Option(Box::new(message.clone()));
    let variant = |index, fields| Rvalue::Variant {
        ty: id,
        index,
        fields,
    };
    let arm = |pattern, dst, rv| SwitchArm {
        pattern,
        body: vec![
            bind(dst, rv),
            bind(dst + 1, Rvalue::Some(copy(dst))),
            ret(Some(copy(dst + 1))),
        ],
    };
    let inner = stmt(StmtKind::Switch {
        scrutinee: copy(1),
        arms: vec![
            arm(Pattern::Variant(0), 4, variant(0, vec![])),
            arm(
                Pattern::Bind {
                    variant: 1,
                    binds: vec![Some(LocalId(2)), Some(LocalId(3))],
                },
                6,
                variant(1, vec![copy(2), copy(3)]),
            ),
        ],
    });
    let outer = stmt(StmtKind::Switch {
        scrutinee: copy(0),
        arms: vec![
            SwitchArm {
                pattern: Pattern::Some(Some(LocalId(1))),
                body: vec![inner],
            },
            SwitchArm {
                pattern: Pattern::None,
                body: vec![bind(8, Rvalue::None), ret(Some(copy(8)))],
            },
        ],
    });
    let identity = function(
        &[Value],
        std::slice::from_ref(&optional),
        optional.clone(),
        vec![ret(Some(copy(0)))],
    );
    let rebuild = function(
        &[Value],
        &[
            optional.clone(),
            message.clone(),
            BYTE,
            Ty::Bool,
            message.clone(),
            optional.clone(),
            message,
            optional.clone(),
            optional.clone(),
        ],
        optional,
        vec![outer],
    );
    let mut p = pair_program(identity, rebuild);
    p.types.push(TypeDef::Enum(EnumDef {
        name: QName::new("test", "Message"),
        variants: vec!["Empty".into(), "Data".into()],
        payloads: vec![vec![], vec![BYTE, Ty::Bool]],
        origin: None,
        span: Span::DUMMY,
    }));
    let (text, report) = obligation(&p);
    assert_eq!(report["return_paths"], 3);
    assert!(text.contains("match v0 with | some v1"));
    assert!(text.contains("match v1 with | (Sum.inl _)"));
    assert!(text.contains("| (Sum.inr (v2, v3))"));
    assert!(text.contains("((Sum.inr (v2, v3)) : (Unit ⊕ (BitVec 8 × Bool)))"));
    let cost = refinement::Mode::Cost(Metric::Steps);
    assert!(refinement::prove(&p, R, L, cost).is_ok());

    let f = p.func(R);
    let payload = place(
        0,
        vec![
            Proj::Variant(1),
            Proj::Field(0),
            Proj::Variant(1),
            Proj::Field(0),
        ],
    );
    let read = values::load(&p, &f.locals, &payload).unwrap();
    assert!(read.contains("match (Option.getD v0 default) with | (Sum.inr mktPayload)"));
    let write = values::store(&p, &f.locals, &payload, "x").unwrap();
    assert!(write.starts_with("(Option.some ((Sum.inr (let (_, mktSlot1)"));
    assert!(write.contains("(x, mktSlot1)"));
    let tag = |id| {
        values::rvalue(
            &p,
            &f.locals,
            &Rvalue::Tag(Place::local(LocalId(id))),
            &Ty::Int(IntTy::U32),
        )
        .unwrap()
    };
    assert!(tag(0).contains("Option.isSome v0"));
    assert!(tag(1).contains("Sum.elim (fun _ => (0 : BitVec 32)) (fun _ => (1 : BitVec 32))"));

    // A constant None cannot stand in for a present, empty message.
    p.fns[1].body = Some(vec![bind(8, Rvalue::None), ret(Some(copy(8)))]);
    assert!(prove(&p, L, R, Mode::ReturnValue).is_err());
    assert!(refinement::prove(&p, R, L, cost)
        .unwrap_err()
        .contains("Some"));
}

#[test]
fn signed_decreases_uses_lifted_math_and_unsigned_ne_uses_the_direction() {
    use crate::SpecBinOp::{Add, Mul, Sub};
    let math = |kind| Spec::new(kind, Ty::MathInt, Span::DUMMY);
    let literal = |n: &str| math(SpecKind::Int(n.into()));
    let op = |op, a, b| math(SpecKind::Binary(op, Box::new(a), Box::new(b)));
    let countdown = |int, cmp| {
        let ty = Ty::Int(int);
        let value = |n| Operand::Const(ConstVal::int(n, int));
        let local = Spec::new(SpecKind::Local(LocalId(0)), ty.clone(), Span::DUMMY);
        let x = math(SpecKind::Lift(Box::new(local)));
        let measure = if int.signed() {
            op(Add, op(Mul, x, literal("2")), literal("1"))
        } else {
            op(Sub, x, literal("0"))
        };
        let mut lp = loop_stmt(
            vec![binary(1, cmp, copy(0), value(0))],
            copy(1),
            vec![binary(2, BinOp::Sub, copy(0), value(1)), set(0, copy(2))],
        );
        let StmtKind::While { decreases, .. } = &mut lp.kind else {
            unreachable!()
        };
        decreases.push(measure);
        // Keep the proposed signed measure nonnegative at the initial cut.
        let mut body = vec![];
        if int.signed() {
            body.push(binary(3, BinOp::Lt, copy(0), value(0)));
            body.push(branch(copy(3), vec![ret(None)], vec![]));
        }
        body.extend([lp, ret(None)]);
        let f = function(
            &[RefMut],
            &[ty.clone(), Ty::Bool, ty, Ty::Bool],
            Ty::Unit,
            body,
        );
        obligation(&pair_program(f.clone(), f)).0
    };
    let signed = countdown(IntTy::I8, BinOp::Gt);
    assert!(signed.contains("BitVec.slt (0 : BitVec 8) v0"));
    assert!(signed.contains("Int.toNat (((v0.toInt) * (2 : Int)) + (1 : Int))"));
    let unsigned = countdown(IntTy::U8, BinOp::Ne);
    assert!(unsigned.contains("(0 : BitVec 8) ≤ v0"));
    assert!(unsigned.contains("v0.toNat\ndef Lstep0"));
}

#[test]
fn long_array_literals_and_dynamic_indices_keep_the_exact_length() {
    let p = projected_call();
    let locals = locals(&[Ty::byte_array(129), SIZE]);
    let array = |n| {
        values::rvalue(
            &p,
            &locals,
            &Rvalue::Array((0..n).map(byte).collect()),
            &Ty::byte_array(n.into()),
        )
        .unwrap()
    };
    assert!(array(16).starts_with("((0 : BitVec 8),"));
    assert!(array(17).starts_with("(#[(0 : BitVec 8),"));
    assert!(!array(128).contains("Vector.append"));
    let large = array(129);
    assert!(large.starts_with("(Vector.append (n := 64) (m := 65) "));
    assert!(large.contains("(63 : BitVec 8)].toVector) (#[(64 : BitVec 8)"));
    assert!(large.ends_with("(128 : BitVec 8)].toVector))"));
    assert_eq!(ty(&p, &locals[0].ty).unwrap(), "(Vector (BitVec 8) 129)");
    let cell = place(0, vec![Proj::Index(LocalId(1))]);
    assert_eq!(
        values::load(&p, &locals, &cell).unwrap(),
        "(Vector.getD v0 v1.toNat default)"
    );
    assert_eq!(
        values::store(&p, &locals, &cell, "x").unwrap(),
        "(Vector.setIfInBounds v0 v1.toNat x)"
    );
    assert!(values::load(&p, &locals, &place(0, vec![Proj::Index(LocalId(0))])).is_none());
    let repeat = |len| {
        values::rvalue(
            &p,
            &locals,
            &Rvalue::Repeat { elem: byte(1), len },
            &Ty::byte_array(len),
        )
        .unwrap()
    };
    assert_eq!(repeat(2), "((1 : BitVec 8), (1 : BitVec 8))");
    assert_eq!(repeat(129), "(Vector.replicate 129 (1 : BitVec 8))");
}
