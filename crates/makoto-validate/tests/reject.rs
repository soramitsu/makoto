//! The validator rejects deliberately ill-formed Core, rule by rule, with the documented code.

use makoto_core::*;
use makoto_validate::build::*;
use makoto_validate::{samples, validate, validate_partial};

fn codes(p: &Program) -> Vec<String> {
    match validate(p) {
        Ok(()) => Vec::new(),
        Err(ds) => ds.iter().map(|d| format!("{} {}", d.code, d.message)).collect(),
    }
}

#[track_caller]
fn rejects(p: &Program, code: &str) {
    let c = codes(p);
    assert!(
        c.iter().any(|m| m.starts_with(code)),
        "expected {code}, got:\n{}",
        if c.is_empty() { "(accepted)".to_string() } else { c.join("\n") }
    );
}

#[track_caller]
fn accepts(p: &Program) {
    let c = codes(p);
    assert!(c.is_empty(), "expected acceptance, got:\n{}", c.join("\n"));
}

const U8: IntTy = IntTy::U8;
const U32: IntTy = IntTy::U32;
const USIZE: IntTy = IntTy::Usize;

fn u8t() -> Ty {
    Ty::Int(U8)
}

/// A program with `main::f` built by `body` and an empty entry `main::main`.
fn with_fn(ret: Ty, build: impl FnOnce(&mut ProgramBuilder, &mut FnBuilder) -> Block) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", ret);
    let body = build(&mut pb, &mut f);
    pb.add_fn(f.finish(body));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    pb.finish()
}

fn func_mut<'a>(p: &'a mut Program, name: &str) -> &'a mut Func {
    let id = find_fn(p, "main", name).expect("function");
    &mut p.fns[id.index()]
}

fn body_mut<'a>(p: &'a mut Program, name: &str) -> &'a mut Block {
    func_mut(p, name).body.as_mut().unwrap()
}

#[test]
fn baseline_fixtures_are_accepted() {
    accepts(&with_fn(u8t(), |_, f| {
        let x = f.param("x", u8t(), ParamMode::Value);
        vec![ret(copy(x))]
    }));
}

// ---- E0900 structure -------------------------------------------------------------------

#[test]
fn missing_entry() {
    let mut p = samples::factorial();
    p.entry = None;
    rejects(&p, "E0900");
    assert!(validate_partial(&p).is_ok());
}

#[test]
fn entry_must_be_main_main() {
    let mut p = samples::factorial();
    p.entry = find_fn(&p, "main", "fact");
    rejects(&p, "E0900");
}

#[test]
fn callee_out_of_range() {
    let mut p = samples::factorial();
    let main = func_mut(&mut p, "main");
    main.body.as_mut().unwrap().insert(0, call(None, FnId(999), vec![]));
    let mut b = main.body.take().unwrap();
    number_sites(&mut b);
    main.body = Some(b);
    rejects(&p, "E0900");
}

#[test]
fn duplicate_item_names() {
    let mut p = samples::factorial();
    let f = func_mut(&mut p, "fact").clone();
    p.fns.push(f);
    rejects(&p, "E0900");
}

#[test]
fn span_outside_files() {
    let mut p = samples::factorial();
    func_mut(&mut p, "fact").span = makoto_base::Span::new(makoto_base::FileId(7), 0, 1);
    rejects(&p, "E0900");
}

// ---- E0901 type formation ------------------------------------------------------------------

#[test]
fn spec_only_type_in_exec_local() {
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            f.local("x", Ty::MathInt);
            vec![ret_unit()]
        }),
        "E0901",
    );
}

#[test]
fn slice_outside_reference_parameter() {
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            f.param("x", Ty::Slice(Box::new(u8t())), ParamMode::Value);
            vec![ret_unit()]
        }),
        "E0901",
    );
}

#[test]
fn array_of_slices_and_oversized_arrays() {
    // [0.2] Elements may have any executable type except a slice.
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            f.local("x", Ty::Array(Box::new(Ty::Slice(Box::new(u8t()))), 2));
            vec![ret_unit()]
        }),
        "E0901",
    );
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            f.local("x", Ty::Array(Box::new(u8t()), 65536));
            vec![ret_unit()]
        }),
        "E0901",
    );
}

#[test]
fn recursive_struct_and_cyclic_refinement() {
    let mut p = samples::aggregates();
    if let TypeDef::Struct(s) = &mut p.types[0] {
        s.fields.push(FieldDef { name: "me".into(), ty: Ty::Struct(TypeId(0)) });
        s.copy = false;
    }
    rejects(&p, "E0901");

    let mut pb = ProgramBuilder::new("t");
    let a = pb.add_refine("main", "A", Ty::Refined(TypeId(1)), s_bool(true));
    pb.add_refine("main", "B", Ty::Refined(a), s_bool(true));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0901");
}

#[test]
fn derive_copy_with_non_copy_field() {
    let mut pb = ProgramBuilder::new("t");
    let inner = pb.add_struct("main", "Inner", &[("x", u8t())], false);
    pb.add_struct("main", "Outer", &[("i", Ty::Struct(inner))], true);
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0901");
}

#[test]
fn a_slice_is_not_a_field_type() {
    // [0.2] Fields may have any executable type except a slice (an `Option` is fine).
    let mut pb = ProgramBuilder::new("t");
    pb.add_struct("main", "S", &[("o", Ty::Option(Box::new(u8t())))], true);
    pb.add_struct("main", "T", &[("s", Ty::Slice(Box::new(u8t())))], false);
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0901");
}

// ---- E0902 executable typing ---------------------------------------------------------------

#[test]
fn operand_types_must_match_exactly() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            let b = f.param("b", Ty::Int(IntTy::U16), ParamMode::Value);
            let t = f.temp(u8t());
            vec![let_(t, bin(BinOp::Add, copy(a), copy(b))), ret(copy(t))]
        }),
        "E0902",
    );
    // A refined operand must be weakened by an explicit `Coerce` first.
    let mut pb = ProgramBuilder::new("t");
    let pct = pb.add_refine("main", "Pct", u8t(), s_le(s_lift(s_self(u8t())), s_int(100)));
    let mut f = FnBuilder::new("main", "f", u8t());
    let a = f.param("a", Ty::Refined(pct), ParamMode::Value);
    let t = f.temp(u8t());
    pb.add_fn(f.finish(vec![let_(t, bin(BinOp::Add, copy(a), cint(1, U8))), ret(copy(t))]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0902");
}

#[test]
fn shift_amount_must_be_u32_and_neg_signed() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            let t = f.temp(u8t());
            vec![let_(t, bin(BinOp::Shl, copy(a), cint(1, U8))), ret(copy(t))]
        }),
        "E0902",
    );
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            let t = f.temp(u8t());
            vec![let_(t, un(UnOp::Neg, copy(a))), ret(copy(t))]
        }),
        "E0902",
    );
}

#[test]
fn copy_and_move_follow_the_copy_property() {
    let mut p = samples::aggregates();
    // `let b2 = move b` becomes `let b2 = copy b` (Buf is not Copy).
    let body = body_mut(&mut p, "main");
    for s in body.iter_mut() {
        if let StmtKind::Let { rv, .. } = &mut s.kind {
            if let Rvalue::Use(Operand::Move(l)) = rv {
                let l = *l;
                *rv = Rvalue::Use(Operand::Copy(l));
            }
        }
    }
    rejects(&p, "E0902");

    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            vec![ret(mov(a))]
        }),
        "E0902",
    );
}

#[test]
fn coercion_must_keep_the_base() {
    let mut pb = ProgramBuilder::new("t");
    let pct = pb.add_refine("main", "Pct", u8t(), s_le(s_lift(s_self(u8t())), s_int(100)));
    let mut f = FnBuilder::new("main", "f", Ty::Refined(pct));
    let a = f.param("a", Ty::Int(IntTy::U16), ParamMode::Value);
    let t = f.temp(Ty::Refined(pct));
    pb.add_fn(f.finish(vec![let_(t, Rvalue::Coerce(copy(a))), ret(copy(t))]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0902");
}

#[test]
fn load_of_non_copy_component() {
    let mut pb = ProgramBuilder::new("t");
    let s = pb.add_struct("main", "S", &[("x", u8t())], false);
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", Ty::Struct(s), ParamMode::Value);
    let t = f.temp(Ty::Struct(s));
    pb.add_fn(f.finish(vec![let_(t, Rvalue::Load(pl(a))), ret_unit()]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0902");
}

// ---- E0903 specification typing ------------------------------------------------------------

#[test]
fn spec_arithmetic_needs_int_operands() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            f.requires(s_lt(f.var(a), s_int(10)));
            vec![ret(copy(a))]
        }),
        "E0903",
    );
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            f.ensures(s_eq(f.result(), s_add(s_lift(f.var(a)), s_int(0))));
            vec![ret(copy(a))]
        }),
        "E0903",
    );
}

#[test]
fn clauses_are_propositions() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            f.requires(s_lift(f.var(a)));
            vec![ret(copy(a))]
        }),
        "E0903",
    );
}

#[test]
fn bound_variables_are_scoped_and_unique() {
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let b = f.binder("x", Ty::MathInt);
            f.requires(s_eq(s_bound(&b), s_int(0)));
            vec![ret_unit()]
        }),
        "E0903",
    );
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let b = f.binder("x", Ty::MathInt);
            let q = s_forall(vec![b.clone()], s_eq(s_bound(&b), s_bound(&b)));
            f.requires(q.clone());
            f.requires(q);
            vec![ret_unit()]
        }),
        "E0903",
    );
}

// ---- E0904 initialization and moves --------------------------------------------------------

#[test]
fn use_before_initialization() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let x = f.local("x", u8t());
            vec![ret(copy(x))]
        }),
        "E0904",
    );
}

#[test]
fn use_after_move_and_moved_in_loop() {
    let mut pb = ProgramBuilder::new("t");
    let s = pb.add_struct("main", "S", &[("x", u8t())], false);
    let sink = {
        let mut f = FnBuilder::new("main", "sink", Ty::Unit);
        f.param("s", Ty::Struct(s), ParamMode::Value);
        pb.add_fn(f.finish(vec![ret_unit()]))
    };
    // let a = S { 1 }; sink(move a); sink(move a);
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.local("a", Ty::Struct(s));
    pb.add_fn(f.finish(vec![
        let_(a, Rvalue::Struct { ty: s, fields: vec![cint(1, U8)] }),
        call(None, sink, vec![Arg::Value(mov(a))]),
        call(None, sink, vec![Arg::Value(mov(a))]),
        ret_unit(),
    ]));
    // let a = S { 1 }; while true decreases 0 { sink(move a); }
    let mut g = FnBuilder::new("main", "g", Ty::Unit);
    let a = g.local("a", Ty::Struct(s));
    pb.add_fn(g.finish(vec![
        let_(a, Rvalue::Struct { ty: s, fields: vec![cint(1, U8)] }),
        while_(vec![], cbool(true), vec![], vec![s_int(0)], vec![call(None, sink, vec![Arg::Value(mov(a))])]),
        ret_unit(),
    ]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    let c = codes(&p);
    assert!(c.iter().filter(|m| m.starts_with("E0904")).count() >= 2, "{c:#?}");
    assert!(c.iter().any(|m| m.contains("main::f")), "{c:#?}");
    assert!(c.iter().any(|m| m.contains("main::g")), "{c:#?}");
}

#[test]
fn initialization_at_a_join_is_the_intersection() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let c = f.param("c", Ty::Bool, ParamMode::Value);
            let x = f.local("x", u8t());
            vec![if_(copy(c), vec![let_(x, use_(cint(1, U8)))], vec![]), ret(copy(x))]
        }),
        "E0904",
    );
    accepts(&with_fn(u8t(), |_, f| {
        let c = f.param("c", Ty::Bool, ParamMode::Value);
        let x = f.local("x", u8t());
        vec![
            if_(copy(c), vec![let_(x, use_(cint(1, U8)))], vec![let_(x, use_(cint(2, U8)))]),
            ret(copy(x)),
        ]
    }));
}

#[test]
fn double_initialization_and_moving_reference_parameters() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let x = f.local("x", u8t());
            vec![let_(x, use_(cint(1, U8))), let_(x, use_(cint(2, U8))), ret(copy(x))]
        }),
        "E0904",
    );
    let mut pb = ProgramBuilder::new("t");
    let s = pb.add_struct("main", "S", &[("x", u8t())], false);
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let r = f.param("r", Ty::Struct(s), ParamMode::Ref);
    let t = f.local("t", Ty::Struct(s));
    pb.add_fn(f.finish(vec![let_(t, use_(mov(r))), ret_unit()]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0904");
}

// ---- E0905 loans -----------------------------------------------------------------------------

#[test]
fn the_same_balance_twice() {
    // Acceptance fixture #2: `transfer(&mut a, &mut a, 1)`.
    let mut p = samples::transfer();
    let body = body_mut(&mut p, "main");
    for s in body.iter_mut() {
        if let StmtKind::Call { args, .. } = &mut s.kind {
            if let [Arg::Mut(x), Arg::Mut(y), _] = args.as_mut_slice() {
                *y = x.clone();
                break;
            }
        }
    }
    rejects(&p, "E0905");
}

#[test]
fn exclusive_loan_and_read_of_one_root() {
    // f(&mut a, a) with a: u8.
    let mut pb = ProgramBuilder::new("t");
    let g = {
        let mut f = FnBuilder::new("main", "g", Ty::Unit);
        f.param("x", u8t(), ParamMode::RefMut);
        f.param("y", u8t(), ParamMode::Value);
        pb.add_fn(f.finish(vec![ret_unit()]))
    };
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.local_mut("a", u8t());
    pb.add_fn(f.finish(vec![
        let_(a, use_(cint(1, U8))),
        call(None, g, vec![Arg::Mut(pl(a)), Arg::Value(copy(a))]),
        ret_unit(),
    ]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0905");
}

#[test]
fn mutable_referent_type_is_exact() {
    // Lending a `Pct` place as `&mut u8` (soundness fixture).
    let mut pb = ProgramBuilder::new("t");
    let pct = pb.add_refine("main", "Pct", u8t(), s_le(s_lift(s_self(u8t())), s_int(100)));
    let g = {
        let mut f = FnBuilder::new("main", "g", Ty::Unit);
        f.param("x", u8t(), ParamMode::RefMut);
        pb.add_fn(f.finish(vec![ret_unit()]))
    };
    let h = {
        let mut f = FnBuilder::new("main", "h", Ty::Unit);
        f.param("x", u8t(), ParamMode::Ref);
        pb.add_fn(f.finish(vec![ret_unit()]))
    };
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.local_mut("a", Ty::Refined(pct));
    let t = f.temp(u8t());
    pb.add_fn(f.finish(vec![
        let_(t, use_(cint(5, U8))),
        let_(a, Rvalue::Coerce(copy(t))),
        call(None, h, vec![Arg::Shared(pl(a))]),
        call(None, g, vec![Arg::Mut(pl(a))]),
        ret_unit(),
    ]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let p = pb.finish();
    let c = codes(&p);
    // Only the `&mut` loan is rejected; the shared loan weakens to the base.
    assert_eq!(c.iter().filter(|m| m.starts_with("E0905")).count(), 1, "{c:#?}");
}

#[test]
fn elements_are_borrowable_only_at_checked_indices() {
    let mut p = samples::faults();
    let main = func_mut(&mut p, "main");
    let body = main.body.as_mut().unwrap();
    let mut idx = None;
    for s in body.iter() {
        if let StmtKind::Let { dst, rv: Rvalue::Array(_) } = &s.kind {
            idx = Some(dst.to_owned());
        }
    }
    let arr = idx.unwrap();
    for s in body.iter_mut() {
        if let StmtKind::Call { args, .. } = &mut s.kind {
            if let Some(Arg::Shared(pl)) = args.first_mut() {
                if pl.local == arr {
                    pl.proj.push(Proj::Index(arr));
                }
            }
        }
    }
    rejects(&p, "E0916");
}

// ---- E0906 writes ----------------------------------------------------------------------------

#[test]
fn writes_need_a_writable_root() {
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let x = f.local("x", u8t());
            vec![let_(x, use_(cint(1, U8))), assign(pl(x), cint(2, U8)), ret_unit()]
        }),
        "E0906",
    );
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let x = f.param("x", u8t(), ParamMode::Ref);
            vec![assign(pl(x), cint(2, U8)), ret_unit()]
        }),
        "E0906",
    );
    // `&mut` loan of an immutable local.
    let mut p = samples::transfer();
    for d in func_mut(&mut p, "main").locals.iter_mut() {
        d.mutable = false;
    }
    rejects(&p, "E0906");
}

#[test]
fn whole_slice_assignment() {
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let a = f.param("a", Ty::Slice(Box::new(u8t())), ParamMode::RefMut);
            let b = f.param("b", Ty::Slice(Box::new(u8t())), ParamMode::Ref);
            let _ = b;
            vec![assign(pl(a), cint(0, U8)), ret_unit()]
        }),
        "E0906",
    );
}

// ---- E0907 exits -----------------------------------------------------------------------------

#[test]
fn implicit_exit_and_dead_code() {
    rejects(&with_fn(Ty::Unit, |_, _| vec![]), "E0907");
    rejects(&with_fn(Ty::Unit, |_, _| vec![ret_unit(), ret_unit()]), "E0907");
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let c = f.param("c", Ty::Bool, ParamMode::Value);
            vec![if_(copy(c), vec![ret_unit()], vec![unreachable()]), ret_unit()]
        }),
        "E0907",
    );
    rejects(&with_fn(u8t(), |_, _| vec![ret_unit()]), "E0907");
    rejects(&with_fn(Ty::Unit, |_, _| vec![ret(cunit())]), "E0907");
}

// ---- E0908 patterns --------------------------------------------------------------------------

fn switch_fn(scrut_ty: Ty, arms: Vec<Pattern>) -> Program {
    with_fn(Ty::Unit, |_, f| {
        let x = f.param("x", scrut_ty, ParamMode::Value);
        vec![switch(copy(x), arms.into_iter().map(|p| (p, vec![ret_unit()])).collect())]
    })
}

#[test]
fn switch_arms_exhaustive_ordered_disjoint() {
    let opt = Ty::Option(Box::new(u8t()));
    accepts(&switch_fn(opt.clone(), vec![Pattern::Some(None), Pattern::None]));
    rejects(&switch_fn(opt.clone(), vec![Pattern::Some(None)]), "E0908");
    rejects(&switch_fn(opt.clone(), vec![Pattern::Some(None), Pattern::None, Pattern::Wildcard]), "E0908");
    rejects(&switch_fn(opt.clone(), vec![Pattern::Wildcard, Pattern::None]), "E0908");
    rejects(&switch_fn(opt, vec![Pattern::None, Pattern::None, Pattern::Wildcard]), "E0908");
    rejects(&switch_fn(u8t(), vec![Pattern::Int("256".into()), Pattern::Wildcard]), "E0908");
    rejects(&switch_fn(u8t(), vec![Pattern::Int("01".into()), Pattern::Wildcard]), "E0908");
    rejects(&switch_fn(u8t(), vec![Pattern::Int("1".into())]), "E0908");
    rejects(&switch_fn(Ty::Bool, vec![Pattern::Int("1".into()), Pattern::Wildcard]), "E0908");
    accepts(&switch_fn(Ty::Bool, vec![Pattern::Bool(true), Pattern::Bool(false)]));
    // All 256 values of u8 are exhaustive without a wildcard.
    accepts(&switch_fn(u8t(), (0..256).map(|v| Pattern::Int(v.to_string())).collect()));
}

// ---- E0909 effects ---------------------------------------------------------------------------

#[test]
fn effects_contain_callees() {
    let mut p = samples::binary_search();
    func_mut(&mut p, "print_result").effects.clear();
    rejects(&p, "E0909");
    let mut p = samples::binary_search();
    func_mut(&mut p, "main").effects = vec![Effect::Io, Effect::Io];
    rejects(&p, "E0909");
}

// ---- E0910 call graph ------------------------------------------------------------------------

#[test]
fn mutual_recursion_is_rejected() {
    let mut pb = ProgramBuilder::new("t");
    let a = pb.reserve_fn();
    let b = pb.reserve_fn();
    pb.define_fn(a, FnBuilder::new("main", "a", Ty::Unit).finish(vec![call(None, b, vec![]), ret_unit()]));
    pb.define_fn(b, FnBuilder::new("main", "b", Ty::Unit).finish(vec![call(None, a, vec![]), ret_unit()]));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0910");
}

#[test]
fn decreases_exactly_for_self_recursion() {
    let mut p = samples::factorial();
    func_mut(&mut p, "fact").decreases.clear();
    rejects(&p, "E0910");
    let mut p = samples::transfer();
    func_mut(&mut p, "transfer").decreases.push(s_int(0));
    rejects(&p, "E0910");
    let mut p = samples::binary_search();
    p.spec_fns[0].recursive = true;
    rejects(&p, "E0910");
}

#[test]
fn recursive_functions_cannot_be_forced_inline() {
    let mut p = samples::factorial();
    func_mut(&mut p, "fact").inline_always = true;
    rejects(&p, "E0910");
}

// ---- E0911 ghost separation ------------------------------------------------------------------

#[test]
fn ghost_locals_stay_out_of_executable_code() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let g = f.ghost_local("g", u8t());
            vec![ghost(GhostKind::Let { dst: g, value: s_mint(1, U8) }), ret(copy(g))]
        }),
        "E0911",
    );
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let x = f.local("x", u8t());
            vec![ghost(GhostKind::Let { dst: x, value: s_mint(1, U8) }), ret_unit()]
        }),
        "E0911",
    );
    accepts(&with_fn(Ty::Unit, |_, f| {
        let g = f.ghost_local("g", Ty::MathInt);
        let gs = f.var(g);
        vec![ghost(GhostKind::Let { dst: g, value: s_int(1) }), assert_(s_eq(gs, s_int(1))), ret_unit()]
    }));
}

// ---- E0912 sites -----------------------------------------------------------------------------

#[test]
fn sites_dense_preorder() {
    let mut p = samples::binary_search();
    let body = body_mut(&mut p, "binary_search");
    body[1].site = Site(2);
    body[2].site = Site(1);
    rejects(&p, "E0912");
}

// ---- E0913 specification contexts ------------------------------------------------------------

#[test]
fn old_and_result_only_where_allowed() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            f.requires(s_eq(s_old(f.var(a)), f.var(a)));
            vec![ret(copy(a))]
        }),
        "E0913",
    );
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            f.ensures(s_eq(s_result(Ty::Unit), s_unit()));
            vec![ret_unit()]
        }),
        "E0913",
    );
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            let r = f.result();
            f.ensures(s_eq(s_old(r), f.var(a)));
            vec![ret(copy(a))]
        }),
        "E0913",
    );
}

#[test]
fn contracts_mention_parameters_only() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", u8t(), ParamMode::Value);
            let x = f.local("x", u8t());
            f.requires(s_eq(f.var(x), f.var(a)));
            vec![let_(x, use_(copy(a))), ret(copy(x))]
        }),
        "E0913",
    );
}

#[test]
fn refinement_predicates_require_bounded_binders_and_are_closed() {
    let mut pb = ProgramBuilder::new("t");
    let mut lb = Locals::default();
    let b = lb.binder("k", Ty::MathInt);
    pb.add_refine("main", "Q", u8t(), s_forall(vec![b.clone()], s_eq(s_bound(&b), s_bound(&b))));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    rejects(&pb.finish(), "E0913");
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            f.requires(s_eq(s_self(u8t()), s_mint(1, U8)));
            vec![ret_unit()]
        }),
        "E0913",
    );
}

// ---- E0914 intrinsics ------------------------------------------------------------------------

#[test]
fn print_str_takes_one_byte_string() {
    let mut p = samples::binary_search();
    let body = body_mut(&mut p, "print_result");
    if let StmtKind::Switch { arms, .. } = &mut body[0].kind {
        if let StmtKind::Call { args, .. } = &mut arms[1].body[0].kind {
            args[0] = Arg::Value(cint(1, U8));
        }
    }
    rejects(&p, "E0914");
}

#[test]
fn intrinsic_signatures_are_exact() {
    let mut p = samples::factorial();
    let id = find_fn(&p, "@builtin", "print_uint").unwrap();
    p.fns[id.index()].locals[0].ty = Ty::Int(IntTy::I64);
    rejects(&p, "E0914");
}

#[test]
fn intrinsic_records_come_first_and_exactly() {
    let mut p = samples::factorial();
    p.fns[0].name.module = "builtin".into();
    rejects(&p, "E0914");
    let mut p = samples::factorial();
    p.fns.swap(0, 1);
    rejects(&p, "E0914");
    let mut p = samples::factorial();
    let extra = p.fns[4].clone();
    p.fns.push(extra);
    rejects(&p, "E0914");
    let mut p = samples::factorial();
    p.fns[2].span = makoto_base::Span::new(makoto_base::FileId(0), 0, 0);
    rejects(&p, "E0914");
}

#[test]
fn constants_are_closed_literal_trees() {
    let mut pb = ProgramBuilder::new("t");
    let pct = pb.add_refine("main", "Pct", u8t(), s_le(s_lift(s_self(u8t())), s_int(100)));
    let pair = pb.add_struct("main", "P", &[("a", Ty::Refined(pct)), ("b", Ty::Array(Box::new(u8t()), 2))], true);
    let pct_lit = |v: i128| s_coerce(s_mint(v, U8), Ty::Refined(pct));
    pb.add_const("main", "OK", Ty::Refined(pct), pct_lit(50));
    pb.add_const("main", "S", Ty::Struct(pair), s_struct(pair, vec![pct_lit(1), s_int_array(U8, &[7, 7])]));
    pb.add_const("main", "E", Ty::Array(Box::new(u8t()), 0), s_int_array(U8, &[]));
    pb.add_const("main", "O", Ty::Option(Box::new(Ty::Refined(pct))), s_some(pct_lit(3)));
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let good = pb.finish();
    accepts(&good);
    let with_value = |v: Spec| {
        let mut p = good.clone();
        p.consts[0].value = v;
        p
    };
    // The declared type is refined but the value is a bare literal.
    rejects(&with_value(s_mint(50, U8)), "E0903");
    rejects(&with_value(s_mint(50, U8)), "E0919");
    // Not a literal: `u8::MAX`, a nested coercion, a computation.
    rejects(&with_value(s_coerce(s_max(U8), Ty::Refined(TypeId(0)))), "E0919");
    rejects(&with_value(s_coerce(s_coerce(s_mint(5, U8), Ty::Refined(TypeId(0))), Ty::Refined(TypeId(0)))), "E0903");
    let mut p = good.clone();
    p.consts[2].value = s_repeat(s_mint(7, U8), 0);
    rejects(&p, "E0919");
    let mut p = good.clone();
    p.consts[1].value = s_struct(TypeId(1), vec![pct_lit(1), s_repeat(s_mint(7, U8), 2)]);
    rejects(&p, "E0919");
    let mut p = good.clone();
    p.consts[3].value = s_some(s_coerce(s_add(s_int(1), s_int(2)), Ty::Refined(TypeId(0))));
    rejects(&p, "E0903");
    // Closed: no locals.
    let mut lb = Locals::default();
    let x = lb.local("x", u8t());
    rejects(&with_value(s_coerce(s_local(x, u8t()), Ty::Refined(TypeId(0)))), "E0913");
}

#[test]
fn loops_whose_head_never_completes_normally() {
    // while { return 1 } test false decreases 0 do {}  — accepted as the last statement.
    let head_returns = |cond: Operand, body: Block, after: bool| {
        with_fn(u8t(), |_, f| {
            let t = f.temp(u8t());
            let mut b = vec![while_(vec![let_(t, use_(cint(1, U8))), ret(copy(t))], cond, vec![], vec![s_int(0)], body)];
            if after {
                b.push(ret(cint(2, U8)));
            }
            b
        })
    };
    accepts(&head_returns(cbool(false), vec![], false));
    accepts(&with_fn(Ty::Unit, |_, _| vec![while_exiting_head(vec![unreachable()], vec![], vec![s_int(0)])]));
    rejects(&head_returns(cbool(true), vec![], false), "E0918");
    rejects(&head_returns(cbool(false), vec![ghost(GhostKind::Assume { prop: s_bool(true) })], false), "E0918");
    // No continuation: nothing may follow, and nothing else is needed.
    rejects(&head_returns(cbool(false), vec![], true), "E0907");
}

#[test]
fn nested_recursive_spec_calls_are_rejected() {
    // spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { f(f(n - 1)) } }
    let build = |nested: bool| {
        let mut pb = ProgramBuilder::new("t");
        let id = pb.reserve_spec_fn();
        let mut sf = SpecFnBuilder::new("main", "f", Ty::MathInt);
        let n = sf.param("n", Ty::MathInt);
        sf.decreases(sf.var(n));
        let inner = s_call(id, vec![s_sub(sf.var(n), s_int(1))], Ty::MathInt);
        let rec = if nested { s_call(id, vec![inner], Ty::MathInt) } else { s_add(inner, s_int(1)) };
        let body = s_if(s_le(sf.var(n), s_int(0)), s_int(0), rec);
        pb.define_spec_fn(id, sf.finish(Some(id), body));
        let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
        pb.set_entry(main);
        pb.finish()
    };
    accepts(&build(false));
    rejects(&build(true), "E0910");
}

#[test]
fn lift_exactly_on_the_non_int_side_of_mixed_equality() {
    let fixture = |lhs_lifted: bool, rhs_lifted: bool| {
        with_fn(Ty::Unit, |_, f| {
            let x = f.param("x", u8t(), ParamMode::Value);
            let l = if lhs_lifted { s_lift(f.var(x)) } else { f.var(x) };
            let r = if rhs_lifted { s_lift(s_int(3)) } else { s_int(3) };
            f.requires(s_eq(l, r));
            vec![ret_unit()]
        })
    };
    accepts(&fixture(true, false));
    rejects(&fixture(false, false), "E0903");
    rejects(&fixture(true, true), "E0903");
}

#[test]
fn ranges_only_on_quantifier_binders() {
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            let mut b = f.range_binder("k", s_int(0), s_int(3));
            b.ty = Ty::MathInt;
            let e = s_let(b.clone(), s_int(1), s_eq(s_bound(&b), s_int(1)));
            f.requires(e);
            vec![ret_unit()]
        }),
        "E0903",
    );
    accepts(&with_fn(Ty::Unit, |_, f| {
        let b = f.range_binder("k", s_int(0), s_int(3));
        let prop = s_lt(s_bound(&b), s_int(3));
        vec![
            ghost(GhostKind::AssertForall { binders: vec![b], guard: None, prop, steps: vec![] }),
            ret_unit(),
        ]
    }));
}

#[test]
fn lift_only_from_machine_integers_and_nat() {
    rejects(
        &with_fn(Ty::Unit, |_, f| {
            f.requires(s_eq(s_lift(s_int(1)), s_int(1)));
            vec![ret_unit()]
        }),
        "E0903",
    );
}

#[test]
fn byte_strings_are_byte_arrays_outside_print_str() {
    // [0.2] A byte string is a `[u8; N]` value (ch. 03 §6.2), so it does not return a `u8`.
    rejects(
        &with_fn(u8t(), |_, _| vec![ret(cbytes(b"x"))]),
        "E0902",
    );
}

// ---- E0915 examples --------------------------------------------------------------------------

#[test]
fn example_shapes() {
    let mut p = samples::transfer();
    p.examples[0].name.name = "@example7".into();
    rejects(&p, "E0915");
    let mut p = samples::transfer();
    p.examples[0].args[0].after = None;
    rejects(&p, "E0915");
    let mut p = samples::transfer();
    p.examples[0].outcome = None;
    rejects(&p, "E0915");
    let mut p = samples::transfer();
    p.examples[0].args.pop();
    rejects(&p, "E0915");
    // A changed slice length is well-typed (the `example` obligation rejects it later).
    let mut p = samples::binary_search();
    p.examples[0].args[0].before = s_int_array(U32, &[1, 2, 3, 4]);
    accepts(&p);
}

// ---- E0916 checked indices -------------------------------------------------------------------

#[test]
fn index_must_be_checked_for_that_place() {
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", Ty::Slice(Box::new(u8t())), ParamMode::Ref);
            let i = f.local("i", Ty::Int(USIZE));
            let t = f.temp(u8t());
            vec![let_(i, use_(cint(0, USIZE))), let_(t, Rvalue::Load(pl_index(pl(a), i))), ret(copy(t))]
        }),
        "E0916",
    );
    rejects(
        &with_fn(u8t(), |_, f| {
            let a = f.param("a", Ty::Slice(Box::new(u8t())), ParamMode::Ref);
            let b = f.param("b", Ty::Slice(Box::new(u8t())), ParamMode::Ref);
            let i = f.temp(Ty::Int(USIZE));
            let t = f.temp(u8t());
            vec![
                bounds_check(i, cint(0, USIZE), pl(a)),
                let_(t, Rvalue::Load(pl_index(pl(b), i))),
                ret(copy(t)),
            ]
        }),
        "E0916",
    );
}

// ---- E0917 locals tables ---------------------------------------------------------------------

#[test]
fn locals_tables() {
    let mut p = samples::factorial();
    let f = func_mut(&mut p, "fact");
    for d in f.locals.iter_mut() {
        if let LocalOrigin::Temp(_) = d.origin {
            d.mutable = true;
            break;
        }
    }
    rejects(&p, "E0917");
    let mut p = samples::factorial();
    let f = func_mut(&mut p, "fact");
    let n = f.locals.len();
    f.locals[n - 1].origin = f.locals[n - 2].origin.clone();
    rejects(&p, "E0917");
    // A call destination that is a source local.
    let mut p = samples::factorial();
    let f = func_mut(&mut p, "fact");
    for d in f.locals.iter_mut() {
        if d.origin == (LocalOrigin::Temp(2)) {
            d.origin = LocalOrigin::Source { name: "rr".into(), shadow: 0 };
        }
    }
    rejects(&p, "E0917");
}

// ---- E0918 loops -----------------------------------------------------------------------------

#[test]
fn loops_need_measures_over_initialized_locals() {
    let mut p = samples::binary_search();
    for s in body_mut(&mut p, "binary_search").iter_mut() {
        if let StmtKind::While { decreases, .. } = &mut s.kind {
            decreases.clear();
        }
    }
    rejects(&p, "E0918");
    // An invariant mentioning `mid`, which is bound only inside the body.
    let mut p = samples::binary_search();
    let f = func_mut(&mut p, "binary_search");
    let mid = f.locals.iter().position(|d| d.origin == LocalOrigin::Source { name: "mid".into(), shadow: 0 }).unwrap();
    let mid_spec = s_local(LocalId(mid as u32), Ty::Int(USIZE));
    for s in f.body.as_mut().unwrap().iter_mut() {
        if let StmtKind::While { invariants, .. } = &mut s.kind {
            invariants.push(Clause { prop: s_eq(mid_spec.clone(), mid_spec.clone()), origin: ClauseOrigin::Inline, span: makoto_base::Span::DUMMY });
        }
    }
    rejects(&p, "E0904");
}

#[test]
fn input_record_requires_exact_effect_type_and_uniqueness() {
    let mut p = samples::factorial();
    p.fns.push(intrinsic_func(Intrinsic::ReadByte));
    accepts(&p);
    let index = p.fns.len() - 1;
    p.fns[index].effects.clear();
    rejects(&p, "E0914");
    p.fns[index] = intrinsic_func(Intrinsic::ReadByte);
    p.fns[index].ret = Ty::Unit;
    rejects(&p, "E0914");
    p.fns[index] = intrinsic_func(Intrinsic::ReadByte);
    p.fns.push(intrinsic_func(Intrinsic::ReadByte));
    rejects(&p, "E0914");
}
