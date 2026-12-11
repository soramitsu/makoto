//! Validate Core independently of the source checker. These tests deliberately
//! construct trees that well-typed source cannot produce.
use super::*;

fn expression(body: Spec) -> Program {
    let mut builder = ProgramBuilder::new("expressions");
    builder.add_struct("main", "Pair", &[("left", U8), ("right", U8)], true);
    builder.add_enum("main", "Light", &["Red", "Green"]);
    let f = SpecFnBuilder::new("main", "value", body.ty.clone());
    builder.add_spec_fn(f.finish(None, body));
    builder.finish()
}

#[test]
fn expression_annotations_do_not_override_constructor_types() {
    use SpecKind::*;
    let node = |kind| Spec::new(kind, U8, Span::DUMMY);
    let byte = || s_mint(1, IntTy::U8);
    let x = || Box::new(byte());
    let pair = TypeId(0);
    let light = TypeId(1);
    validate_partial(&expression(s_field(s_struct(pair, vec![byte(), byte()]), 1, U8))).unwrap();
    for (bad, message) in [
        (node(Int("01".into())), "canonical decimal"),
        (node(Int("256".into())), "out of range"),
        (Spec::new(Int("-1".into()), Ty::MathNat, Span::DUMMY), "negative nat literal"),
        (Spec::new(Int("1".into()), Ty::Bool, Span::DUMMY), "integer literal must have type"),
        (node(Unit), "unit literal"),
        (s_lift(s_bool(true)), "only machine integers"),
        (s_coerce(byte(), U8), "same type"),
        (s_coerce(byte(), Ty::Bool), "changes the base type"),
        (s_coerce(s_unit(), U8), "changes the base type"),
        (s_neg(byte()), "operand of negation"),
        (s_eq(byte(), s_bool(true)), "equality between"),
        (s_machine(MachineOp::AddWrap, IntTy::U8, vec![byte()]), "takes 2 operands"),
        (s_field(byte(), 0, U8), "non-struct"),
        (s_field(s_struct(pair, vec![byte(), byte()]), 2, U8), "no field 2"),
        (node(View(x())), "non-array"),
        (s_len(byte()), "non-sequence"),
        (node(SeqIndex(x(), Box::new(s_int(0)))), "index of a non-sequence"),
        (s_update(byte(), s_int(0), byte()), "update of a non-sequence"),
        (s_subrange(byte(), s_int(0), s_int(1)), "subrange of a non-sequence"),
        (s_push(byte(), byte()), "push onto a non-sequence"),
        (s_concat(byte(), byte()), "concat of a non-sequence"),
        (node(SeqEmpty), "empty sequence"),
        (node(SeqLit(vec![byte()])), "sequence literal"),
        (s_struct(pair, vec![byte()]), "2 fields, given 1"),
        (node(Struct(light, vec![])), "non-struct type"),
        (node(Array(vec![byte()])), "array literal"),
        (node(Repeat(x(), 1)), "repeat whose type"),
        (node(Some(x())), "Some of a non-Option"),
        (node(None), "None of a non-Option"),
        (node(Variant(pair, 0, Vec::new())), "non-enum"),
        (s_variant(light, 2), "no variant 2"),
    ] {
        rejects(&expression(bad), E_SPEC_TYPING, message);
    }
}

#[test]
fn binder_identity_scope_and_range_are_checked_separately() {
    let mut names = SpecFnBuilder::new("main", "names", Ty::Bool);
    let binder = names.range_binder("i", s_int(0), s_int(2));
    let pred = s_le(s_int(0), s_bound(&binder));
    let quantified = s_forall(vec![binder.clone()], pred.clone());
    validate_partial(&expression(quantified.clone())).unwrap();
    rejects(&expression(s_and(quantified, pred)), E_SPEC_TYPING, "not in scope");
    rejects(&expression(s_exists(vec![], s_bool(true))), E_SPEC_TYPING, "without binders");
    rejects(&expression(s_forall(vec![binder.clone(), binder.clone()], s_bool(true))), E_SPEC_TYPING, "bound twice");
    rejects(&expression(s_let(binder.clone(), s_int(0), s_bool(true))), E_SPEC_TYPING, "outside a quantifier");
    let mut wrong = binder.clone();
    wrong.ty = Ty::Bool;
    rejects(&expression(s_forall(vec![wrong], s_bool(true))), E_SPEC_TYPING, "must have type int");
    let mut mistyped = s_bound(&binder);
    mistyped.ty = Ty::Bool;
    rejects(&expression(s_forall(vec![binder], mistyped)), E_SPEC_TYPING, "differs from the binder");
    let value = names.binder("value", Ty::Bool);
    rejects(&expression(s_let(value, s_int(1), s_bool(true))), E_SPEC_TYPING, "bound to");
    rejects(&expression(s_self(U8)), E_SPEC_CONTEXT, "outside a refinement");
    rejects(&expression(s_result(U8)), E_SPEC_CONTEXT, "allowed only");
    rejects(&expression(s_old(s_int(0))), E_SPEC_CONTEXT, "not allowed here");
    rejects(&expression(s_local(LocalId(0), U8)), E_STRUCTURE, "does not exist");
    rejects(&expression(s_call(SpecFnId(7), vec![], U8)), E_STRUCTURE, "does not exist");
    rejects(&expression(s_call(SpecFnId(0), vec![s_int(0)], U8)), E_SPEC_TYPING, "takes 0 arguments");
}

#[test]
fn executable_types_must_be_representable_even_in_unused_parameters() {
    for (ty, message) in [
        (Ty::Array(Box::new(U8), 65536), "exceeds 65535"),
        // [0.2] Elements and payloads may have any executable type except a slice.
        (Ty::Array(Box::new(Ty::Slice(Box::new(U8))), 1), "only behind a loan"),
        (Ty::Slice(Box::new(U8)), "only behind a loan"),
        (Ty::Option(Box::new(Ty::MathInt)), "specification-only"),
        (Ty::Struct(TypeId(9)), "struct definition"),
        (Ty::Enum(TypeId(9)), "enum definition"),
        (Ty::Refined(TypeId(9)), "refinement definition"),
        (Ty::MathInt, "specification-only"),
        (Ty::Seq(Box::new(U8)), "specification-only"),
    ] {
        let mut builder = ProgramBuilder::new("types");
        builder.add_struct("main", "Owned", &[], false);
        let mut f = FnBuilder::new("main", "unused", Ty::Unit);
        f.param("x", ty, ParamMode::Value);
        builder.add_fn(f.finish(vec![ret_unit()]));
        rejects(&builder.finish(), E_TYPE_FORMATION, message);
    }
}

#[test]
fn loan_weakening_is_shared_only_and_never_ignores_the_root() {
    let mut builder = ProgramBuilder::new("loans");
    let digit = builder.add_refine("main", "Digit", U8, s_le(s_lift(s_self(U8)), s_int(9)));
    let ty = Ty::Refined(digit);
    let mut read = FnBuilder::new("main", "read", Ty::Unit);
    read.param("x", U8, ParamMode::Ref);
    let read = builder.add_fn(read.finish(vec![ret_unit()]));
    let mut write = FnBuilder::new("main", "write", Ty::Unit);
    write.param("x", U8, ParamMode::RefMut);
    let write = builder.add_fn(write.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "caller", Ty::Unit);
    let n = f.param("n", ty, ParamMode::RefMut);
    let other = f.param("other", Ty::Bool, ParamMode::Ref);
    let ghost = f.param("proof", U8, ParamMode::Ghost);
    let uninit = f.local("later", U8);
    let caller = builder.add_fn(f.finish(vec![call(None, read, vec![Arg::Shared(pl(n))]), ret_unit()]));
    let original = builder.finish();
    validate_partial(&original).unwrap();
    for (target, args, code, message) in [
        (write, vec![Arg::Mut(pl(n))], E_LOANS, "exactly the formal type"),
        (write, vec![Arg::Mut(pl(other))], E_WRITES, "not writable"),
        (read, vec![Arg::Shared(pl(other))], E_LOANS, "referent type"),
        (read, vec![Arg::Shared(pl(ghost))], E_GHOST, "ghost local is lent"),
        (read, vec![Arg::Shared(pl(uninit))], E_INIT, "not definitely initialized"),
        (read, vec![Arg::Shared(pl(LocalId(99)))], E_STRUCTURE, "root #99"),
        // [0.2] Element places are borrowable; the index must be a checked one.
        (read, vec![Arg::Shared(pl_index(pl(n), other))], E_EXEC_TYPING, "index into"),
        (read, vec![Arg::Mut(pl(n))], E_LOANS, "parameter mode"),
        (read, vec![], E_EXEC_TYPING, "takes 1 executable"),
        (FnId(99), vec![], E_STRUCTURE, "callee fn #99"),
    ] {
        let changed = edit_body(&original, caller, |body| body[0] = call(None, target, args));
        rejects(&changed, code, message);
    }
}

#[test]
fn executable_operators_check_the_operand_even_with_a_matching_destination() {
    let mut builder = ProgramBuilder::new("operators");
    let mut f = FnBuilder::new("main", "caller", U8);
    let x = f.param("x", U8, ParamMode::Value);
    let ghost = f.param("proof", U8, ParamMode::Ghost);
    let uninit = f.local("later", U8);
    let result = f.temp(U8);
    let id = builder.add_fn(f.finish(vec![let_(result, use_(copy(x))), ret(copy(result))]));
    let original = builder.finish();
    validate_partial(&original).unwrap();
    for (rv, code, message) in [
        (use_(mov(x)), E_EXEC_TYPING, "whose type is Copy"),
        (use_(copy(ghost)), E_GHOST, "ghost local"),
        (use_(copy(uninit)), E_INIT, "not definitely initialized"),
        (use_(copy(LocalId(99))), E_STRUCTURE, "operand local #99"),
        (use_(Operand::Const(ConstVal::Int { value: "256".into(), ty: IntTy::U8 })), E_EXEC_TYPING, "out of range"),
        // [0.2] A byte string is a `[u8; N]` value (ch. 03 §6.2).
        (use_(cbytes(b"x")), E_EXEC_TYPING, "has type `[u8; 1]`"),
        (Rvalue::Coerce(copy(x)), E_EXEC_TYPING, "same type"),
        (Rvalue::Coerce(cbool(true)), E_EXEC_TYPING, "changes the base"),
        (Rvalue::Coerce(cunit()), E_EXEC_TYPING, "changes the base type"),
        (un(UnOp::Neg, copy(x)), E_EXEC_TYPING, "signed machine integer"),
        (un(UnOp::BitNot, cbool(true)), E_EXEC_TYPING, "non-integer"),
        (bin(BinOp::Add, cbool(true), cbool(false)), E_EXEC_TYPING, "arithmetic on"),
        (bin(BinOp::Shl, cbool(true), cint(1, IntTy::U32)), E_EXEC_TYPING, "shift of"),
        (bin(BinOp::Lt, cbool(true), cbool(false)), E_EXEC_TYPING, "ordered comparison"),
        (cast(cbool(true), IntTy::U8), E_EXEC_TYPING, "cast of"),
        (Rvalue::Load(pl_field(x, &[0])), E_EXEC_TYPING, "field 0"),
        (Rvalue::Load(pl(LocalId(99))), E_STRUCTURE, "place root #99"),
        (Rvalue::Load(pl(ghost)), E_GHOST, "place root"),
        (Rvalue::Load(pl(uninit)), E_INIT, "not definitely initialized"),
        (Rvalue::Load(pl_index(pl(x), x)), E_EXEC_TYPING, "index into"),
    ] {
        let changed = edit_body(&original, id, |body| body[0] = let_(result, rv));
        rejects(&changed, code, message);
    }
}

#[test]
fn checked_indices_are_specific_to_the_array_and_cannot_be_reassigned() {
    let mut builder = ProgramBuilder::new("indices");
    let mut f = FnBuilder::new("main", "read", U8);
    let usize_ty = Ty::Int(IntTy::Usize);
    let slice = Ty::Slice(Box::new(U8));
    let a = f.param("a", slice.clone(), ParamMode::Ref);
    let b = f.param("b", slice, ParamMode::Ref);
    let raw = f.param("i", usize_ty.clone(), ParamMode::Value);
    let byte = f.param("byte", U8, ParamMode::Value);
    let proof = f.param("proof", usize_ty.clone(), ParamMode::Ghost);
    let later = f.local("later", usize_ty.clone());
    let checked = f.temp(usize_ty);
    let result = f.temp(U8);
    let load = |array, index| let_(result, Rvalue::Load(pl_index(pl(array), index)));
    let check = bounds_check(checked, copy(raw), pl(a));
    let id = builder.add_fn(f.finish(vec![check.clone(), load(a, checked), ret(copy(result))]));
    let original = builder.finish();
    validate_partial(&original).unwrap();
    for (at, statement, code, message) in [
        (1, load(b, checked), E_BOUNDS, "not a checked index"),
        (1, load(a, raw), E_BOUNDS, "not a checked index"),
        (1, load(a, byte), E_EXEC_TYPING, "not a usize"),
        (1, load(a, proof), E_GHOST, "ghost local"),
        (1, load(a, later), E_INIT, "not definitely initialized"),
        (1, load(a, LocalId(99)), E_STRUCTURE, "index local #99"),
        (1, let_(checked, use_(copy(raw))), E_BOUNDS, "BoundsCheck"),
        (0, bounds_check(checked, copy(raw), pl(byte)), E_BOUNDS, "not an array, slice or Vec"),
        (0, bounds_check(later, copy(raw), pl(a)), E_BOUNDS, "immutable temporary"),
        // [0.2] Element places are measurable and projectable; the index must be checked.
        (0, bounds_check(checked, copy(raw), pl_index(pl(a), raw)), E_BOUNDS, "not a checked index"),
        (1, let_(result, Rvalue::Load(pl_index(pl_index(pl(a), checked), raw))), E_EXEC_TYPING, "index into"),
        (1, assign(pl_index(pl(a), checked), copy(byte)), E_WRITES, "not writable"),
    ] {
        let changed = edit_body(&original, id, |body| body[at] = statement);
        rejects(&changed, code, message);
    }
}

#[test]
fn program_identity_requires_a_real_entry_intrinsics_and_source_references() {
    let mut builder = ProgramBuilder::new("identity");
    let file = builder.add_file("src/main.mkt");
    let id = builder.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    builder.set_entry(id);
    let mut original = builder.finish();
    original.fns[id.index()].span = Span::new(file, 0, 10);
    validate(&original).unwrap();
    let mut partial = original.clone();
    partial.entry = None;
    validate_partial(&partial).unwrap();
    assert!(validate(&partial)
        .unwrap_err()
        .iter()
        .any(|d| d.code == E_STRUCTURE && d.message.contains("no entry point")));
    for (entry, message) in [(FnId(99), "does not exist"), (FnId(0), "must be `main::main`")] {
        let mut changed = original.clone();
        changed.entry = Some(entry);
        assert!(validate(&changed).unwrap_err().iter().any(|d| d.code == E_STRUCTURE && d.message.contains(message)));
    }
    let mut changed = original.clone();
    changed.fns[id.index()].span.file = makoto_base::FileId(99);
    rejects(&changed, E_STRUCTURE, "does not lie in a file");
    changed = original.clone();
    changed.fns[id.index()].name.module.clear();
    rejects(&changed, E_STRUCTURE, "empty module");
    changed = original.clone();
    changed.fns[0].name.name = "renamed".into();
    rejects(&changed, E_INTRINSIC, "not the exact record");
    changed = original;
    changed.fns.clear();
    rejects(&changed, E_INTRINSIC, "must be the record");
}

#[test]
fn initialization_and_ghost_checks_follow_the_actual_statement_sequence() {
    let mut builder = ProgramBuilder::new("scope");
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let x = f.param("x", Ty::Bool, ParamMode::Value);
    let proof = f.param("proof", Ty::Bool, ParamMode::Ghost);
    let local = f.local("local", Ty::Bool);
    let saved = f.ghost_local("saved", Ty::Bool);
    let store = |dst| ghost(GhostKind::Let { dst, value: s_bool(true) });
    let save = store(saved);
    let id = builder.add_fn(f.finish(vec![
        let_(local, use_(copy(x))),
        save.clone(),
        assert_(s_local(saved, Ty::Bool)),
        ret_unit(),
    ]));
    let original = builder.finish();
    validate_partial(&original).unwrap();
    for (stmt, code, message) in [
        (let_(local, use_(copy(x))), E_INIT, "already definitely initialized"),
        (let_(x, use_(copy(local))), E_INIT, "destination of an initialization"),
        (let_(proof, use_(copy(x))), E_GHOST, "ghost local"),
        (let_(LocalId(99), use_(copy(x))), E_STRUCTURE, "does not exist"),
        (assign(pl(saved), cbool(true)), E_GHOST, "assigned by an executable statement"),
        (store(x), E_GHOST, "assigns executable local"),
        (store(proof), E_INIT, "assigns parameter"),
        (store(LocalId(99)), E_STRUCTURE, "ghost let destination"),
        (save, E_INIT, "already initialized"),
        (assert_(s_eq(s_local(x, U8), s_mint(1, IntTy::U8))), E_SPEC_TYPING, "differs from the local"),
        (assert_(s_old(s_local(local, Ty::Bool))), E_SPEC_CONTEXT, "only parameters"),
        (ghost(GhostKind::LemmaCall { lemma: LemmaId(99), args: vec![] }), E_STRUCTURE, "lemma #99"),
        (
            ghost(GhostKind::Assert { prop: s_bool(true), hint: Hint::Unfold(vec![SpecFnId(99)]) }),
            E_STRUCTURE,
            "unfolds spec function",
        ),
        (ret_unit(), E_EXITS, "statement follows"),
        (ret(copy(local)), E_EXITS, "returns ()"),
    ] {
        let changed = edit_body(&original, id, |body| body[2] = stmt);
        rejects(&changed, code, message);
    }
}

#[test]
fn mutable_loan_conflicts_reach_nested_sequence_elements_unless_snapshotted() {
    let mut builder = ProgramBuilder::new("snapshots");
    let mut sink = FnBuilder::new("main", "consume", Ty::Unit);
    sink.param("x", U8, ParamMode::RefMut);
    sink.param("property", Ty::Bool, ParamMode::Ghost);
    let sink = builder.add_fn(sink.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "check", Ty::Unit);
    let x = f.param("x", U8, ParamMode::RefMut);
    let binder = f.binder("xs", Ty::Seq(Box::new(U8)));
    let predicate = |value: Spec| {
        let optional = s_some(s_if(s_bool(true), value, s_min(IntTy::U8)));
        let seq = s_match(
            optional,
            vec![(SpecPattern::Some(None), s_seq(U8, vec![s_mint(1, IntTy::U8)])), (SpecPattern::None, s_empty(U8))],
        );
        s_let(binder.clone(), seq, s_eq(s_len(s_bound(&binder)), s_int(1)))
    };
    let statement = |value| call_ghost(None, sink, vec![Arg::Mut(pl(x))], vec![predicate(value)]);
    let id = builder.add_fn(f.finish(vec![statement(s_old(s_local(x, U8))), ret_unit()]));
    let good = builder.finish();
    validate_partial(&good).unwrap();
    let changed = edit_body(&good, id, |body| body[0] = statement(s_local(x, U8)));
    rejects(&changed, E_LOANS, "is lent `&mut` or moved");
}

#[test]
fn loop_head_that_returns_on_every_path_has_no_continuation() {
    let mut builder = ProgramBuilder::new("head");
    let f = FnBuilder::new("main", "choose", U8);
    let finish = || ret(cint(7, IntTy::U8));
    let id = builder.add_fn(f.finish(vec![while_exiting_head(vec![finish()], vec![s_bool(true)], vec![s_int(1)])]));
    let original = builder.finish();
    validate_partial(&original).unwrap();
    for (stmt, code, message) in [
        (while_(vec![finish()], cbool(true), vec![], vec![s_int(1)], vec![]), E_LOOPS, "head never completes"),
        (while_(vec![finish()], cbool(false), vec![], vec![s_int(1)], vec![finish()]), E_LOOPS, "body must be empty"),
        (while_exiting_head(vec![finish()], vec![], vec![]), E_LOOPS, "without `decreases`"),
        (while_exiting_head(vec![finish()], vec![], vec![s_bool(true)]), E_SPEC_TYPING, "not an int"),
        (ret_unit(), E_EXITS, "without a value"),
    ] {
        rejects(&edit_body(&original, id, |body| body[0] = stmt), code, message);
    }
}

#[test]
fn call_results_require_fresh_temporaries_with_a_unique_initializer() {
    let mut builder = ProgramBuilder::new("destinations");
    let mut read = FnBuilder::new("main", "read", U8);
    let n = read.param("n", U8, ParamMode::Ref);
    let read = builder.add_fn(read.finish(vec![ret(copy(n))]));
    let mut f = FnBuilder::new("main", "caller", U8);
    let x = f.param("x", U8, ParamMode::Value);
    let tmp = f.temp(U8);
    let ordinary = f.local("ordinary", U8);
    let invoke = |dst| call(dst, read, vec![Arg::Shared(pl(x))]);
    let id = builder.add_fn(f.finish(vec![invoke(Some(tmp)), ret(copy(tmp))]));
    let original = builder.finish();
    validate_partial(&original).unwrap();
    for (stmt, code, message) in [
        (invoke(Some(ordinary)), E_LOCALS, "fresh immutable temporary"),
        (invoke(Some(x)), E_LOANS, "root of an argument"),
        (invoke(None), E_EXEC_TYPING, "call has no destination"),
    ] {
        rejects(&edit_body(&original, id, |body| body[0] = stmt), code, message);
    }
    let mut repeated = original.clone();
    let body = repeated.fns[id.index()].body.as_mut().unwrap();
    body.insert(0, let_(tmp, use_(copy(x))));
    number_sites(body);
    rejects(&repeated, E_LOCALS, "initialized by another statement");
    let mut mutable = original;
    mutable.fns[id.index()].locals[tmp.index()].mutable = true;
    rejects(&mutable, E_LOCALS, "temporary");
}
