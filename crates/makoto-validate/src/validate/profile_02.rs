//! This validator implements the 0.1 profile. It refuses every construct that the 0.2
//! profile adds to Core (`kotowari/03-core.md` §6.1), so no consumer of validated Core
//! (interpreter, Ukehi, back end) is ever handed one. Each case below changes one node of a
//! valid 0.1 program and expects the refusal that names the construct.
use super::*;

const NOT_01: &str = "not supported in 0.1";

struct Base {
    program: Program,
    f: FnId,
    callee: FnId,
    byte: LocalId,
    option: LocalId,
    kind: TypeId,
    record: TypeId,
}

/// `fn callee(x: u8)` and `fn f()` with a byte, an `Option<u8>` and an enum local.
fn base() -> Base {
    let mut builder = ProgramBuilder::new("profile");
    let record = builder.add_struct("main", "Pair", &[("left", U8), ("right", U8)], true);
    let kind = builder.add_enum("main", "Kind", &["A", "B"]);
    let mut c = FnBuilder::new("main", "callee", Ty::Unit);
    c.param("x", U8, ParamMode::Value);
    let callee = builder.add_fn(c.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let byte = f.temp(U8);
    let option = f.temp(Ty::Option(Box::new(U8)));
    let tag = f.temp(Ty::Enum(kind));
    let function = builder.add_fn(f.finish(vec![
        let_(byte, use_(cint(1, IntTy::U8))),
        let_(option, Rvalue::Some(copy(byte))),
        let_(tag, Rvalue::Variant { ty: kind, index: 0, fields: Vec::new() }),
        call(None, callee, vec![Arg::Value(copy(byte))]),
        ret_unit(),
    ]));
    let program = builder.finish();
    validate_partial(&program).unwrap();
    Base { program, f: function, callee, byte, option, kind, record }
}

/// The base program with the body of `f` edited and its sites renumbered.
fn with_body(b: &Base, edit: impl FnOnce(&mut Block)) -> Program {
    let mut p = b.program.clone();
    let body = p.fns[b.f.index()].body.as_mut().unwrap();
    edit(body);
    number_sites(body);
    p
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(0), span: Span::DUMMY }
}

#[test]
fn types_of_the_0_2_profile_are_refused() {
    let b = base();
    let boxed = |t: Ty| Box::new(t);
    for ty in [
        Ty::Int(IntTy::U128),
        Ty::Int(IntTy::I128),
        Ty::Box(boxed(U8)),
        Ty::Vec(boxed(U8)),
        Ty::Shared(boxed(U8)),
        Ty::Mutex(boxed(U8)),
        Ty::Atomic(boxed(U8)),
        Ty::Task(boxed(Ty::Unit)),
        Ty::MathMap(boxed(Ty::MathInt), boxed(Ty::Bool)),
        Ty::MathSet(boxed(Ty::MathInt)),
        // Nested occurrences are found as well.
        Ty::Option(boxed(Ty::Vec(boxed(U8)))),
        Ty::Array(boxed(Ty::Int(IntTy::U128)), 2),
    ] {
        // As the type of a local, of a struct field and of a function result.
        let mut local = b.program.clone();
        local.fns[b.f.index()].locals[b.byte.index()].ty = ty.clone();
        rejects(&local, E_TYPE_FORMATION, NOT_01);
        let mut field = b.program.clone();
        let TypeDef::Struct(s) = &mut field.types[b.record.index()] else { unreachable!() };
        s.fields[0].ty = ty.clone();
        rejects(&field, E_TYPE_FORMATION, NOT_01);
        let mut result = b.program.clone();
        result.fns[b.callee.index()].ret = ty.clone();
        rejects(&result, E_TYPE_FORMATION, NOT_01);
    }
}

#[test]
fn type_definitions_of_the_0_2_profile_are_refused() {
    let b = base();
    let edit_struct = |edit: &dyn Fn(&mut StructDef)| {
        let mut p = b.program.clone();
        let TypeDef::Struct(s) = &mut p.types[b.record.index()] else { unreachable!() };
        edit(s);
        p
    };
    rejects(&edit_struct(&|s| s.linear = true), E_TYPE_FORMATION, NOT_01);
    for origin in [TypeOrigin::Tuple, TypeOrigin::Closure, TypeOrigin::FnType, TypeOrigin::Instance] {
        rejects(&edit_struct(&|s| s.origin = Some(origin)), E_TYPE_FORMATION, NOT_01);
    }
    let edit_enum = |edit: &dyn Fn(&mut EnumDef)| {
        let mut p = b.program.clone();
        let TypeDef::Enum(e) = &mut p.types[b.kind.index()] else { unreachable!() };
        edit(e);
        p
    };
    rejects(&edit_enum(&|e| e.payloads = vec![vec![], vec![U8]]), E_TYPE_FORMATION, NOT_01);
    rejects(&edit_enum(&|e| e.origin = Some(TypeOrigin::FnType)), E_TYPE_FORMATION, NOT_01);
}

#[test]
fn function_attributes_of_the_0_2_profile_are_refused() {
    let b = base();
    let edit = |edit: &dyn Fn(&mut Func)| {
        let mut p = b.program.clone();
        edit(&mut p.fns[b.f.index()]);
        p
    };
    rejects(&edit(&|f| f.partial = true), E_PARTIAL, NOT_01);
    for e in Effect::ALL.into_iter().filter(|e| e.is_02()) {
        rejects(&edit(&|f| f.effects = vec![e]), E_EFFECTS, NOT_01);
    }
    let clause = || Clause { prop: s_bool(true), origin: ClauseOrigin::Intrinsic, span: Span::DUMMY };
    rejects(&edit(&|f| f.requires.push(clause())), E_INTRINSIC_SCHEMA, NOT_01);
    rejects(&edit(&|f| f.ensures.push(clause())), E_INTRINSIC_SCHEMA, NOT_01);
}

#[test]
fn intrinsic_records_of_the_0_2_profile_are_refused() {
    let b = base();
    let mut intrinsics = vec![Intrinsic::PrintBytes, Intrinsic::EprintBytes];
    intrinsics.extend(HeapOp::ALL.iter().map(|op| Intrinsic::Heap(*op)));
    intrinsics.extend(SyncOp::ALL.iter().map(|op| Intrinsic::Sync(*op)));
    intrinsics.extend(HostOp::ALL.iter().filter(|op| op.is_02()).map(|op| Intrinsic::Host(*op)));
    assert_eq!(intrinsics.len(), 2 + 17 + 18 + 12);
    for i in intrinsics {
        // The shape of the record does not matter: the intrinsic itself is refused.
        let mut record = intrinsic_func(Intrinsic::Println);
        record.name = QName::new(INTRINSIC_MODULE, intrinsic_name(i));
        record.intrinsic = Some(i);
        let mut p = b.program.clone();
        p.fns.push(record);
        rejects(&p, E_INTRINSIC_SCHEMA, NOT_01);
    }
    // The 0.2 host operations are not names of the 0.1 profile.
    assert_eq!(HostOp::named("os_recv"), None);
    assert_eq!(HostOp::named_02("os_recv"), Some(HostOp::Recv));
    assert_eq!(HostOp::named("os_read"), Some(HostOp::Read));
}

#[test]
fn statements_of_the_0_2_profile_are_refused() {
    let b = base();
    let usize0 = || cint(0, IntTy::Usize);
    for (kind, code) in [
        (StmtKind::Break { depth: 0 }, E_LOOP_DEPTH),
        (StmtKind::Continue { depth: 0 }, E_LOOP_DEPTH),
        (StmtKind::VariantCheck { place: pl(b.option), variant: 1 }, E_VARIANT_PROVENANCE),
        (
            StmtKind::RangeCheck { place: pl(b.option), lo: usize0(), hi: usize0(), lo_dst: b.byte, hi_dst: b.byte },
            E_RANGE_PROVENANCE,
        ),
        (StmtKind::Drop { place: pl(b.option) }, E_DROPS),
        (StmtKind::Spawn { dst: b.option, callee: b.callee, args: vec![copy(b.byte)] }, E_TASKS),
        (StmtKind::WithLock { dst: None, mutex: pl(b.option), callee: b.callee, args: Vec::new() }, E_TASKS),
    ] {
        assert!(kind.is_02());
        let name = kind.kind_name();
        let p = with_body(&b, |body| body.insert(4, stmt(kind)));
        rejects(&p, code, NOT_01);
        rejects(&p, code, name);
    }
}

#[test]
fn rvalues_patterns_projections_and_arguments_of_the_0_2_profile_are_refused() {
    let b = base();
    let let_byte = |rv: Rvalue| with_body(&b, |body| body[0] = let_(b.byte, rv));
    rejects(&let_byte(Rvalue::Tag(pl(b.option))), E_VARIANT_PROVENANCE, NOT_01);
    rejects(&let_byte(Rvalue::Unbox(mov(b.option))), E_EXEC_TYPING, NOT_01);
    rejects(
        &let_byte(Rvalue::Variant { ty: b.kind, index: 1, fields: vec![cint(1, IntTy::U8)] }),
        E_EXEC_TYPING,
        NOT_01,
    );
    rejects(&let_byte(cast(cint(1, IntTy::U8), IntTy::U128)), E_TYPE_FORMATION, NOT_01);
    rejects(&let_byte(use_(cint(1, IntTy::I128))), E_TYPE_FORMATION, NOT_01);
    // A 128-bit constant beyond `i128` is refused, not a panic.
    let huge = Operand::Const(ConstVal::Int { value: u128::MAX.to_string(), ty: IntTy::U128 });
    rejects(&let_byte(use_(huge)), E_TYPE_FORMATION, NOT_01);

    for (proj, code) in [
        (Proj::Deref, E_EXEC_TYPING),
        (Proj::Variant(1), E_VARIANT_PROVENANCE),
        (Proj::Range(b.byte, b.byte), E_RANGE_PROVENANCE),
    ] {
        assert!(proj.is_02());
        let place = Place { local: b.option, proj: vec![proj] };
        rejects(&let_byte(Rvalue::Load(place)), code, NOT_01);
    }

    let bind = Pattern::Bind { variant: 1, binds: vec![None] };
    let p = with_body(&b, |body| {
        body.insert(4, switch(copy(b.option), vec![(bind, Vec::new()), (Pattern::Wildcard, Vec::new())]))
    });
    rejects(&p, E_PATTERNS, NOT_01);

    let p = with_body(&b, |body| body[3] = call(None, b.callee, vec![Arg::Const(0)]));
    rejects(&p, E_LOANS, NOT_01);
}

#[test]
fn specification_terms_of_the_0_2_profile_are_refused() {
    let b = base();
    let node = |kind: SpecKind, ty: Ty| Spec::new(kind, ty, Span::DUMMY);
    let int = || Box::new(s_int(1));
    let with_spec_fn = |body: Spec| {
        let mut p = b.program.clone();
        let f = SpecFnBuilder::new("main", "value", body.ty.clone());
        p.spec_fns.push(f.finish(None, body));
        p
    };
    validate_partial(&with_spec_fn(s_int(1))).unwrap();
    for kind in [
        SpecKind::MapEmpty,
        SpecKind::MapInsert(int(), int(), int()),
        SpecKind::MapRemove(int(), int()),
        SpecKind::MapGet(int(), int()),
        SpecKind::MapDom(int()),
        SpecKind::SetEmpty,
        SpecKind::SetInsert(int(), int()),
        SpecKind::SetRemove(int(), int()),
        SpecKind::SetContains(int(), int()),
        SpecKind::SetLen(int()),
        SpecKind::Tag(int()),
        SpecKind::Capacity(int()),
        SpecKind::Variant(b.kind, 1, vec![s_int(1)]),
    ] {
        assert!(kind.is_02());
        rejects(&with_spec_fn(node(kind, Ty::MathInt)), E_SPEC_TYPING, NOT_01);
    }
    // A 128-bit bound is a term of a 128-bit type.
    for (kind, t) in [(SpecKind::IntMin(IntTy::U128), IntTy::U128), (SpecKind::IntMax(IntTy::I128), IntTy::I128)] {
        rejects(&with_spec_fn(node(kind, Ty::Int(t))), E_TYPE_FORMATION, NOT_01);
    }
    let bind = SpecPattern::Bind { variant: 1, binders: vec![None] };
    let matched = s_match(s_some(s_mint(1, IntTy::U8)), vec![(bind, s_int(1)), (SpecPattern::Wildcard, s_int(0))]);
    rejects(&with_spec_fn(matched), E_PATTERNS, NOT_01);
}
