//! Serde round trip of every node that the 0.2 profile adds to Core (`kotowari/03-core.md`
//! §6.1, plan §1.1), and the skip-if-default rule: a new field at its default is omitted
//! from canonical Core, and decoding accepts both the omitted and the explicit form.

use makoto_base::{canon::to_canonical, Span};
use makoto_core::*;
use serde::{de::DeserializeOwned, Serialize};
use std::fmt::Debug;

/// Encode canonically, decode, compare, and re-encode to the same bytes. Returns the text.
fn rt<T: Serialize + DeserializeOwned + PartialEq + Debug>(v: &T) -> String {
    let text = to_canonical(&serde_json::to_value(v).unwrap()).unwrap();
    let back: T = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
    assert_eq!(&back, v, "{text}");
    assert_eq!(to_canonical(&serde_json::to_value(&back).unwrap()).unwrap(), text);
    text
}

fn decode<T: DeserializeOwned>(text: &str) -> T {
    serde_json::from_str(text).unwrap_or_else(|e| panic!("{text}: {e}"))
}

fn b(t: Ty) -> Box<Ty> {
    Box::new(t)
}

fn u8t() -> Ty {
    Ty::Int(IntTy::U8)
}

fn place(l: u32) -> Place {
    Place::local(LocalId(l))
}

fn int(v: i64) -> Spec {
    Spec { kind: SpecKind::Int(v.to_string()), ty: Ty::MathInt, span: Span::DUMMY }
}

fn bx(s: Spec) -> Box<Spec> {
    Box::new(s)
}

fn binder(id: u32) -> Binder {
    Binder { id: BoundId(id), name: "x".into(), ty: u8t(), range: None }
}

#[test]
fn types() {
    assert_eq!(rt(&IntTy::U128), "\"U128\"");
    assert_eq!(rt(&IntTy::I128), "\"I128\"");
    let cases = [
        (Ty::Box(b(u8t())), r#"{"Box":{"Int":"U8"}}"#),
        (Ty::Vec(b(u8t())), r#"{"Vec":{"Int":"U8"}}"#),
        (Ty::Shared(b(u8t())), r#"{"Shared":{"Int":"U8"}}"#),
        (Ty::Mutex(b(u8t())), r#"{"Mutex":{"Int":"U8"}}"#),
        (Ty::Atomic(b(Ty::Int(IntTy::U64))), r#"{"Atomic":{"Int":"U64"}}"#),
        (Ty::Task(b(Ty::Unit)), r#"{"Task":"Unit"}"#),
        (Ty::MathMap(b(Ty::MathInt), b(Ty::Bool)), r#"{"MathMap":["MathInt","Bool"]}"#),
        (Ty::MathSet(b(Ty::MathNat)), r#"{"MathSet":"MathNat"}"#),
        (Ty::Int(IntTy::I128), r#"{"Int":"I128"}"#),
    ];
    for (t, text) in cases {
        assert_eq!(rt(&t), text);
    }
}

#[test]
fn type_definitions_skip_their_defaults() {
    let plain = StructDef {
        name: QName::new("main", "P"),
        fields: vec![FieldDef { name: "a".into(), ty: u8t() }],
        copy: true,
        linear: false,
        origin: None,
        span: Span::DUMMY,
    };
    let text = rt(&plain);
    assert!(!text.contains("linear") && !text.contains("origin"), "{text}");
    for origin in [TypeOrigin::Tuple, TypeOrigin::Closure, TypeOrigin::FnType, TypeOrigin::Instance] {
        let s = StructDef { linear: true, origin: Some(origin), ..plain.clone() };
        let text = rt(&s);
        assert!(text.contains("\"linear\":true"), "{text}");
        assert!(text.contains(&format!("\"origin\":\"{origin:?}\"")), "{text}");
    }
    // A default that is written out decodes like an absent one.
    let explicit: StructDef = decode(&text.replace("\"copy\":true", "\"copy\":true,\"linear\":false,\"origin\":null"));
    assert_eq!(explicit, plain);

    let unit = EnumDef {
        name: QName::new("main", "E"),
        variants: vec!["A".into(), "B".into()],
        payloads: vec![],
        origin: None,
        span: Span::DUMMY,
    };
    let text = rt(&unit);
    assert!(!text.contains("payloads") && !text.contains("origin"), "{text}");
    assert!(!unit.has_payloads());
    assert_eq!(unit.payload(1), &[] as &[Ty]);
    // Every list empty is the default as well, and re-encodes without the key.
    let all_empty = EnumDef { payloads: vec![vec![], vec![]], ..unit.clone() };
    let text2 = to_canonical(&serde_json::to_value(&all_empty).unwrap()).unwrap();
    assert_eq!(text2, text);
    let payload = EnumDef {
        payloads: vec![vec![], vec![u8t(), Ty::Bool]],
        origin: Some(TypeOrigin::FnType),
        ..unit.clone()
    };
    let text = rt(&payload);
    assert!(text.contains(r#""payloads":[[],[{"Int":"U8"},"Bool"]]"#), "{text}");
    assert!(payload.has_payloads());
    assert_eq!(payload.payload(1), &[u8t(), Ty::Bool]);
}

fn func(partial: bool, intrinsic: Option<Intrinsic>) -> Func {
    Func {
        name: QName::new("@builtin", "f"),
        public: true,
        test: false,
        inline_always: false,
        clear_registers: false,
        contract_cases: Vec::new(),
        params: vec![],
        ret: Ty::Unit,
        locals: vec![],
        requires: vec![],
        ensures: vec![],
        decreases: vec![],
        effects: Effect::ALL.to_vec(),
        body: None,
        intrinsic,
        trait_contract: None,
        partial,
        span: Span::DUMMY,
    }
}

#[test]
fn functions_effects_and_intrinsics() {
    let text = rt(&func(false, None));
    assert!(!text.contains("partial"), "{text}");
    assert!(text.contains(r#""effects":["Io","Alloc","Fs","Net","Time","Rand","Env","Thread"]"#), "{text}");
    assert!(rt(&func(true, None)).contains("\"partial\":true"));
    let mut intrinsics = vec![Intrinsic::PrintBytes, Intrinsic::EprintBytes];
    intrinsics.extend(HeapOp::ALL.iter().map(|op| Intrinsic::Heap(*op)));
    intrinsics.extend(SyncOp::ALL.iter().map(|op| Intrinsic::Sync(*op)));
    intrinsics.extend(HostOp::ALL.iter().filter(|op| op.is_02()).map(|op| Intrinsic::Host(*op)));
    for i in intrinsics {
        assert!(i.is_02());
        rt(&func(false, Some(i)));
    }
    assert_eq!(rt(&Intrinsic::Heap(HeapOp::VecTryReserve)), r#"{"Heap":"VecTryReserve"}"#);
    assert_eq!(rt(&Intrinsic::Sync(SyncOp::TaskJoin)), r#"{"Sync":"TaskJoin"}"#);
    assert_eq!(rt(&Intrinsic::Host(HostOp::Recv)), r#"{"Host":"Recv"}"#);
    assert_eq!(rt(&ClauseOrigin::Intrinsic), "\"Intrinsic\"");
}

#[test]
fn effect_order() {
    let names: Vec<&str> = Effect::ALL.iter().map(|e| e.name()).collect();
    assert_eq!(names, ["io", "alloc", "fs", "net", "time", "rand", "env", "thread"]);
    for e in Effect::ALL {
        assert_eq!(Effect::from_name(e.name()), Some(e));
        assert_eq!(e.is_02(), e != Effect::Io);
    }
    assert_eq!(Effect::from_name("ffi"), None);
    let mut v = vec![Effect::Thread, Effect::Io, Effect::Net, Effect::Io];
    assert!(!Effect::is_canonical(&v));
    Effect::normalize(&mut v);
    assert_eq!(v, [Effect::Io, Effect::Net, Effect::Thread]);
    assert!(Effect::is_canonical(&v));
    assert_eq!(Effect::union(&[Effect::Time], &v), [Effect::Io, Effect::Net, Effect::Time, Effect::Thread]);
    assert!(Effect::subset(&[Effect::Net], &v) && !Effect::subset(&[Effect::Fs], &v));
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(3), span: Span::DUMMY }
}

#[test]
fn statements() {
    let cases = [
        (StmtKind::Break { depth: 1 }, r#"{"Break":{"depth":1}}"#),
        (StmtKind::Continue { depth: 0 }, r#"{"Continue":{"depth":0}}"#),
        (
            StmtKind::VariantCheck { place: place(2), variant: 1 },
            r#"{"VariantCheck":{"place":{"local":2,"proj":[]},"variant":1}}"#,
        ),
        (
            StmtKind::RangeCheck {
                place: place(0),
                lo: Operand::Copy(LocalId(1)),
                hi: Operand::Copy(LocalId(2)),
                lo_dst: LocalId(3),
                hi_dst: LocalId(4),
            },
            r#"{"RangeCheck":{"hi":{"Copy":2},"hi_dst":4,"lo":{"Copy":1},"lo_dst":3,"place":{"local":0,"proj":[]}}}"#,
        ),
        (StmtKind::Drop { place: place(5) }, r#"{"Drop":{"place":{"local":5,"proj":[]}}}"#),
        (
            StmtKind::Spawn { dst: LocalId(1), callee: FnId(7), args: vec![Operand::Move(LocalId(0))] },
            r#"{"Spawn":{"args":[{"Move":0}],"callee":7,"dst":1}}"#,
        ),
        (
            StmtKind::WithLock { dst: None, mutex: place(0), callee: FnId(2), args: vec![Arg::Const(0)] },
            r#"{"WithLock":{"args":[{"Const":0}],"callee":2,"dst":null,"mutex":{"local":0,"proj":[]}}}"#,
        ),
        (
            StmtKind::WithLock { dst: Some(LocalId(4)), mutex: place(0), callee: FnId(2), args: vec![] },
            r#"{"WithLock":{"args":[],"callee":2,"dst":4,"mutex":{"local":0,"proj":[]}}}"#,
        ),
    ];
    for (k, text) in cases {
        assert!(k.is_02(), "{k:?}");
        assert_eq!(rt(&k), text);
        rt(&stmt(k));
    }
}

#[test]
fn rvalues_patterns_places_and_arguments() {
    let unit = Rvalue::Variant { ty: TypeId(1), index: 0, fields: vec![] };
    assert_eq!(rt(&unit), r#"{"Variant":{"index":0,"ty":1}}"#);
    assert!(!unit.is_02());
    let explicit: Rvalue = decode(r#"{"Variant":{"fields":[],"index":0,"ty":1}}"#);
    assert_eq!(explicit, unit);
    let payload = Rvalue::Variant { ty: TypeId(1), index: 1, fields: vec![Operand::Copy(LocalId(2))] };
    assert_eq!(rt(&payload), r#"{"Variant":{"fields":[{"Copy":2}],"index":1,"ty":1}}"#);
    assert!(payload.is_02());
    assert_eq!(rt(&Rvalue::Tag(place(1))), r#"{"Tag":{"local":1,"proj":[]}}"#);
    assert_eq!(rt(&Rvalue::Unbox(Operand::Move(LocalId(0)))), r#"{"Unbox":{"Move":0}}"#);

    let bind = Pattern::Bind { variant: 1, binds: vec![Some(LocalId(3)), None] };
    assert_eq!(rt(&bind), r#"{"Bind":{"binds":[3,null],"variant":1}}"#);

    let projections = Place { local: LocalId(0), proj: vec![Proj::Deref, Proj::Variant(2), Proj::Field(0), Proj::Range(LocalId(1), LocalId(2))] };
    assert_eq!(rt(&projections), r#"{"local":0,"proj":["Deref",{"Variant":2},{"Field":0},{"Range":[1,2]}]}"#);
    for pr in &projections.proj {
        assert_eq!(pr.is_02(), !matches!(pr, Proj::Field(_)));
    }
    assert_eq!(rt(&Arg::Const(4)), r#"{"Const":4}"#);
    assert_eq!(rt(&ConstVal::Bytes(vec![1, 2, 255])), r#"{"Bytes":[1,2,255]}"#);
}

#[test]
fn wide_integer_constants() {
    use num_bigint::BigInt;
    let max = BigInt::from(u128::MAX);
    let c = ConstVal::int_big(&max, IntTy::U128);
    assert_eq!(rt(&c), r#"{"Int":{"ty":"U128","value":"340282366920938463463374607431768211455"}}"#);
    // `2^128 − 1` is not an `i128`: only the exact accessor sees it.
    assert_eq!(c.as_int(), None);
    assert_eq!(c.as_int_big(), Some((max, IntTy::U128)));
    let small = ConstVal::int(-5, IntTy::I128);
    assert_eq!(rt(&small), r#"{"Int":{"ty":"I128","value":"-5"}}"#);
    assert_eq!(small.as_int(), Some((-5, IntTy::I128)));
    assert_eq!(small.as_int_big(), Some((BigInt::from(-5), IntTy::I128)));
    assert_eq!(ConstVal::Bool(true).as_int_big(), None);
    // The 0.1 constructor and the exact one agree on the 0.1 types.
    assert_eq!(ConstVal::int_big(&BigInt::from(255), IntTy::U8), ConstVal::int(255, IntTy::U8));
}

#[test]
fn specification_terms() {
    let s = |kind: SpecKind| Spec { kind, ty: Ty::Bool, span: Span::DUMMY };
    let m = || bx(s(SpecKind::MapEmpty));
    let set = || bx(s(SpecKind::SetEmpty));
    let cases = [
        SpecKind::MapEmpty,
        SpecKind::MapInsert(m(), bx(int(1)), bx(int(2))),
        SpecKind::MapRemove(m(), bx(int(1))),
        SpecKind::MapGet(m(), bx(int(1))),
        SpecKind::MapDom(m()),
        SpecKind::SetEmpty,
        SpecKind::SetInsert(set(), bx(int(1))),
        SpecKind::SetRemove(set(), bx(int(1))),
        SpecKind::SetContains(set(), bx(int(1))),
        SpecKind::SetLen(set()),
        SpecKind::Tag(bx(int(0))),
        SpecKind::Capacity(bx(int(0))),
        SpecKind::Variant(TypeId(2), 1, vec![int(5)]),
    ];
    for k in cases {
        assert!(k.is_02(), "{k:?}");
        rt(&k);
        rt(&s(k));
    }
    assert_eq!(rt(&SpecKind::MapEmpty), "\"MapEmpty\"");
    assert_eq!(rt(&SpecKind::Tag(bx(int(0)))), r#"{"Tag":{"kind":{"Int":"0"},"span":{"file":4294967295,"hi":0,"lo":0},"ty":"MathInt"}}"#);

    // The payload list of a variant is omitted when empty (the 0.1 form).
    let unit = SpecKind::Variant(TypeId(2), 1, vec![]);
    assert_eq!(rt(&unit), r#"{"Variant":[2,1]}"#);
    assert!(!unit.is_02());
    let explicit: SpecKind = decode(r#"{"Variant":[2,1,[]]}"#);
    assert_eq!(explicit, unit);
    let text = rt(&SpecKind::Variant(TypeId(2), 1, vec![int(5)]));
    assert!(text.starts_with(r#"{"Variant":[2,1,[{"kind":{"Int":"5"}"#), "{text}");
    assert!(serde_json::from_str::<SpecKind>(r#"{"Variant":[2]}"#).is_err());
    assert!(serde_json::from_str::<SpecKind>(r#"{"Variant":[2,1,[],0]}"#).is_err());

    let bind = SpecPattern::Bind { variant: 0, binders: vec![None, Some(binder(9))] };
    let text = rt(&bind);
    assert!(text.starts_with(r#"{"Bind":{"binders":[null,{"id":9,"#), "{text}");
}

#[test]
fn whole_program_with_every_new_node() {
    // One program that holds a node of each new kind, as a smoke test of nesting.
    let p = Program {
        package: "東京\\p".into(),
        files: vec!["src/main.mkt".into(), "src/\"一\n\u{1}🌱.mkt".into()],
        types: vec![TypeDef::Enum(EnumDef {
            name: QName::new("main", "E"),
            variants: vec!["A".into(), "B".into()],
            payloads: vec![vec![], vec![Ty::Vec(b(u8t()))]],
            origin: None,
            span: Span::DUMMY,
        })],
        consts: vec![],
        spec_fns: vec![],
        lemmas: vec![],
        fns: vec![Func {
            body: Some(vec![
                stmt(StmtKind::Let { dst: LocalId(1), rv: Rvalue::Tag(place(0)) }),
                stmt(StmtKind::Switch {
                    scrutinee: Operand::Move(LocalId(0)),
                    arms: vec![SwitchArm { pattern: Pattern::Bind { variant: 1, binds: vec![Some(LocalId(2))] }, body: vec![stmt(StmtKind::Drop { place: place(2) })] }],
                }),
            ]),
            trait_contract: None,
            partial: true,
            ..func(false, None)
        }],
        examples: vec![],
        entry: None,
    };
    let text = rt(&p);
    // rt uses the complete derived serde representation independently of
    // the record-by-record encoder, including empty tables and a null entry.
    assert_eq!(p.to_canonical_json().unwrap(), text);
    assert_eq!(p.digest().unwrap(), makoto_base::digest(makoto_base::DigestKind::Core, text.as_bytes()));
    assert_eq!(p.digest().unwrap(), Program::digest(&decode::<Program>(&text)).unwrap());
}
