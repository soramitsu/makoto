//! Every shared sample is well-formed Core, prints deterministically, and survives the
//! canonical serialization.

use makoto_validate::{pretty, samples, validate};

#[test]
fn every_sample_validates() {
    for (name, p) in samples::all() {
        if let Err(ds) = validate(&p) {
            let msgs: Vec<String> = ds.iter().map(|d| format!("{}: {}", d.code, d.message)).collect();
            panic!("sample {name} is ill-formed:\n{}", msgs.join("\n"));
        }
    }
}

#[test]
fn generated_single_operation_programs_validate() {
    use makoto_core::{BinOp, IntTy, UnOp};
    let ops = [
        BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::AddWrap, BinOp::SubWrap, BinOp::MulWrap,
        BinOp::Div, BinOp::Rem, BinOp::Shl, BinOp::ShlWrap, BinOp::Shr, BinOp::BitAnd,
        BinOp::BitOr, BinOp::BitXor, BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt,
        BinOp::Ge,
    ];
    for t in IntTy::ALL {
        for op in ops {
            let (p, _) = samples::binary_op(op, t);
            validate(&p).unwrap_or_else(|d| panic!("{op:?} {t}: {d:?}"));
        }
        validate(&samples::unary_op(UnOp::BitNot, t).0).unwrap();
        if t.signed() {
            validate(&samples::unary_op(UnOp::Neg, t).0).unwrap();
        }
        for to in IntTy::ALL {
            validate(&samples::cast_op(t, to, false).0).unwrap();
            validate(&samples::cast_op(t, to, true).0).unwrap();
        }
    }
    validate(&samples::unary_op(UnOp::Not, IntTy::U8).0).unwrap();
}

#[test]
fn pretty_is_deterministic_and_covers_every_item() {
    for (name, p) in samples::all() {
        let a = pretty(&p);
        assert_eq!(a, pretty(&p.clone()), "{name}");
        for f in &p.fns {
            assert!(a.contains(&f.name.to_string()), "{name}: {} missing", f.name);
        }
    }
    let text = pretty(&samples::binary_search());
    assert!(text.contains("fn #5 pub main::binary_search(&data#0: [u32], target#1: u32) -> Option<usize>"), "{text}");
    assert!(text.contains("s8: let %t4#9 = bounds_check(mid#8 < len(data#0))"), "{text}");
    assert!(text.contains("invariant (forall |i$5 in 0..int(lo#2)| (int(view(data#0)[i$5]) < int(target#1)))"), "{text}");
    assert!(text.contains("example main::@example2: main::binary_search([1u32, 3u32, 5u32], 4u32) != Some(0usize)"), "{text}");
}

#[test]
fn the_profile_01_gate_passes_0_1_samples_and_refuses_0_2_samples() {
    use makoto_validate::validate::{require_profile_01, E_PROFILE_01};
    for (name, p) in samples::all() {
        require_profile_01(&p).unwrap_or_else(|ds| panic!("0.1 sample {name} refused by the gate: {ds:?}"));
    }
    for (name, p, _) in samples::all_02() {
        validate(&p).unwrap_or_else(|ds| panic!("0.2 sample {name} is ill-formed: {ds:?}"));
        let ds = require_profile_01(&p).expect_err(name);
        for d in &ds {
            assert_eq!(d.code, E_PROFILE_01, "{name}: {}", d.message);
            assert!(d.message.ends_with(": not supported in 0.1"), "{name}: {}", d.message);
        }
    }
    let ds = require_profile_01(&samples::threads()).unwrap_err();
    let text: Vec<&str> = ds.iter().map(|d| d.message.as_str()).collect();
    for needle in ["main::main: effect `thread`", "`Spawn`", "`WithLock`", "intrinsic Sync(TaskJoin)", "heap, lock, atomic and task types"] {
        assert!(text.iter().any(|m| m.contains(needle)), "{needle} missing from {text:#?}");
    }
}

#[test]
fn samples_0_2_validate_print_and_round_trip() {
    for (name, p, _) in samples::all_02() {
        if let Err(ds) = validate(&p) {
            let msgs: Vec<String> = ds.iter().map(|d| format!("{}: {}", d.code, d.message)).collect();
            panic!("0.2 sample {name} is ill-formed:\n{}", msgs.join("\n"));
        }
        let a = pretty(&p);
        assert_eq!(a, pretty(&p.clone()), "{name}");
        for f in &p.fns {
            assert!(a.contains(&f.name.to_string()), "{name}: {} missing", f.name);
        }
        let text = p.to_canonical_json().unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let back: makoto_core::Program = serde_json::from_str(&text).unwrap();
        assert_eq!(back, p, "{name}");
        assert_eq!(back.digest().unwrap(), p.digest().unwrap());
    }
    let text = pretty(&samples::threads());
    for needle in ["spawn main::double(21u8)", "with_lock main::bump(&mut lock %t", "@builtin::task_join<u8>"] {
        assert!(text.contains(needle), "{needle} missing from\n{text}");
    }
    let text = pretty(&samples::tagged_union());
    assert!(text.contains("variant_check(s#0 is main::Shape::Pair)"), "{text}");
    assert!(text.contains("variant 2(a#"), "{text}");
}

#[test]
fn samples_round_trip_through_canonical_json() {
    for (name, p) in samples::all() {
        let text = p.to_canonical_json().unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let value: serde_json::Value = serde_json::from_str(&text).unwrap();
        let back: makoto_core::Program = serde_json::from_value(value).unwrap();
        assert_eq!(back, p, "{name}");
        assert_eq!(back.digest().unwrap(), p.digest().unwrap());
    }
}

#[test]
fn comparison_chains_are_right_nested() {
    use makoto_core::*;
    use makoto_validate::build::*;
    let mut l = Locals::default();
    let x = |v: i128| s_int(v);
    let e = l.chain(x(0), vec![(SpecBinOp::Le, x(1)), (SpecBinOp::Lt, x(2)), (SpecBinOp::Le, x(3))]);
    // let chain = 0; let chain = 1; let chain = 2; let chain = 3; c1 ∧ (c2 ∧ c3)
    let mut body = &e;
    for _ in 0..4 {
        match &body.kind {
            SpecKind::Let(b, _, rest) => {
                assert_eq!(b.name, "chain");
                body = rest;
            }
            other => panic!("{other:?}"),
        }
    }
    let SpecKind::Binary(SpecBinOp::And, c1, rest) = &body.kind else { panic!("{body:?}") };
    assert!(matches!(c1.kind, SpecKind::Binary(SpecBinOp::Le, _, _)));
    let SpecKind::Binary(SpecBinOp::And, c2, c3) = &rest.kind else { panic!("{rest:?}") };
    assert!(matches!(c2.kind, SpecKind::Binary(SpecBinOp::Lt, _, _)));
    assert!(matches!(c3.kind, SpecKind::Binary(SpecBinOp::Le, _, _)));
    assert_eq!(s_all(vec![]), s_bool(true));
    assert_eq!(s_all(vec![x(5)]), x(5));
    // The binary-search invariant `lo <= hi <= data.len()` has two comparisons.
    let text = makoto_validate::pretty(&makoto_validate::samples::binary_search());
    assert!(text.contains("(chain$2 <= chain$3) && (chain$3 <= chain$4)"), "{text}");
}
