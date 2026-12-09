use super::*;
use crate::value::{fits, to_exec};
use makoto_validate::build::*;

#[test]
fn structural_equality_ignores_locations_but_keeps_range_bounds_and_payloads() {
    // Rebuild the same proposition at a second file position, with locations
    // inside the quantifier range, let value and both branches of the match.
    let formula = |span: Span, limit: i128, fallback: bool| {
        let at = |mut e: Spec| {
            e.span = span;
            e
        };
        let mut names = SpecFnBuilder::new("main", "check", Ty::Bool);
        let range = names.range_binder("i", at(s_int(0)), at(s_int(limit)));
        let seq = names.binder("xs", Ty::Seq(Box::new(Ty::Int(IntTy::U8))));
        let value = names.binder("n", Ty::Int(IntTy::U8));
        let byte = |v| at(s_mint(v, IntTy::U8));
        let xs = s_view(at(s_array(Ty::Int(IntTy::U8), vec![byte(3), byte(4)])));
        let updated = s_update(xs, at(s_int(0)), byte(5));
        let current = s_index(at(s_bound(&seq)), at(s_bound(&range)));
        let matched = s_match(
            s_some(at(current)),
            vec![
                (SpecPattern::Some(Some(value.clone())), s_gt(s_lift(at(s_bound(&value))), at(s_int(0)))),
                (SpecPattern::None, at(s_bool(fallback))),
            ],
        );
        at(s_let(seq, updated, s_forall(vec![range], matched)))
    };
    let here = Span::new(makoto_base::FileId(0), 3, 8);
    let there = Span::new(makoto_base::FileId(1), 71, 90);
    let a = formula(here, 2, false);
    let b = formula(there, 2, false);
    assert_ne!(a, b);
    assert!(same_modulo_spans(&a, &b));
    assert!(!same_modulo_spans(&a, &formula(there, 3, false)));
    assert!(!same_modulo_spans(&a, &formula(there, 2, true)));
    assert_eq!(a.span, here);
    assert_eq!(b.span, there);

    let p = ProgramBuilder::new("check").finish();
    let mut evaluator = Evaluator::new(&p, Limits::default());
    let env = Env::new(&[], None);
    assert_eq!(evaluator.truth(&env, &a), Ok(true));
    assert!(matches!(evaluator.truth(&env, &formula(here, 3, false)), Err(Stop::Domain { .. })));
}

#[test]
fn executable_values_round_trip_only_at_the_declared_shape() {
    let mut builder = ProgramBuilder::new("shapes");
    let color = builder.add_enum("main", "Color", &["Red", "Green"]);
    let pair = builder.add_struct("main", "Pair", &[("color", Ty::Enum(color)), ("enabled", Ty::Bool)], true);
    let p = builder.finish();
    let mut evaluator = Evaluator::new(&p, Limits::default());
    let byte = Ty::Int(IntTy::U8);
    let pair_ty = Ty::Struct(pair);
    let maybe = Ty::Option(Box::new(pair_ty.clone()));
    let record = Value::Struct(pair, vec![Value::Enum(color, 1), Value::Bool(true)]);
    let bytes = Value::Array(vec![Value::Int(0, IntTy::U8), Value::Int(255, IntTy::U8)]);
    for (value, ty) in [
        (Value::Unit, Ty::Unit),
        (Value::Option(Some(Box::new(record.clone()))), maybe.clone()),
        (Value::Option(None), maybe.clone()),
        (bytes.clone(), Ty::Array(Box::new(byte.clone()), 2)),
        (bytes.clone(), Ty::Slice(Box::new(byte.clone()))),
    ] {
        assert!(fits(&p, &value, &ty));
        let lifted = value.to_spec();
        assert_eq!(evaluator.wf(&lifted, &ty), Ok(true));
        assert_eq!(to_exec(&p, &lifted, &ty), Some(value));
    }
    for (value, ty) in [
        (Value::Option(Some(Box::new(Value::Unit))), maybe),
        (Value::Struct(pair, vec![]), pair_ty.clone()),
        (Value::Struct(pair, vec![Value::Enum(color, 2), Value::Bool(true)]), pair_ty),
        (Value::Enum(color, 0), Ty::Enum(pair)),
        (bytes, Ty::Array(Box::new(byte.clone()), 1)),
        (Value::Int(256, IntTy::U8), byte),
    ] {
        assert!(!fits(&p, &value, &ty));
        assert_eq!(to_exec(&p, &value.to_spec(), &ty), None);
        assert_eq!(evaluator.wf(&value.to_spec(), &ty), Ok(false));
    }
    assert_eq!(SpecValue::Bool(false).as_bool(), Some(false));
    assert_eq!(record.to_spec().as_bool(), None);
    assert_eq!(SpecValue::int(-1).as_int(), Some(&BigInt::from(-1)));
    assert_eq!(record.to_spec().as_int(), None);
}

#[test]
fn conjunction_preserves_the_difference_between_unknown_and_undefined() {
    let p = ProgramBuilder::new("guards").finish();
    let slots = [Slot::GhostUnknown("missing premise".into())];
    let env = Env::new(&slots, None);
    let mut evaluator = Evaluator::new(&p, Limits::default());
    let missing = s_local(LocalId(0), Ty::Bool);
    let bad = s_eq(s_div(s_int(1), s_int(0)), s_int(0));
    let no = s_bool(false);
    let yes = s_bool(true);
    assert_eq!(evaluator.conjunction(&env, &[&missing, &yes, &no]), Ok(false));
    assert_eq!(evaluator.conjunction(&env, &[&no, &bad]), Ok(false));
    assert!(matches!(evaluator.conjunction(&env, &[&missing, &bad]), Err(Stop::Unknown(_))));
    assert!(matches!(evaluator.conjunction(&env, &[&bad, &no]), Err(Stop::Domain { .. })));
    // A speculative evaluation must not hide failure of the same expression
    // in an unconditional position on this evaluator.
    assert_eq!(evaluator.truth(&env, &s_or(missing, yes)), Ok(true));
    assert!(matches!(evaluator.truth(&env, &bad), Err(Stop::Domain { .. })));
}
