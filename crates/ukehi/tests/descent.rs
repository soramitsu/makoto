//! Each input passes Core validation; this checks the extra conditions for
//! admitting an opaque recursive definition to a native source-proof base.
mod common;
use makoto_core::{IntTy, Spec, SpecFnId, Ty};
use makoto_validate::build::*;
use ukehi::Countdowns;

fn model(types: &[Ty], build: impl FnOnce(&mut SpecFnBuilder, SpecFnId, &[Spec]) -> Spec) -> bool {
    let mut prog = ProgramBuilder::new("descent");
    let id = prog.reserve_spec_fn();
    let mut f = SpecFnBuilder::new("model", "recursive", Ty::MathInt);
    let mut args = vec![];
    for (i, ty) in types.iter().enumerate() {
        let v = f.param(&format!("x{i}"), ty.clone());
        args.push(f.var(v));
    }
    let body = build(&mut f, id, &args);
    prog.define_spec_fn(id, f.finish(Some(id), body));
    let table = Countdowns::from_program(&common::finish(prog)).unwrap();
    table.contains("model", "recursive")
}
fn recur(id: SpecFnId, args: Vec<Spec>) -> Spec {
    s_call(id, args, Ty::MathInt)
}

#[test]
fn interval_progress_needs_both_actual_endpoints_and_a_nonnegative_current_measure() {
    let int = Ty::MathInt;
    for (upper, delta, ordered, move_other, valid) in [
        (true, 1, true, false, true),
        (false, 8, true, false, true),
        (true, 0, true, false, false),
        (false, -1, true, false, false),
        (false, 1, false, false, false),
        (false, 1, true, true, false),
    ] {
        let ok = model(&[int.clone(), int.clone()], |f, id, vars| {
            let (lo, hi) = (vars[0].clone(), vars[1].clone());
            f.decreases(s_sub(hi.clone(), lo.clone()));
            if ordered {
                f.requires(s_le(lo.clone(), hi.clone()));
            }
            let new_lo = if upper {
                lo.clone()
            } else {
                s_add(lo.clone(), s_int(delta))
            };
            let new_hi = if upper {
                s_sub(hi.clone(), s_int(delta))
            } else if move_other {
                s_add(hi.clone(), s_int(2))
            } else {
                hi.clone()
            };
            s_if(s_eq(lo, hi), s_int(0), recur(id, vec![new_lo, new_hi]))
        });
        assert_eq!(
            ok, valid,
            "upper={upper}, delta={delta}, guard={ordered}, both={move_other}"
        );
    }
}

#[test]
fn conditional_facts_for_a_scoped_variable_step_do_not_leak_to_siblings() {
    let types = vec![Ty::MathInt; 4];
    for (check_other, wrong_arm, valid) in [
        (false, false, true),
        (true, false, false),
        (false, true, false),
    ] {
        let ok = model(&types, |f, id, args| {
            let (lo, hi, tail, other) = (
                args[0].clone(),
                args[1].clone(),
                args[2].clone(),
                args[3].clone(),
            );
            f.decreases(s_sub(hi.clone(), lo.clone()));
            f.requires(s_le(lo.clone(), hi.clone()));
            let bound = f.binder("stop", Ty::MathInt);
            let stop = s_add(s_add(lo, s_int(1)), tail.clone());
            let call = recur(id, vec![s_bound(&bound), hi, tail.clone(), other.clone()]);
            let folded = s_let(bound, stop, call);
            let guard = s_lt(if check_other { other } else { tail }, s_int(0));
            if wrong_arm {
                s_if(guard, folded, s_int(0))
            } else {
                s_if(guard, s_int(0), folded)
            }
        });
        assert_eq!(ok, valid);
    }
}

#[test]
fn countdown_aliases_and_positive_euclidean_quotients_are_checked_in_scope() {
    for (divisor, min, valid) in [
        (2, 1, true),
        (128, 128, true),
        (1, 1, false),
        (0, 1, false),
        (-2, 1, false),
        (2, 0, false),
    ] {
        let ok = model(&[Ty::MathInt], |f, id, a| {
            let m = a[0].clone();
            f.decreases(m.clone());
            s_if(
                s_lt(m.clone(), s_int(min)),
                s_int(0),
                recur(id, vec![s_div(m, s_int(divisor))]),
            )
        });
        assert_eq!(ok, valid, "divisor={divisor}, lower bound={min}");
    }
    for decrement in [1, 0, -1] {
        let ok = model(&[Ty::MathInt], |f, id, a| {
            let m = a[0].clone();
            f.decreases(m.clone());
            f.requires(s_ge(m.clone(), s_int(0)));
            let last = f.binder("last", Ty::MathInt);
            let call = recur(id, vec![s_bound(&last)]);
            s_let(last, s_sub(m, s_int(decrement)), call)
        });
        assert_eq!(ok, decrement > 0);
    }
}

#[test]
fn list_prefix_recursion_requires_nonempty_input_shorter_end_and_the_original_list() {
    let seq = Ty::Seq(Box::new(Ty::Int(IntTy::U8)));
    for (guard, delta, use_other, valid) in [
        (true, 1, false, true),
        (true, 3, false, true),
        (false, 1, false, false),
        (true, 0, false, false),
        (true, -1, false, false),
        (true, 1, true, false),
    ] {
        let ok = model(&[seq.clone(), seq.clone()], |f, id, a| {
            let (s, other) = (a[0].clone(), a[1].clone());
            let len = s_len(s.clone());
            f.decreases(len.clone());
            let last = f.binder("last", Ty::MathInt);
            let arg = s_subrange(
                if use_other { other.clone() } else { s },
                s_int(0),
                s_bound(&last),
            );
            let call = s_let(
                last,
                s_sub(len.clone(), s_int(delta)),
                recur(id, vec![arg, other]),
            );
            if guard {
                s_if(s_eq(len, s_int(0)), s_int(0), call)
            } else {
                call
            }
        });
        assert_eq!(
            ok, valid,
            "nonempty guard={guard}, delta={delta}, use other={use_other}"
        );
    }
}
