//! Exercise the vector order and caller restoration in the actual
//! interpreter. The controls use the same local IDs as FrameEventControls.
use makoto_core::*;
use makoto_interp::{Interpreter, Limits, Outcome, ResourceLimit, Run, Value};
use makoto_validate::build::*;
use std::io;

fn control(branch: bool, answer: bool, bad: bool) -> (Program, FnId) {
    let mut p = ProgramBuilder::new("frame_events");
    let mut f = FnBuilder::new("main", "clear", Ty::Bool);
    let on = f.param("on", Ty::Bool, ParamMode::RefMut);
    let result = if branch {
        if_(
            cbool(answer),
            vec![ret(cbool(true))],
            vec![ret(cbool(false))],
        )
    } else {
        ret(cbool(answer))
    };
    let helper = p.add_fn(f.finish(vec![assign(pl(on), cbool(false)), result]));
    let mut root = FnBuilder::new("main", "root", Ty::Bool);
    root.without_termination();
    let on = root.param("on", Ty::Bool, ParamMode::RefMut);
    let tmp = root.temp(Ty::Bool);
    let out = root.local_mut("out", Ty::Bool);
    assert_eq!((on.0, tmp.0, out.0), (0, 1, 2));
    let entry = p.add_fn(root.finish(vec![
        let_(out, use_(cbool(false))),
        while_(
            vec![],
            copy(on),
            vec![],
            vec![],
            vec![
                call(Some(tmp), helper, vec![Arg::Mut(pl(on))]),
                assign(pl(out), copy(tmp)),
            ],
        ),
        ret(copy(if bad { tmp } else { out })),
    ]));
    assert_eq!((helper.0, entry.0), (5, 6));
    (p.finish(), entry)
}

fn execute(p: &Program, entry: FnId, on: bool, steps: u64, depth: u32) -> Run {
    let limits = Limits {
        max_steps: steps,
        max_call_depth: depth,
        ..Limits::default()
    };
    Interpreter::new(p)
        .expect("invalid control program")
        .with_limits(limits)
        .with_contract_checking(false)
        .run_function(entry, &[Value::Bool(on)], &[], &mut io::sink())
        .expect("invalid call")
}

fn main() {
    for branch in [false, true] {
        for answer in [false, true] {
            let (bad, _) = control(branch, answer, true);
            let Err(makoto_interp::Error::IllFormed(errors)) = Interpreter::new(&bad) else {
                panic!("accepted an uninitialized call result")
            };
            assert!(errors.iter().any(|e| e.code == "E0904"));
            let (p, entry) = control(branch, answer, false);
            for on in [false, true] {
                let run = execute(&p, entry, on, 10, 2);
                let Outcome::Returned(Value::Bool(result)) = run.outcome else {
                    panic!("unexpected outcome {:?}", run.outcome)
                };
                let [Some(Value::Bool(saved))] = run.referents.as_slice() else {
                    panic!("missing mutable parameter")
                };
                let row = [
                    u64::from(branch),
                    u64::from(answer),
                    u64::from(on),
                    run.steps,
                    u64::from(result),
                    run.referents.len() as u64,
                    u64::from(*saved),
                ];
                let step = execute(&p, entry, on, run.steps - 1, 2);
                assert_eq!(
                    step.outcome,
                    Outcome::ResourceLimit(ResourceLimit::Steps(run.steps - 1))
                );
                if on {
                    let depth = execute(&p, entry, on, 10, 1);
                    assert_eq!(
                        depth.outcome,
                        Outcome::ResourceLimit(ResourceLimit::CallDepth(1))
                    );
                }
                println!("{row:?}");
            }
        }
    }
}
