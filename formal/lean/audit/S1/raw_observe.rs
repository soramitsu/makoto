use makoto_interp::{Interpreter, Limits, Outcome, ResourceLimit};
use makoto_validate::{build::*, samples};
use makoto_core::{Program, Ty};
use std::{env, fs, path::PathBuf};

fn nested() -> Program {
    let mut p = ProgramBuilder::new("nest");
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.partial();
    let flag = f.local_mut("again", Ty::Bool);
    let inner = while_(vec![], cbool(true), vec![], vec![], vec![
        if_(copy(flag), vec![assign(pl(flag),cbool(false)),continue_(1)],vec![break_(1)])]);
    let main = p.add_fn(f.finish(vec![assert_(s_bool(true)),let_(flag,use_(cbool(true))),
        while_(vec![],cbool(true),vec![],vec![],vec![inner]),ret_unit()]));
    p.set_entry(main);
    p.finish()
}

fn trap() -> Program {
    let mut p = ProgramBuilder::new("trap");
    let f = FnBuilder::new("main", "main", Ty::Unit);
    let main = p.add_fn(f.finish(vec![unreachable()]));
    p.set_entry(main);
    p.finish()
}

fn main() {
    let out = PathBuf::from(env::args_os().nth(1).unwrap());
    let mut cases = samples::all();
    cases.extend(samples::all_02().into_iter().map(|(k, p, _)| (k,p)));
    cases.push(("nest",nested()));
    cases.push(("trap",trap()));
    for (k,p) in cases {
        fs::write(out.join(format!("{k}.json")),
            serde_json::to_vec(&serde_json::to_value(&p).unwrap()).unwrap()).unwrap();
        for (steps,depth) in [(5000,128),(0,128),(4,128),(5000,1)] {
            let i = Interpreter::new(&p).unwrap().with_limits(Limits {
                max_steps:steps,max_call_depth:depth,..Limits::default()
            });
            eprintln!("R {k} {steps} {depth}");
            let entry = i.run_entry(&mut Vec::new()).unwrap();
            let r = &entry.run;
            let outcome = match r.outcome {
                Outcome::Returned(_) => 0,
                Outcome::Fault(_) => 1,
                Outcome::ResourceLimit(ResourceLimit::Steps(_)) => 2,
                Outcome::ResourceLimit(ResourceLimit::CallDepth(_)) => 3,
                _ => panic!("unexpected {k} {:?}",r.outcome)
            };
            eprintln!("F {outcome} {}",r.steps);
        }
    }
}
