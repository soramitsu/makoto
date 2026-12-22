//! Validation and execution through the real interpreter. Run in a disposable source tree.
use makoto_core::*;
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_validate::build::*;
use serde_json::{Value as Json, json};
use std::{env, fs, path::Path};

fn save(folder: &Path, name: &str, p: &Program, fid: FnId, inputs: Vec<(Json, Vec<Value>)>) {
    let bytes = serde_json::to_vec(&serde_json::to_value(p).unwrap()).unwrap();
    fs::write(folder.join(format!("{name}.json")), bytes).unwrap();
    let checked = Interpreter::new(p);
    let mut results = vec![];
    for (facts, args) in inputs {
        match &checked {
            Err(_) => results.push(json!([facts, "invalid", 0, 0, []])),
            Ok(vm) => {
                let run = vm.run_function(fid, &args, &[], &mut Vec::new()).unwrap();
                let (kind, answer) = match run.outcome {
                    Outcome::Returned(Value::Int(i, IntTy::U8)) => ("byte", i),
                    Outcome::Fault(f) => (f.class.name(), i128::from(f.site.0)),
                    other => panic!("unexpected {other:?}"),
                };
                let issues: Vec<_> = run.conformance.iter().map(|r| &r.reason).collect();
                results.push(json!([facts, kind, answer, run.steps, issues]));
            }
        }
    }
    let rows = json!([fid.0, results]);
    fs::write(
        folder.join(format!("{name}.runs")),
        serde_json::to_vec(&rows).unwrap(),
    )
    .unwrap();
}

fn pairs(folder: &Path, name: &str) {
    let mut b = ProgramBuilder::new("boxes");
    let byte = Ty::Int(IntTy::U8);
    let owner = Ty::Box(Box::new(byte.clone()));
    let ty = b.add_struct(
        "main",
        "Pair",
        &[("l", owner.clone()), ("r", owner.clone())],
        false,
    );
    let mut f = FnBuilder::new("main", "replace", byte.clone());
    f.public();
    let original = f.param("pair", Ty::Struct(ty), ParamMode::Value);
    let replacement = f.param("replacement", owner, ParamMode::Value);
    let which = f.param("left", Ty::Bool, ParamMode::Value);
    let local = f.local_mut("p", Ty::Struct(ty));
    let old = f.temp(byte.clone());
    let new = f.temp(byte.clone());
    let total = f.temp(byte);
    let branch = |i| {
        let a = pl_field(local, &[i]);
        let other = pl_field(local, &[1 - i]);
        let mut ss = Vec::new();
        if name != "overwrite" {
            ss.push(drop_(a.clone()));
        }
        if name == "double" {
            ss.push(drop_(a.clone()));
        }
        let source = if name == "stale" {
            a.clone()
        } else {
            other.clone()
        };
        ss.push(let_(old, Rvalue::Load(pl_deref(source))));
        ss.push(assign(a.clone(), mov(replacement)));
        ss.push(let_(new, Rvalue::Load(pl_deref(a.clone()))));
        ss.push(let_(total, bin(BinOp::Add, copy(old), copy(new))));
        if name == "whole" {
            ss.push(drop_(pl(local)));
        } else {
            ss.push(drop_(a));
            if name != "missing" {
                ss.push(drop_(other));
            }
        }
        ss
    };
    let body = vec![
        let_(local, use_(mov(original))),
        if_(copy(which), branch(0), branch(1)),
        ret(copy(total)),
    ];
    let id = b.add_fn(f.finish(body));
    let mut inputs = Vec::new();
    for side in [false, true] {
        for n in [0, 1, 25, 128, 250, 255] {
            let owner = |x| Value::Box(Box::new(Value::Int(x, IntTy::U8)));
            let v = Value::Struct(ty, vec![owner(7), owner(11)]);
            inputs.push((
                json!([
                    [4, ty.0, [[3, 0, [0, 7]], [3, 1, [0, 11]]]],
                    [3, 2, [0, n]],
                    [2, side]
                ]),
                vec![v, owner(n), Value::Bool(side)],
            ));
        }
    }
    save(folder, name, &b.finish(), id, inputs);
}

fn countdown(folder: &Path, invalid: bool) {
    let mut b = ProgramBuilder::new("array");
    let byte = Ty::Int(IntTy::U8);
    let size = Ty::Int(IntTy::Usize);
    let mut f = FnBuilder::new("main", "count", byte.clone());
    f.partial().public();
    let array = Ty::Array(Box::new(byte.clone()), 3);
    let data = f.param("data", array.clone(), ParamMode::Value);
    let index = f.param("index", size.clone(), ParamMode::Value);
    let remaining = f.param("n", byte.clone(), ParamMode::Value);
    let local = f.local_mut("a", array);
    let left = f.local_mut("left", byte.clone());
    let gate = f.temp(Ty::Bool);
    let checked = f.temp(size.clone());
    let val = f.temp(byte.clone());
    let add = f.temp(byte.clone());
    let sub = f.temp(byte.clone());
    let final_ix = f.temp(size);
    let answer = f.temp(byte);
    let item = pl_index(pl(local), if invalid { index } else { checked });
    let body = vec![
        bounds_check(checked, copy(index), pl(local)),
        let_(val, Rvalue::Load(item.clone())),
        let_(add, bin(BinOp::Add, copy(val), cint(1, IntTy::U8))),
        assign(item, copy(add)),
        let_(sub, bin(BinOp::Sub, copy(left), cint(1, IntTy::U8))),
        assign(pl(left), copy(sub)),
        continue_(0),
    ];
    let head = vec![let_(gate, bin(BinOp::Gt, copy(left), cint(0, IntTy::U8)))];
    let id = b.add_fn(f.finish(vec![
        let_(local, use_(copy(data))),
        let_(left, use_(copy(remaining))),
        while_(head, copy(gate), vec![], vec![], body),
        bounds_check(final_ix, copy(index), pl(local)),
        let_(
            answer,
            Rvalue::Load(pl_index(pl(local), if invalid { index } else { final_ix })),
        ),
        ret(copy(answer)),
    ]));
    let mut inputs = Vec::new();
    for i in [0, 1, 2, 3] {
        for n in [0, 1, 4, 16, 255] {
            let byte = |x| Value::Int(x, IntTy::U8);
            let v = Value::Array(vec![byte(0), byte(42), byte(254)]);
            inputs.push((
                json!([[5, [[0, 0], [0, 42], [0, 254]]], [1, i], [0, n]]),
                vec![v, Value::Int(i, IntTy::Usize), byte(n)],
            ));
        }
    }
    save(
        folder,
        if invalid { "unproven" } else { "countdown" },
        &b.finish(),
        id,
        inputs,
    );
}

fn main() {
    let args = env::args_os().nth(1).unwrap();
    let out = Path::new(&args);
    for name in ["fields", "whole", "overwrite", "stale", "missing", "double"] {
        pairs(out, name);
    }
    countdown(out, false);
    countdown(out, true);
}
