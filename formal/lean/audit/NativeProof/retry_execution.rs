// Observe the actual Core store after every attempted operation. The next
// attempt consumes the returned mutable referent, including after an error.
use makoto_core::{FnId, IntTy, Program, QName, TypeId};
use makoto_interp::{AllocFailure, Interpreter, Outcome, Run, Value};
use serde_json::json;
use std::{env, fs};

type Bytes = &'static [u8];

#[derive(Clone, Copy)]
enum Op {
    Put(Bytes, Bytes),
    Delete(Bytes),
    Undo,
}
use Op::*;

// Counts pin the successful path. Deny every request in turn before
// granting the operation. The empty key uses bucket 0. The keys a, e and
// a\0d collide in bucket 1. The two-byte UTF-8 key and c use 2 and 3.
const STEPS: &[(Op, u64)] = &[
    (Put(b"", b""), 2),
    (Delete(b""), 1),
    (Undo, 0),
    (Put(b"a", &[0, 128, 255]), 7),
    (Put(b"e", b""), 4),
    (Put(b"a\0d", b"abcde"), 8),
    (Put(b"\xc3\xa9", b"B"), 5),
    (Put(b"c", b"CC"), 6),
    (Put(b"e", b"x"), 4),
    (Put(b"a", b""), 4),
    (Delete(b"e"), 3),
    (Delete(b"m"), 3),
    (Undo, 1), // Missing delete still recorded a node.
    (Undo, 2), // Restoring e appends after a\0d.
    (Undo, 4), // Rebuild the previous three-byte value of a.
    (Undo, 1), // Restore a present but empty value.
    (Undo, 1),
    (Undo, 1),
    (Undo, 1),
    (Undo, 1),
    (Undo, 1),
    (Undo, 0), // Remove the empty key.
    (Undo, 0), // Empty history.
];

fn input(xs: Bytes) -> Value {
    Value::Array(
        xs.iter()
            .map(|&x| Value::Int(x.into(), IntTy::U8))
            .collect(),
    )
}

fn call(interp: &Interpreter<'_>, name: &str, args: &[Value], count: u64) -> Run {
    let item = QName::new("kvstore", name);
    let id = interp
        .program()
        .fns
        .iter()
        .position(|f| f.name == item)
        .unwrap();
    let mut output = Vec::new();
    let run = interp
        .run_function(FnId(id as u32), args, &[], &mut output)
        .unwrap();
    assert!(
        run.contracts_ok()
            && run.unknown.is_empty()
            && run.stats.unknown == 0
            && run.stats.unexplored_ghost_branches == 0
            && run.stats.held > 0
            && run.conformance.is_empty()
            && run.dropped_records == 0,
        "{name}: {run:?}"
    );
    assert!(output.is_empty() && run.output.is_empty() && run.stderr.is_empty());
    assert_eq!(run.allocations, count, "attempts at {name}");
    assert_eq!(run.referents.len(), args.len());
    assert!(run.referents.iter().skip(1).all(Option::is_none));
    run
}

fn fields<const N: usize>(value: &Value, expected: u32) -> &[Value; N] {
    let Value::Struct(TypeId(id), xs) = value else {
        panic!("expected struct")
    };
    assert_eq!(*id, expected);
    xs.as_slice().try_into().unwrap()
}

// Bulk clones have exact capacity. Byte-at-a-time copies grow by doubling.
fn payload(value: &Value, bulk: bool) -> Vec<u8> {
    let Value::Vec(xs, cap) = value else {
        panic!("expected byte vector")
    };
    let expected = if bulk || xs.is_empty() {
        xs.len()
    } else {
        xs.len().next_power_of_two()
    };
    assert_eq!(*cap, expected as u64);
    xs.iter()
        .map(|x| match x {
            Value::Int(byte, IntTy::U8) => u8::try_from(*byte).unwrap(),
            _ => panic!("expected byte"),
        })
        .collect()
}

fn key(value: &Value) -> Vec<u8> {
    let [bytes] = fields(value, 5);
    payload(bytes, true)
}

// Return the runtime state, independently of the Lean transition function.
// The stack of operations only distinguishes the two storage conventions
// for previous values. A put clones, whereas a delete keeps the removed Vec.
fn snapshot(state: &Value, stack: &[Op]) -> serde_json::Value {
    let [map, undo] = fields(state, 2);
    let mut head = undo;
    let [Value::Array(chains)] = fields(map, 4) else {
        panic!("expected bucket array")
    };
    assert_eq!(chains.len(), 4);
    let mut capacity = Vec::new();
    let mut buckets = Vec::new();
    for chain in chains {
        let Value::Vec(entries, cap) = chain else {
            panic!("expected chain")
        };
        assert!(entries.len() as u64 <= *cap);
        capacity.push(*cap);
        let mut items = Vec::new();
        for entry in entries {
            let [k, v] = fields(entry, 6);
            items.push((key(k), payload(v, false)));
        }
        buckets.push(items);
    }
    let mut history = Vec::new();
    for (depth, op) in stack.iter().enumerate().rev() {
        let Value::Option(Some(node)) = head else {
            panic!("missing history node")
        };
        let Value::Box(record) = node.as_ref() else {
            panic!("expected boxed node")
        };
        let [k, Value::Option(prev), tail, Value::Int(index, IntTy::U64)] = fields(record, 0)
        else {
            panic!("unexpected node fields")
        };
        let saved = prev.as_deref().map(|v| payload(v, matches!(op, Put(..))));
        let depth_in_core = u64::try_from(*index).unwrap();
        assert_eq!(depth_in_core, depth as u64);
        history.push((key(k), saved, depth_in_core));
        head = tail;
    }
    assert_eq!(*head, Value::Option(None));
    json!({"buckets": buckets, "capacity": capacity, "history": history})
}

fn head_depth(state: &mut Value) -> &mut i128 {
    let Value::Struct(TypeId(2), store) = state else {
        panic!("expected store")
    };
    let Value::Option(Some(node)) = &mut store[1] else {
        panic!("missing top")
    };
    let Value::Box(record) = node.as_mut() else {
        panic!("unboxed top")
    };
    let Value::Struct(TypeId(0), fields) = record.as_mut() else {
        panic!("expected undo node")
    };
    let Value::Int(index, IntTy::U64) = &mut fields[3] else {
        panic!("expected u64 depth")
    };
    index
}

// The public invariant orders each node strictly above its tail. A singleton
// admits any u64 depth, even though new() starts counting at zero. Change
// only that field of a real store to test the boundary with a short list.
fn depth_limit(normal: &Interpreter<'_>, denied: &[Interpreter<'_>], initial: &Value) {
    let invoke = |interp: &Interpreter<'_>, name: &str, args: Vec<Value>, n, ok: Option<Value>| {
        let mut run = call(interp, name, &args, n);
        let next = run.referents[0].take().unwrap();
        let id = if name == "put" { TypeId(9) } else { TypeId(10) };
        let (tag, value) = match ok {
            Some(value) => (0, value),
            None => {
                assert_eq!(next, args[0], "state changed after {name} failed");
                (1, Value::Struct(TypeId(7), vec![]))
            }
        };
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Variant(id, tag, vec![value]))
        );
        next
    };
    let put = |s| vec![s, input(b"a"), input(b"x")];
    let delete = |s| vec![s, input(b"a")];
    let yes = || Some(Value::Bool(true));
    let mut singleton = invoke(normal, "put", put(initial.clone()), 5, Some(Value::Unit));
    assert_eq!(*head_depth(&mut singleton), 0);
    *head_depth(&mut singleton) = i128::from(u64::MAX) - 1;
    let mut full = singleton.clone();
    *head_depth(&mut full) += 1;
    let replaced = invoke(
        normal,
        "put",
        vec![singleton.clone(), input(b"a"), input(b"y")],
        5,
        Some(Value::Unit),
    );
    let removed = invoke(normal, "delete", delete(singleton.clone()), 3, yes());
    for (mut state, count) in [(full, 1), (replaced, 2), (removed, 2)] {
        assert_eq!(*head_depth(&mut state), i128::from(u64::MAX));
        state = invoke(normal, "put", put(state), 0, None);
        state = invoke(normal, "delete", delete(state), 0, None);
        for n in 1..=count {
            state = invoke(&denied[n as usize - 1], "undo", vec![state], n, None);
        }
        state = invoke(normal, "undo", vec![state], count, yes());
        if count == 1 {
            assert_eq!(
                snapshot(&state, &[]),
                json!({"buckets":[[],[],[],[]], "capacity":[0,1,0,0], "history":[]})
            );
        } else {
            assert_eq!(state, singleton);
        }
    }
}

fn main() {
    let mut args = env::args_os().skip(1);
    let core = args.next().expect("expected core.json [--clean]");
    let clean = match args.next() {
        None => false,
        Some(flag) if flag == "--clean" && args.next().is_none() => true,
        _ => panic!("expected core.json [--clean]"),
    };
    let raw = fs::read(core).unwrap();
    let p: Program = serde_json::from_slice(&raw).unwrap();
    assert_eq!(p.to_canonical_json().unwrap().as_bytes(), raw);
    makoto_validate::validate(&p).unwrap();
    let normal = Interpreter::new(&p).unwrap();
    let Outcome::Returned(mut state) = call(&normal, "new", &[], 0).outcome else {
        panic!("store constructor did not return");
    };
    let mut stack = Vec::new();
    assert_eq!(
        snapshot(&state, &stack),
        json!({"buckets":[[],[],[],[]], "capacity":[0,0,0,0], "history":[]})
    );
    // In the clean run even the initial state comes from a fresh interpreter.
    // The separate maximum-depth controls inject faults, so run them only
    // alongside the retry trace.
    let mut denied = Vec::new();
    if !clean {
        for i in 0..STEPS.iter().map(|s| s.1).max().unwrap() {
            denied.push(
                Interpreter::new(&p)
                    .unwrap()
                    .with_alloc_failure(AllocFailure::At(i)),
            );
        }
        depth_limit(&normal, &denied, &state);
    }
    let mut rows = Vec::new();
    for (step, &(op, count)) in STEPS.iter().enumerate() {
        let mut args = vec![state];
        let (name, k, v, result): (_, Bytes, Bytes, _) = match op {
            Put(k, v) => {
                args.extend([input(k), input(v)]);
                ("put", k, v, TypeId(9))
            }
            Delete(k) => {
                args.push(input(k));
                ("delete", k, b"", TypeId(10))
            }
            Undo => ("undo", b"", b"", TypeId(10)),
        };
        let refusals = if clean { 0 } else { count };
        for fail_at in (1..=refusals).chain([0]) {
            let mut run = if fail_at == 0 {
                call(&normal, name, &args, count)
            } else {
                call(&denied[fail_at as usize - 1], name, &args, fail_at)
            };
            let next = run.referents[0].take().unwrap();
            let Outcome::Returned(Value::Variant(id, tag, fields)) = run.outcome else {
                panic!("unexpected reply at step {step}");
            };
            assert_eq!(id, result);
            let reply = match (fail_at, op, tag, fields.as_slice()) {
                (0, Put(..), 0, [Value::Unit]) => {
                    stack.push(op);
                    "put"
                }
                (0, Delete(_) | Undo, 0, [Value::Bool(yes)]) => {
                    if matches!(op, Undo) {
                        assert_eq!(stack.pop().is_some(), *yes);
                    } else {
                        stack.push(op);
                    }
                    if *yes {
                        "yes"
                    } else {
                        "no"
                    }
                }
                (1.., _, 1, [Value::Struct(TypeId(7), xs)]) if xs.is_empty() => {
                    assert_eq!(next, args[0], "step {step}, refusal {fail_at}");
                    "error"
                }
                _ => panic!("unexpected result at step {step}, refusal {fail_at}"),
            };
            let mut row = snapshot(&next, &stack);
            let data = row.as_object_mut().unwrap();
            data.insert("op".into(), json!(name));
            data.insert("key".into(), json!(k));
            data.insert("value".into(), json!(v));
            data.insert("fail_at".into(), json!(fail_at));
            data.insert("attempts".into(), json!(run.allocations));
            data.insert("reply".into(), json!(reply));
            rows.push(row);
            args[0] = next;
        }
        state = args.remove(0);
    }
    assert_eq!(rows.len(), if clean { 23 } else { 83 });
    assert!(stack.is_empty());
    assert_eq!(
        snapshot(&state, &stack),
        json!({"buckets":[[],[],[],[]], "capacity":[1,4,1,1], "history":[]})
    );
    println!("{}", serde_json::to_string(&rows).unwrap());
}
