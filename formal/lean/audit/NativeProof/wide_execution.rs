// Exercise the public Core functions directly. The expected state is built
// by a list model, independently of the C harness's per-step snapshots.
use makoto_core::{FnId, IntTy, Program, QName, TypeId};
use makoto_interp::{AllocFailure, Interpreter, Outcome, Run, Value};
use std::{env, fs};

type Bytes = &'static [u8];

#[derive(Clone, Copy)]
enum Op {
    Put(u8, Bytes),
    Delete(u8),
    Undo,
}

use Op::*;

// All five keys collide in chain 1. The second column counts allocations
// on success, including history nodes and table growth.
const STEPS: [(Op, u64); 15] = [
    (Put(b'a', &[0, b'A', 255]), 7),
    (Put(b'e', &[0, b'E', 255]), 7),
    (Put(b'i', &[0, b'I', 255]), 7),
    (Put(b'm', &[]), 3),
    (Put(b'q', &[0, b'Q', 255]), 7),
    (Put(b'e', &[0, b'B', 255]), 7),
    (Delete(b'e'), 3),
    (Undo, 4),
    (Undo, 4),
    (Undo, 1),
    (Undo, 1),
    (Undo, 1),
    (Undo, 1),
    (Undo, 1),
    (Undo, 0),
];

fn bytes(s: &[u8]) -> Vec<Value> {
    s.iter().map(|&x| Value::Int(x.into(), IntTy::U8)).collect()
}

// Byte-at-a-time construction grows in powers of two. Cloning a whole
// slice in one operation reserves its exact length instead.
fn capacity(s: Bytes) -> u64 {
    if s.is_empty() {
        0
    } else {
        s.len().next_power_of_two() as u64
    }
}

fn string(k: u8) -> Value {
    Value::Struct(TypeId(5), vec![Value::Vec(bytes(&[k]), 1)])
}

#[derive(Default)]
struct Store {
    chain: Vec<(u8, Bytes)>,
    cap: u64,
    history: Vec<(u8, Option<(Bytes, u64)>)>,
}

impl Store {
    fn set(&mut self, k: u8, next: Option<Bytes>) -> Option<Bytes> {
        assert_eq!(k % 4, 1);
        let i = self.chain.iter().position(|e| e.0 == k);
        let previous = i.map(|j| self.chain[j].1);
        match (i, next) {
            (Some(j), Some(v)) => self.chain[j].1 = v,
            (Some(j), None) => {
                self.chain.remove(j);
            }
            (None, Some(v)) => {
                self.chain.push((k, v));
                self.cap = self.cap.max(self.chain.len().next_power_of_two() as u64);
            }
            (None, None) => (),
        }
        previous
    }

    fn apply(&mut self, op: Op) -> Value {
        match op {
            Put(k, v) => {
                let old = self.set(k, Some(v));
                self.history.push((k, old.map(|s| (s, s.len() as u64))));
                Value::Unit
            }
            Delete(k) => {
                let old = self.set(k, None);
                self.history.push((k, old.map(|s| (s, capacity(s)))));
                Value::Bool(old.is_some())
            }
            Undo => {
                let Some((k, old)) = self.history.pop() else {
                    return Value::Bool(false);
                };
                self.set(k, old.map(|e| e.0));
                Value::Bool(true)
            }
        }
    }

    // The concrete runtime carries the base struct IDs of refined types.
    fn value(&self) -> Value {
        let entries = self
            .chain
            .iter()
            .map(|&(k, v)| {
                Value::Struct(
                    TypeId(6),
                    vec![string(k), Value::Vec(bytes(v), capacity(v))],
                )
            })
            .collect();
        let mut buckets = vec![Value::Vec(vec![], 0); 4];
        buckets[1] = Value::Vec(entries, self.cap);
        let map = Value::Struct(TypeId(4), vec![Value::Array(buckets)]);
        let mut tail = Value::Option(None);
        for (depth, &(k, old)) in self.history.iter().enumerate() {
            let saved = Value::Option(old.map(|(v, cap)| Box::new(Value::Vec(bytes(v), cap))));
            let fields = vec![
                string(k),
                saved,
                tail,
                Value::Int(depth as i128, IntTy::U64),
            ];
            let node = Value::Struct(TypeId(0), fields);
            tail = Value::Option(Some(Box::new(Value::Box(Box::new(node)))));
        }
        Value::Struct(TypeId(2), vec![map, tail])
    }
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

fn main() {
    let raw = fs::read(env::args_os().nth(1).unwrap()).unwrap();
    let p: Program = serde_json::from_slice(&raw).unwrap();
    assert_eq!(p.to_canonical_json().unwrap().as_bytes(), raw);
    makoto_validate::validate(&p).unwrap();
    let normal = Interpreter::new(&p).unwrap();
    let denied: Vec<_> = (0..STEPS.iter().map(|s| s.1).max().unwrap())
        .map(|i| {
            Interpreter::new(&p)
                .unwrap()
                .with_alloc_failure(AllocFailure::At(i))
        })
        .collect();
    let mut model = Store::default();
    let Outcome::Returned(mut state) = call(&normal, "new", &[], 0).outcome else {
        panic!("store constructor did not return");
    };
    assert_eq!(state, model.value());
    let mut refusals = 0;
    for (step, (op, count)) in STEPS.into_iter().enumerate() {
        let mut args = vec![state];
        let (name, result) = match op {
            Put(k, v) => {
                args.extend([Value::Array(bytes(&[k])), Value::Array(bytes(v))]);
                ("put", TypeId(9))
            }
            Delete(k) => {
                args.push(Value::Array(bytes(&[k])));
                ("delete", TypeId(10))
            }
            Undo => ("undo", TypeId(10)),
        };
        for attempt in 1..=count {
            let mut run = call(&denied[attempt as usize - 1], name, &args, attempt);
            let error = Value::Struct(TypeId(7), vec![]);
            assert_eq!(
                run.outcome,
                Outcome::Returned(Value::Variant(result, 1, vec![error]))
            );
            let rollback = run.referents[0].take().unwrap();
            assert_eq!(rollback, args[0], "step {step}, refusal {attempt}");
            args[0] = rollback;
            refusals += 1;
        }
        let mut run = call(&normal, name, &args, count);
        let success = Value::Variant(result, 0, vec![model.apply(op)]);
        assert_eq!(run.outcome, Outcome::Returned(success), "step {step}");
        state = run.referents[0].take().unwrap();
        assert_eq!(
            state,
            model.value(),
            "unexpected store state at step {step}"
        );
    }
    assert_eq!(refusals, 54);
    println!(
        "Core matched all 15 store operations and 54 refusal states, including capacities and undo history."
    );
}
