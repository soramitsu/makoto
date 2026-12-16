// Exercise the public table operations in validated Core, with no store,
// undo stack or intervening model updates. A positive fault index refers
// to a one-based allocation attempt within this call only.
use makoto_core::{FnId, IntTy, Program, QName, TypeId};
use makoto_interp::{AllocFailure, Interpreter, Outcome, Run, Value};
use serde_json::json;
use std::{env, fs};

type Bytes = &'static [u8];

enum Op {
    Insert(Bytes, Bytes),
    Remove(Bytes),
}
use Op::*;

const E_ACUTE: Bytes = b"\xc3\xa9";
const NUL_KEY: Bytes = b"a\0d";

// Empty and nonempty keys fill all four buckets. The second bucket
// grows through capacities 1, 2, 4 and 8, including a refusal at each
// boundary. Insertions into spare slots must survive fault index 1.
const STEPS: &[(Op, u64)] = &[
    (Remove(b"a"), 1),
    (Insert(b"", b""), 1),
    (Insert(b"", b""), 2),
    (Insert(b"", b"ok"), 1),
    (Insert(E_ACUTE, &[0, 255]), 0),
    (Insert(b"c", b""), 0),
    (Insert(b"a", b"A"), 1),
    (Insert(b"a", b"A"), 0),
    (Insert(b"e", b""), 1),
    (Insert(b"e", b""), 2),
    (Insert(NUL_KEY, b"xyz"), 1),
    (Insert(NUL_KEY, b"xyz"), 0),
    (Insert(b"m", b"M"), 1),
    (Insert(b"q", b"Q"), 1),
    (Insert(b"q", b"Q"), 2),
    // Replace each position in one chain. Some(empty) must remain
    // distinguishable from an absent previous value.
    (Insert(b"a", b""), 1),
    (Insert(b"e", b"E"), 1),
    (Insert(NUL_KEY, b""), 2),
    (Insert(b"m", &[255]), 0),
    (Insert(b"q", b"last"), 1),
    // Miss, middle, last and first. Reinsert after shifting the suffix.
    (Remove(b"i"), 1),
    (Remove(NUL_KEY), 2),
    (Remove(b"q"), 0),
    (Remove(b"a"), 1),
    (Insert(NUL_KEY, b"again"), 1),
    (Remove(b"m"), 1),
    (Remove(b"e"), 0),
    (Remove(NUL_KEY), 1),
    (Remove(NUL_KEY), 0),
    // Emptying a bucket keeps its reservation usable.
    (Insert(b"q", b""), 1),
    (Remove(b"q"), 0),
    (Remove(b""), 1),
    (Remove(b"c"), 0),
    (Remove(E_ACUTE), 1),
    (Remove(b""), 2),
];

fn invoke(interp: &Interpreter<'_>, name: &str, args: &[Value]) -> Run {
    let item = QName::new(
        "collections",
        format!("collections::HashMap<string::String,Vec<u8>>::{name}"),
    );
    let id = interp
        .program()
        .fns
        .iter()
        .position(|f| f.name == item)
        .unwrap();
    let mut stdout = Vec::new();
    let run = interp
        .run_function(FnId(id as u32), args, &[], &mut stdout)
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
    assert!(stdout.is_empty() && run.output.is_empty() && run.stderr.is_empty());
    assert_eq!(run.referents.len(), args.len());
    assert!(run.referents.iter().skip(1).all(Option::is_none));
    run
}

fn vector(data: Bytes) -> Value {
    Value::Vec(
        data.iter()
            .map(|&b| Value::Int(b.into(), IntTy::U8))
            .collect(),
        data.len() as u64,
    )
}

fn bytes(value: &Value) -> Vec<u8> {
    let Value::Vec(xs, cap) = value else {
        panic!("expected byte vector")
    };
    assert_eq!(*cap, xs.len() as u64);
    xs.iter()
        .map(|x| match x {
            Value::Int(n, IntTy::U8) => u8::try_from(*n).unwrap(),
            _ => panic!("expected byte"),
        })
        .collect()
}

fn fields<const N: usize>(value: &Value, id: u32) -> &[Value; N] {
    let Value::Struct(TypeId(actual), values) = value else {
        panic!("expected struct")
    };
    assert_eq!(*actual, id);
    values.as_slice().try_into().unwrap()
}

fn snapshot(table: &Value) -> serde_json::Value {
    let [Value::Array(chains)] = fields(table, 4) else {
        panic!("expected table")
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
            let [key, data] = fields(entry, 6);
            let [storage] = fields(key, 5);
            items.push((bytes(storage), bytes(data)));
        }
        buckets.push(items);
    }
    json!({"capacity": capacity, "buckets": buckets})
}

fn main() {
    let mut args = env::args_os().skip(1);
    let raw = fs::read(args.next().expect("expected core.json")).unwrap();
    assert!(args.next().is_none(), "expected only core.json");
    let program: Program = serde_json::from_slice(&raw).unwrap();
    assert_eq!(program.to_canonical_json().unwrap().as_bytes(), raw);
    makoto_validate::validate(&program).unwrap();
    let normal = Interpreter::new(&program).unwrap();
    let faults = [0, 1].map(|index| {
        Interpreter::new(&program)
            .unwrap()
            .with_alloc_failure(AllocFailure::At(index))
    });
    let initial = invoke(&normal, "new", &[]);
    assert_eq!(initial.allocations, 0);
    let Outcome::Returned(mut table) = initial.outcome else {
        panic!("expected an empty table")
    };
    assert_eq!(
        snapshot(&table),
        json!({"buckets":[[],[],[],[]], "capacity":[0,0,0,0]})
    );
    let mut rows = Vec::new();
    for (step, &(ref op, fail_at)) in STEPS.iter().enumerate() {
        let (method, label, key, data) = match *op {
            Insert(k, v) => ("try_insert", "insert", k, Some(v)),
            Remove(k) => ("remove", "remove", k, None),
        };
        std::str::from_utf8(key).unwrap();
        let mut args = vec![table, Value::Struct(TypeId(5), vec![vector(key)])];
        if let Some(v) = data {
            args.push(vector(v));
        }
        let interp = if fail_at == 0 {
            &normal
        } else {
            &faults[fail_at as usize - 1]
        };
        let mut run = invoke(interp, method, &args);
        table = run.referents[0].take().expect("missing returned table");
        let (reply, previous) = match (op, &run.outcome) {
            (Insert(..), Outcome::Returned(Value::Variant(TypeId(8), tag, values))) => {
                match (*tag, values.as_slice()) {
                    (0, [Value::Option(old)]) => ("ok", old.as_deref().map(bytes)),
                    (1, [Value::Struct(TypeId(7), fields)]) if fields.is_empty() => {
                        assert_eq!(table, args[0], "failed edit changed the table at {step}");
                        ("error", None)
                    }
                    _ => panic!("unexpected insert result at {step}"),
                }
            }
            (Remove(_), Outcome::Returned(Value::Option(old))) => ("ok", old.as_deref().map(bytes)),
            _ => panic!("unexpected {method} outcome at {step}"),
        };
        let mut row = snapshot(&table);
        row["op"] = json!(label);
        row["key"] = json!(key);
        row["value"] = json!(data);
        row["fail_at"] = json!(fail_at);
        row["attempts"] = json!(run.allocations);
        row["reply"] = json!(reply);
        row["previous"] = json!(previous);
        rows.push(row);
    }
    println!("{}", serde_json::to_string(&rows).unwrap());
}
