//! Check all private epoch, context digest, roster and relationship results.
//! No pairing operations or cryptographic proof verification are run.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy, TypeId};
use makoto_interp::{Interpreter, Limits, Outcome, Value};
use std::path::PathBuf;

fn bytes(data: &[u8]) -> Value {
    Value::Array(
        data.iter()
            .map(|&x| Value::Int(x.into(), IntTy::U8))
            .collect(),
    )
}
fn size(n: usize) -> Value {
    Value::Int(n as i128, IntTy::Usize)
}
fn some(v: Value) -> Value {
    Value::Option(Some(Box::new(v)))
}
fn hex(s: &str) -> Vec<u8> {
    assert!(s.is_ascii() && s.len() % 2 == 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

struct Expected {
    extent: Value,
    epoch: Value,
    hash: Value,
    roster: Value,
}

fn main() {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().expect("expected trial package"));
    let reporter = Reporter::silent();
    let pkg = Ctx::new(root, &reporter).load().expect("load linked trial");
    assert_eq!(
        pkg.inventory.tree.to_string(),
        args.next().expect("expected source tree")
    );
    assert!(args.next().is_none());

    let program = pkg.program();
    let ty = |name: &str| {
        TypeId(
            program
                .types
                .iter()
                .position(|t| t.name().to_string() == name)
                .unwrap() as u32,
        )
    };
    let span_ty = ty("payload::Span");
    let epoch_ty = ty("epoch_boundary::Epoch");
    let auth_ty = ty("epoch_boundary::Authorization");
    let roster_ty = ty("epoch_boundary::Roster");
    let span = |a, b| Value::Struct(span_ty, vec![size(a), size(b)]);
    let expected = |row: &[u8]| {
        // epoch.py emits three span pairs followed by the complete authorization,
        // context digest, counted keys, ordered proofs and committee root.
        assert_eq!(row.len(), 902);
        let offset = |i: usize| u32::from_le_bytes(row[i..i + 4].try_into().unwrap()) as usize;
        let (a, rest) = row[24..].split_at(226);
        let u64_field = |i: usize| {
            Value::Int(
                u64::from_le_bytes(a[i..i + 8].try_into().unwrap()).into(),
                IntTy::U64,
            )
        };
        let auth = Value::Struct(
            auth_ty,
            vec![
                u64_field(0),
                u64_field(8),
                u64_field(16),
                u64_field(24),
                bytes(&a[32..64]),
                bytes(&a[64..96]),
                bytes(&a[96..128]),
                bytes(&a[128..160]),
                Value::Int(a[160].into(), IntTy::U8),
                Value::Int(a[161].into(), IntTy::U8),
                bytes(&a[162..194]),
                bytes(&a[194..226]),
            ],
        );
        let epoch = Value::Struct(
            epoch_ty,
            vec![
                auth,
                span(offset(8), offset(12)),
                span(offset(16), offset(20)),
            ],
        );
        let (digest, rest) = rest.split_at(32);
        let (keys, rest) = rest.split_at(204);
        let (proofs, root) = rest.split_at(384);
        let pad = |data: &[u8], n| {
            let mut buf = data.to_vec();
            buf.resize(n, 0);
            bytes(&buf)
        };
        let roster = Value::Struct(
            roster_ty,
            vec![pad(keys, 1554), pad(proofs, 2976), size(4), bytes(root)],
        );
        Expected {
            extent: span(offset(0), offset(4)),
            epoch,
            hash: bytes(digest),
            roster,
        }
    };

    // The recursive frame postcondition traverses a complete context (up to
    // 1225 bytes in these vectors). Keep all contract checks enabled and bounded.
    let vm = Interpreter::new(program).unwrap().with_limits(Limits {
        max_spec_depth: 1400,
        max_spec_steps: 5_000_000,
        max_steps: 15_000_000,
        ..Limits::default()
    });
    let mut calls = 0;
    let mut checks = 0;
    let mut counts = [0; 5];
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let mut fields = line.split_ascii_whitespace();
        let mode = fields.next().unwrap();
        let label = fields.next().unwrap();
        let data = hex(fields.next().unwrap());
        assert!((11772..=11774).contains(&data.len()));
        let data = bytes(&data);
        let current = expected(&hex(fields.next().unwrap()));
        let upcoming = expected(&hex(fields.next().unwrap()));
        assert!(fields.next().is_none());
        let mut check = |name: &str, args: &[Value], want: Value| {
            let id = FnId(
                program
                    .fns
                    .iter()
                    .position(|f| f.name.to_string() == format!("epoch_boundary::{name}"))
                    .unwrap() as u32,
            );
            let run = vm
                .run_function(id, args, &[], &mut std::io::sink())
                .unwrap();
            assert!(
                run.contracts_ok()
                    && run.conformance.is_empty()
                    && run.unknown.is_empty()
                    && run.stats.unknown == 0
                    && run.stats.unexplored_ghost_branches == 0
                    && run.dropped_records == 0,
                "{label} {name}: {:?}",
                run.stats
            );
            let Outcome::Returned(value) = run.outcome else {
                panic!("{label} {name}: {:?}", run.outcome)
            };
            assert!(value == want, "{label} {name} returned an unexpected value");
            checks += run.stats.held;
            calls += 1;
        };
        if mode == "valid" && label == "activate" {
            check(
                "context_hash",
                &[data.clone(), span(1, 8154)],
                Value::Option(None),
            );
        }
        if mode == "epoch" {
            counts[1] += 1;
            check("epoch", &[data, upcoming.extent], Value::Option(None));
            continue;
        }
        if mode == "valid" || mode == "related" {
            check(
                "epoch",
                &[data.clone(), current.extent.clone()],
                some(current.epoch.clone()),
            );
        }
        check(
            "epoch",
            &[data.clone(), upcoming.extent.clone()],
            some(upcoming.epoch.clone()),
        );
        match mode {
            "valid" | "related" => {
                check(
                    "related",
                    &[data.clone(), current.epoch.clone(), upcoming.epoch.clone()],
                    Value::Bool(mode == "valid"),
                );
                if mode == "related" {
                    counts[3] += 1;
                    continue;
                }
                counts[0] += 1;
                check(
                    "context_hash",
                    &[data.clone(), current.extent],
                    some(current.hash),
                );
                check(
                    "roster",
                    &[data.clone(), current.epoch],
                    some(current.roster),
                );
            }
            "roster" => {
                counts[2] += 1;
                check("roster", &[data, upcoming.epoch], Value::Option(None));
                continue;
            }
            "proof" => {
                counts[4] += 1;
            }
            _ => panic!("unknown case {label}"),
        }
        check(
            "context_hash",
            &[data.clone(), upcoming.extent],
            some(upcoming.hash),
        );
        check("roster", &[data, upcoming.epoch], some(upcoming.roster));
        println!("Matched {label}");
    }
    assert_eq!(counts, [3, 11, 10, 2, 1]);
    assert_eq!(calls, 62);
    println!("Matched 3 epoch transitions, 23 malformed or unrelated inputs, one oversized span and one altered proof payload");
    println!("Checked {calls} linked calls and {checks} contract checks");
}
