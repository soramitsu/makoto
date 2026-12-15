//! Exercise the linked transfer reader with the original Rust RPC vector.
//! Every instruction case checks the entire post-call batch, including its private cursor.
use kamotsu::{commands::Ctx, Reporter};
use makoto_core::{FnId, IntTy, TypeId};
use makoto_interp::{Interpreter, Outcome, Run, Value};
use std::{io::Read, path::PathBuf};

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
fn some(val: Value) -> Value {
    Value::Option(Some(Box::new(val)))
}
fn checked(run: &Run) -> bool {
    matches!(run.outcome, Outcome::Returned(_))
        && run.contracts_ok()
        && run.conformance.is_empty()
        && run.unknown.is_empty()
        && run.stats.unknown == 0
        && run.stats.unexplored_ghost_branches == 0
        && run.dropped_records == 0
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
    let mut fixture = Vec::new();
    std::io::stdin().read_to_end(&mut fixture).unwrap();
    assert_eq!(fixture.len(), 285);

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
    let function = |name: &str| {
        FnId(
            program
                .fns
                .iter()
                .position(|f| f.name.to_string() == format!("transfer_input::{name}"))
                .unwrap() as u32,
        )
    };
    let span_ty = ty("payload::Span");
    let quantity_ty = ty("quantity::Quantity");
    let batch_ty = ty("transfer_input::Batch");
    let transfer_ty = ty("transfer_input::AssetTransfer");
    let span = |a, b| Value::Struct(span_ty, vec![size(a), size(b)]);
    let quantity = |n, scale: u32| {
        let mut m = [0u8; 64];
        m[0] = n;
        Value::Struct(
            quantity_ty,
            vec![bytes(&m), Value::Int(scale.into(), IntTy::U32)],
        )
    };
    let batch = |start, end, remaining| {
        Value::Struct(
            batch_ty,
            vec![
                bytes(&[37; 32]),
                size(2),
                Value::Int(620, IntTy::U64),
                size(remaining),
                bytes(&[96; 16]),
                quantity(7, 1),
                span(start, end),
            ],
        )
    };
    // Compact arrays have a one-byte field header before each byte.
    let array = |offset: usize, n: usize| {
        bytes(&(0..n).map(|j| fixture[offset + 2 * j]).collect::<Vec<_>>())
    };
    let expected = Value::Struct(
        transfer_ty,
        vec![
            array(92, 32),
            array(222, 32),
            array(157, 16),
            quantity(10, 0),
        ],
    );
    let interpreter = Interpreter::new(program).unwrap();
    let mut tests = 0;
    let mut linked_checks = 0;
    for (index, f) in program.fns.iter().enumerate() {
        if f.test && f.name.to_string().starts_with("transfer_input::") {
            let run = interpreter
                .run_function(FnId(index as u32), &[], &[], &mut std::io::sink())
                .unwrap();
            assert!(
                checked(&run),
                "{}: {:?}, {:?}",
                f.name,
                run.outcome,
                run.violations.first()
            );
            linked_checks += run.stats.held;
            tests += 1;
        }
    }
    assert_eq!(tests, 8);
    // Keep every linked definition and select only this module's example records.
    let mut selected = program.clone();
    selected
        .examples
        .retain(|e| e.name.to_string().starts_with("transfer_input::"));
    let examples = Interpreter::new(&selected)
        .unwrap()
        .run_examples(&mut std::io::sink())
        .unwrap();
    assert_eq!(examples.examples.len(), 24);
    for example in &examples.examples {
        assert!(
            example.passed() && example.stated_outcome_matches != Some(false),
            "example {} failed, first difference {:?}",
            example.name,
            example.difference
        );
        let run = example.run.as_ref().expect("example did not execute");
        assert!(
            checked(run),
            "{}: {:?}, {:?}",
            example.name,
            run.outcome,
            run.violations.first()
        );
        linked_checks += run.stats.held;
    }
    println!(
        "{tests} linked tests and {} examples passed ({linked_checks} checks held)",
        examples.examples.len()
    );

    let mut held = 0;
    let mut reads = 0;
    let next = function("next");
    let next_box = function("next_box");
    let mut check_read =
        |data: &[u8], start: usize, end: usize, remaining: usize, framed: bool, valid: bool| {
            let before = batch(start, end, remaining);
            let inputs = [bytes(data), before.clone()];
            for (id, accept, value) in [
                (next_box, framed, span(start + 2, start + 285)),
                (next, valid, expected.clone()),
            ] {
                let run = interpreter
                    .run_function(id, &inputs, &[], &mut std::io::sink())
                    .unwrap();
                assert!(
                    checked(&run),
                    "read {reads}: {:?}, {:?}",
                    run.outcome,
                    run.violations.first()
                );
                let answer = if accept {
                    some(value)
                } else {
                    Value::Option(None)
                };
                let after = if accept {
                    batch(start + 285, end, remaining - 1)
                } else {
                    before.clone()
                };
                assert_eq!(run.outcome, Outcome::Returned(answer), "read {reads}");
                assert_eq!(run.referents[1], Some(after), "read {reads}");
                held += run.stats.held;
                reads += 1;
            }
        };
    // Vary the tail bound independently of the backing slice.
    for end in 0..fixture.len() {
        check_read(&fixture, 0, end, 1, false, false);
    }
    check_read(&fixture, 0, 285, 1, true, true);
    check_read(&fixture, 0, 285, 0, false, false);
    check_read(&fixture, 0, 286, 1, false, false);
    check_read(&fixture, 285, 0, 1, false, false);
    for i in 0..285 {
        let mut changed = fixture.clone();
        changed[i] ^= 1;
        check_read(&changed, 0, 285, 1, i >= 2, false);
    }
    let mut pair = vec![0xde, 0xad];
    pair.extend_from_slice(&fixture);
    pair.extend_from_slice(&fixture);
    check_read(&pair, 2, 572, 2, true, true);
    check_read(&pair, 287, 572, 1, true, true);
    check_read(&pair, 2, 572, 1, false, false);
    check_read(&pair, 2, 287, 1, true, true);
    pair[571] ^= 1;
    check_read(&pair, 2, 572, 2, true, true);
    check_read(&pair, 287, 572, 1, true, false);
    println!("{reads} instruction and cursor cases matched, including all truncations and one low-bit edit per byte");
    let amount = function("amount");
    let mut amounts = 0;
    for scale in (0u32..=29).chain([u32::MAX]) {
        for n in [0u8, 1, 10, 100, 127, 128, 255] {
            let mut input = vec![0xde, 0xad, 5, 1, 0, 0, 0, n, 4];
            input.extend_from_slice(&scale.to_le_bytes());
            let end = input.len();
            input.push(0xab);
            let run = interpreter
                .run_function(
                    amount,
                    &[bytes(&input), span(2, end)],
                    &[],
                    &mut std::io::sink(),
                )
                .unwrap();
            assert!(
                checked(&run),
                "{n} at scale {scale}: {:?}, {:?}",
                run.outcome,
                run.violations.first()
            );
            let answer = if (1..128).contains(&n) && scale <= 28 && (scale == 0 || n % 10 != 0) {
                some(quantity(n, scale))
            } else {
                Value::Option(None)
            };
            assert_eq!(
                run.outcome,
                Outcome::Returned(answer),
                "{n} at scale {scale}"
            );
            held += run.stats.held;
            amounts += 1;
        }
    }
    println!("{amounts} compact amounts matched, including unrepresentable scales and redundant sign bytes");
    // Probe every encoded magnitude width, including the empty zero and
    // the first value too wide for the signed 512-bit domain. Offset the
    // record and leave a sentinel after the span to catch misplaced reads.
    let mut widths = 0;
    for width in 0usize..=65 {
        let mut data = vec![0xde, 0xad, (4 + width) as u8];
        data.extend_from_slice(&(width as u32).to_le_bytes());
        data.extend(vec![127; width]);
        data.extend_from_slice(&[4, 0, 0, 0, 0]);
        let end = data.len();
        data.push(0xab);
        // Corrupt each framing and length byte separately, including
        // every high byte of the four-byte magnitude count and scale.
        for index in [
            None,
            Some(2),
            Some(3),
            Some(4),
            Some(5),
            Some(6),
            Some(end - 5),
            Some(end - 3),
            Some(end - 2),
            Some(end - 1),
        ] {
            let mut input = data.clone();
            if let Some(i) = index {
                input[i] ^= 1;
            }
            let run = interpreter
                .run_function(
                    amount,
                    &[bytes(&input), span(2, end)],
                    &[],
                    &mut std::io::sink(),
                )
                .unwrap();
            assert!(
                checked(&run),
                "width {width}, edit {index:?}: {:?}",
                run.violations.first()
            );
            let expected = if width <= 64 && index.is_none() {
                let mut m = [0u8; 64];
                m[..width].fill(127);
                some(Value::Struct(
                    quantity_ty,
                    vec![bytes(&m), Value::Int(0, IntTy::U32)],
                ))
            } else {
                Value::Option(None)
            };
            assert_eq!(
                run.outcome,
                Outcome::Returned(expected),
                "width {width}, edit {index:?}"
            );
            held += run.stats.held;
            widths += 1;
        }
    }
    assert_eq!(widths, 660);
    println!("{widths} quantity width and framing cases matched");

    let field = function("field");
    let variant = function("variant");
    let reader_ty = ty("compact_record::Reader");
    let reader = |at, end, ok| Value::Struct(reader_ty, vec![size(at), size(end), Value::Bool(ok)]);
    let mut fields = 0;
    let mut variants = 0;
    // The short and general paths meet at the 127/128 boundary. Test
    // every one-byte length and several multi-byte encodings on both
    // sides of the boundary with and without a trailing byte.
    for n in (0usize..=129).chain([255, 256]) {
        let mut data = vec![0xde, 0xad];
        if n < 128 {
            data.push(n as u8);
        } else {
            data.push(128 | (n as u8 & 127));
            data.push((n >> 7) as u8);
        }
        let body = data.len();
        data.resize(body + n, 0x55);
        let end = data.len();
        data.push(0xab);
        for limit in [end - 1, end, end + 1] {
            let run = interpreter
                .run_function(
                    field,
                    &[bytes(&data), reader(2, limit, true)],
                    &[],
                    &mut std::io::sink(),
                )
                .unwrap();
            assert!(
                checked(&run),
                "field {n}, limit {limit}: {:?}",
                run.violations.first()
            );
            let (expected, after) = if limit >= end {
                (span(body, end), reader(end, limit, true))
            } else {
                (span(0, 0), reader(2, limit, false))
            };
            assert_eq!(
                run.outcome,
                Outcome::Returned(expected),
                "field {n}, limit {limit}"
            );
            assert_eq!(run.referents[1], Some(after), "field {n}, limit {limit}");
            held += run.stats.held;
            fields += 1;
        }
        for tag in [0u32, 0xab12_34cd, u32::MAX] {
            let mut input = vec![0xde, 0xad];
            input.extend_from_slice(&tag.to_le_bytes());
            input.extend_from_slice(&data[2..]);
            for (limit, wanted) in [
                (end + 3, tag),
                (end + 4, tag),
                (end + 5, tag),
                (end + 4, tag ^ 1),
                (end + 4, tag ^ 256),
                (end + 4, tag ^ 65536),
                (end + 4, tag ^ 16777216),
            ] {
                let run = interpreter
                    .run_function(
                        variant,
                        &[
                            bytes(&input),
                            span(2, limit),
                            Value::Int(wanted.into(), IntTy::U32),
                        ],
                        &[],
                        &mut std::io::sink(),
                    )
                    .unwrap();
                assert!(
                    checked(&run),
                    "variant {n}, {tag}, {wanted}, {limit}: {:?}",
                    run.violations.first()
                );
                let answer = if wanted == tag && limit == end + 4 {
                    some(span(body + 4, end + 4))
                } else {
                    Value::Option(None)
                };
                assert_eq!(
                    run.outcome,
                    Outcome::Returned(answer),
                    "variant {n}, {tag}, {wanted}, {limit}"
                );
                held += run.stats.held;
                variants += 1;
            }
        }
    }
    assert_eq!((fields, variants), (396, 2772));
    println!("{fields} compact fields and {variants} enum tags matched, including cursor state, truncations and trailers");

    let mut n = 0;
    // Check nested spans with two prefix bytes and one out-of-range trailer.
    let mut compare = |name: &str, data: &[u8], count: usize, ok: bool| {
        let mut input = vec![0x5a, 0x5a];
        input.extend(data);
        input.push(0x3a);
        let mut values = vec![bytes(&input), span(2, 2 + data.len())];
        if name == "ordinary_context" {
            values.push(size(count));
        }
        let run = interpreter
            .run_function(function(name), &values, &[], &mut std::io::sink())
            .unwrap();
        assert!(
            checked(&run),
            "{} {:?} {:?}",
            name,
            run.violations.first(),
            run.unknown.first()
        );
        let got = match run.outcome {
            Outcome::Returned(Value::Bool(v)) => v,
            Outcome::Returned(Value::Option(v)) => v.is_some(),
            _ => panic!("bad result"),
        };
        assert_eq!(got, ok, "{name} {n} input {data:?}");
        n += 1;
        held += run.stats.held;
    };

    let entry: Vec<u8> = vec![
        32, 216, 178, 193, 31, 24, 179, 208, 68, 48, 236, 65, 184, 142, 72, 255, 18, 210, 100, 189,
        89, 11, 20, 235, 136, 162, 70, 244, 239, 107, 185, 18, 211, 5, 4, 0, 0, 0, 0, 9, 8, 0, 0,
        0, 0, 0, 0, 0, 0, 32, 55, 33, 218, 69, 140, 7, 96, 133, 54, 208, 205, 152, 29, 164, 44,
        157, 103, 0, 184, 27, 122, 145, 167, 117, 167, 156, 154, 231, 143, 188, 234, 37, 30, 1, 0,
        0, 0, 0, 0, 0, 0, 21, 5, 4, 0, 0, 0, 0, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0,
    ];
    let mut context = vec![1, 127, 1, 1, 122, 1, 0, 0, 0, 0, 0, 0, 0, 113];
    context.extend_from_slice(&entry);
    context.extend([1, 0]);
    let fee: Vec<u8> = vec![
        0, 0, 0, 0, 62, 59, 1, 0, 0, 0, 0, 0, 0, 0, 50, 4, 0, 0, 0, 0, 32, 1, 161, 1, 88, 1, 107,
        1, 155, 1, 225, 1, 100, 1, 75, 1, 4, 1, 136, 1, 154, 1, 136, 1, 192, 1, 142, 1, 64, 1, 21,
        1, 68, 11, 5, 1, 0, 0, 0, 10, 4, 0, 0, 0, 0, 1, 0,
    ];

    let empty = vec![0, 0, 0, 0, 11, 8, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0];
    for (name, data) in [
        ("fee", &empty),
        ("fee", &fee),
        ("public_route", &entry),
        ("ordinary_context", &context),
    ] {
        compare(name, data, 1, true);
        for k in 0..data.len() {
            let mut item = data.clone();
            item[k] ^= 1;
            // Low-bit edits preserve the UUID version and variant. A fee
            // of eleven is valid. A scaled ten would carry a trailing zero.
            // Both route hashes must keep their low-bit markers.
            let ok = match name {
                "fee" => data.len() == 67 && (((22..=52).contains(&k) && k % 2 == 0) || k == 59),
                "public_route" => (1..32).contains(&k) || (50..81).contains(&k),
                _ => (15..46).contains(&k) || (64..95).contains(&k),
            };
            compare(name, &item, 1, ok);
            compare(name, &data[..k], 1, false);
        }
        let mut trailing = data.clone();
        trailing.push(0);
        compare(name, &trailing, 1, false);
    }
    for i in 0..4 {
        compare("ordinary_context", &context, i, i == 1);
    }
    // A canonical single limit uses one-byte compact lengths through
    // the largest valid magnitude. Vary all enclosing lengths together.
    for width in 0u8..=65 {
        let mut data = fee[..54].to_vec();
        data[4] = 61 + width;
        data[5] = 58 + width;
        data[14] = 49 + width;
        data[53] = 10 + width;
        data.extend([4 + width, width, 0, 0, 0]);
        data.extend(vec![1; width as usize]);
        data.extend([4, 0, 0, 0, 0, 1, 0]);
        compare("fee", &data, 1, width < 65);
        data[16] = 1;
        compare("fee", &data, 1, false);
    }
    assert_eq!(n, 794);
    println!("{n} route, context and fee acceptance decisions matched");

    let valid = function("valid_definition");
    let mut accepted = 0;
    for version in 0u8..=255 {
        let inputs: Vec<_> = (0u8..=255)
            .map(|variant| {
                let mut key = [7u8; 16];
                key[6] = version;
                key[8] = variant;
                (vec![bytes(&key)], vec![])
            })
            .collect();
        let runs = interpreter.run_function_batch(valid, &inputs).unwrap();
        assert_eq!(runs.len(), 256);
        for (variant, run) in runs.iter().enumerate() {
            let good = (64..80).contains(&version) && (128..192).contains(&variant);
            assert!(checked(run));
            assert_eq!(run.outcome, Outcome::Returned(Value::Bool(good)));
            held += run.stats.held;
            accepted += usize::from(good);
        }
    }
    assert_eq!(accepted, 1024);
    println!("All 65,536 UUID version and variant pairs matched ({accepted} accepted), {held} dynamic checks held across the probes");
}
