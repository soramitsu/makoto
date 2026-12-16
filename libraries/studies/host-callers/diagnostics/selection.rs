//! Compare search bits and packed row selection with independent Rust slices.
pub mod probe;
use makoto_core::{FnId, IntTy};
use makoto_interp::{Outcome, Value};
use probe::{bytes, checked, size, ty};
use std::fmt::Write;

fn main() {
    let (mut program, peer) = probe::load();
    let locate = |name: &str| {
        FnId(
            program
                .fns
                .iter()
                .position(|f| f.name.to_string() == name)
                .unwrap() as u32,
        )
    };
    let right = "keyed_lookup::right";
    let valid = "keyed_lookup::valid_requests";
    let bit_id = locate(right);
    let request_id = locate(valid);
    let batch = "state_rows_query::selection_batch";
    let single = "state_rows_query::selection";
    let single_id = (!peer).then(|| locate(single));
    let batch_id = (!peer).then(|| locate(batch));
    let requests = ty(&program, "keyed_lookup::Requests");
    let vm = if peer {
        probe::run_examples(&mut program, &["keyed_lookup"], (3, 8))
    } else {
        probe::run_examples(&mut program, &["keyed_lookup", "state_rows_query"], (5, 16))
    };

    // One leading 1 per octet, followed by its bits from high to low.
    // The zero byte between table and key is itself a complete group.
    let (mut count, mut held) = (0, 0);
    let table: Vec<_> = (0..=255u8).collect();
    let key: Vec<_> = (0..=255u8).rev().collect();
    for (tn, kn) in [(0, 0), (1, 0), (0, 1), (1, 1), (256, 256)] {
        let bits: Vec<_> = table[..tn]
            .iter()
            .copied()
            .chain([0])
            .chain(key[..kn].iter().copied())
            .flat_map(|byte| {
                std::iter::once(true).chain((0..8).rev().map(move |shift| byte & (1 << shift) != 0))
            })
            .collect();
        let table_arg = bytes(&table[..(tn + 1).min(256)]);
        let key_arg = bytes(&key[..(kn + 1).min(256)]);
        for bit in (0..bits.len() + 9).chain([u32::MAX as usize]) {
            let expected = bits.get(bit).copied().unwrap_or(false);
            let args = [
                table_arg.clone(),
                size(tn),
                key_arg.clone(),
                size(kn),
                Value::Int(bit as i128, IntTy::U32),
            ];
            let run = vm
                .run_function(bit_id, &args, &[], &mut std::io::sink())
                .unwrap();
            held += checked(&run, right);
            assert_eq!(
                run.outcome,
                Outcome::Returned(Value::Bool(expected)),
                "table {tn}, key {kn}, bit {bit}"
            );
            count += 1;
        }
    }
    println!("{right} matched {count} calls ({held} checks held)");

    let (mut count, mut held) = (0, 0);
    let (mut singles, mut single_checks) = (0, 0);
    let mut check_single =
        |table: &[u8], tn, key: &[u8], kn, expected: Option<usize>, out: &[u8]| {
            let args = [
                bytes(table),
                size(tn),
                bytes(key),
                size(kn),
                bytes(&vec![0xa5; out.len()]),
            ];
            let run = vm
                .run_function(single_id.unwrap(), &args, &[], &mut std::io::sink())
                .unwrap();
            single_checks += checked(&run, single);
            assert_eq!(
                run.outcome,
                Outcome::Returned(Value::Option(expected.map(|n| Box::new(size(n))))),
                "single case {singles}, table {tn}, key {kn}"
            );
            assert_eq!(
                run.referents[4].as_ref(),
                Some(&bytes(out)),
                "single case {singles}"
            );
            singles += 1;
        };
    let (mut batches, mut batch_checks) = (0, 0);
    let mut check = |data: &[u8], used: usize, extent: &[(usize, usize)], n: usize| {
        let mut mids = vec![size(0); 32];
        let mut ends = vec![size(0); 32];
        for (i, &(mid, end)) in extent.iter().enumerate() {
            mids[i] = size(mid);
            ends[i] = size(end);
        }
        // Decode the windows using checked slicing. Rust tuple order compares
        // the table first, then the unmodified binary key when tables match.
        let expected = (|| {
            let data = data.get(..used)?;
            if !(1..=32).contains(&n) {
                return None;
            }
            let mut at = 0;
            let mut previous = None;
            let mut rows = Vec::new();
            for &(mid, end) in extent.get(..n)? {
                let table = data.get(at..mid)?;
                let key = data.get(mid..end)?;
                if !(1..=256).contains(&table.len())
                    || key.len() > 4096
                    || !table
                        .iter()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_'))
                    || previous.is_some_and(|pair| pair >= (table, key))
                {
                    return None;
                }
                let table_text = std::str::from_utf8(table).unwrap();
                let mut hex = String::new();
                for b in key {
                    write!(hex, "{b:02x}").unwrap();
                }
                rows.push(format!(r#"{{"table":"{table_text}","key_hex":"{hex}"}}"#));
                previous = Some((table, key));
                at = end;
            }
            (at == used).then(|| format!(r#"{{"rows":[{}]}}"#, rows.join(",")))
        })();
        let request = Value::Struct(
            requests,
            vec![size(n), Value::Array(mids), Value::Array(ends)],
        );
        let run = vm
            .run_function(
                request_id,
                &[bytes(data), size(used), request.clone()],
                &[],
                &mut std::io::sink(),
            )
            .unwrap();
        held += checked(&run, valid);
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Bool(expected.is_some())),
            "row case {count}"
        );
        if let Some(id) = batch_id {
            // Exercise refusal without modifying a single byte, then exact
            // capacity and a larger buffer with a nonzero suffix.
            let caps = match &expected {
                Some(body) => vec![body.len() - 1, body.len(), body.len() + 5],
                None => vec![128],
            };
            for cap in caps {
                let mut out = vec![0xa5; cap];
                let args = [bytes(data), size(used), request.clone(), bytes(&out)];
                let result = vm
                    .run_function(id, &args, &[], &mut std::io::sink())
                    .unwrap();
                batch_checks += checked(&result, batch);
                let written = expected
                    .as_ref()
                    .filter(|b| b.len() <= cap.min(65536))
                    .map(|b| {
                        out[..b.len()].copy_from_slice(b.as_bytes());
                        Box::new(size(b.len()))
                    });
                assert_eq!(
                    result.outcome,
                    Outcome::Returned(Value::Option(written)),
                    "batch case {count}, capacity {cap}"
                );
                assert_eq!(
                    result.referents[3].as_ref(),
                    Some(&bytes(&out)),
                    "batch case {count}, capacity {cap}"
                );
                // Compare both entry points against the same independent JSON,
                // including the exact limit and the original bytes on refusal.
                if n == 1 {
                    let (mid, end) = extent[0];
                    assert_eq!(end, used);
                    let (name, key) = data[..used].split_at(mid);
                    let len = expected.as_ref().map(String::len).filter(|&n| n <= cap);
                    check_single(name, mid, key, key.len(), len, &out);
                }
                batches += 1;
            }
        }
        count += 1;
    };
    for byte in 0..=255 {
        // Exercise the alphabet independently of the cross-row order test.
        check(&[byte], 1, &[(1, 1)], 1);
        check(&[b'a', 0, byte, 0xff], 4, &[(1, 2), (3, 4)], 2);
    }
    for a in [0, 1, 2, 3, 4, 5, usize::MAX] {
        for b in [0, 1, 2, 3, 4, 5, usize::MAX] {
            check(b"a\0b\xff", 4, &[(1, 2), (a, b)], 2);
        }
    }
    let rows: Vec<_> = (0..32).map(|i| (2 * i + 1, 2 * i + 2)).collect();
    let packed: Vec<_> = (0..32u8).flat_map(|i| [b'a', i]).collect();
    for n in [0, 1, 2, 31, 32, 33, usize::MAX] {
        check(&packed, 2 * n.min(32), &rows, n);
    }
    for used in [0, 1, 2, 3, 4, 5, usize::MAX] {
        check(b"a\0b\xff", used, &[(1, 2), (3, 4)], 2);
    }
    for data in [b"a\x01a\x01", b"a\x02a\x01", b"a\x01a\x02", b"b\x00a\x01"] {
        check(data, 4, &[(1, 2), (3, 4)], 2);
    }
    for mid in [0, 1, 255, 256, 257] {
        for width in [0, 1, 4095, 4096, 4097] {
            let end = mid + width;
            check(&vec![b'a'; end], end, &[(mid, end)], 1);
        }
    }
    if !peer {
        // Eight sorted, one-byte table names. The fixed JSON framing costs
        // 226 bytes including those names. Each key byte contributes two.
        for len in [65534, 65536, 65538] {
            let mut data = Vec::new();
            let mut ranges = Vec::new();
            let mut left = (len - 226) / 2;
            for table in b'a'..=b'h' {
                data.push(table);
                let mid = data.len();
                let width = left.min(4096);
                data.resize(mid + width, 0xec);
                ranges.push((mid, data.len()));
                left -= width;
            }
            assert_eq!(left, 0);
            check(&data, data.len(), &ranges, 8);
        }
    }
    println!("{valid} matched {count} calls ({held} checks held)");
    if !peer {
        // Both declared lengths can be shorter than their slices. An invalid
        // table suffix must be ignored, just like any extra binary key byte.
        for b in 0..=255u8 {
            let body = format!(r#"{{"rows":[{{"table":"A._9","key_hex":"{b:02x}"}}]}}"#);
            let mut out = body.as_bytes().to_vec();
            out.extend_from_slice(&[0xa5; 5]);
            check_single(b"A._9/", 4, &[b, 0xff], 1, Some(body.len()), &out);
        }
        for (tn, kn) in [(2, 1), (1, 2), (usize::MAX, 0), (1, usize::MAX)] {
            check_single(b"a", tn, &[0], kn, None, &[0xa5; 128]);
        }
        // Enough space for the encoding, but the declared extent is illegal.
        check_single(&[b'a'; 257], 257, &[], 0, None, &[0xa5; 293]);
        check_single(b"a", 1, &[0; 4097], 4097, None, &[0xa5; 8231]);
        check_single(b"a/b", 3, &[], 0, None, &[0xa5; 39]);
        check_single(b"a", 1, &[], 0, None, &[]);
        println!("{single} matched {singles} calls ({single_checks} checks held)");
        println!("{batch} matched {batches} calls ({batch_checks} checks held)");
    }
}
