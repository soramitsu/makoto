//! Compare compact ChainId and PeerId framing independently of the Makoto codecs.
pub mod probe;

use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, size, ty};

const MODULES: &[&str] = &[
    "block_header",
    "block_wire",
    "block_entries",
    "stream_block",
    "asset_amount_isi",
    "asset_literal",
    "chain_id",
    "peer_id",
];

struct Case {
    args: Vec<Value>,
    result: Option<Value>,
    output: Option<Value>,
}

fn read(input: &[u8], start: usize, end: usize, result: Option<Value>) -> Case {
    Case {
        args: vec![bytes(input), size(start), size(end)],
        result,
        output: None,
    }
}

fn write(label: &[u8], wire: &[u8], start: usize, fits: bool) -> Case {
    let end = start + wire.len();
    let mut out = vec![0x93; if fits { end + 2 } else { end - 1 }];
    let args = vec![bytes(&out), size(start), bytes(label)];
    if fits {
        out[start..end].copy_from_slice(wire);
    }
    Case {
        args,
        result: fits.then(|| size(end)),
        output: Some(bytes(&out)),
    }
}

fn compare(vm: &Interpreter<'_>, name: &str, cases: Vec<Case>) {
    let id = vm
        .program()
        .fns
        .iter()
        .position(|f| f.name.to_string() == name)
        .unwrap();
    let mut checks = 0;
    for (batch, rows) in cases.chunks(64).enumerate() {
        let input: Vec<_> = rows.iter().map(|c| (c.args.clone(), vec![])).collect();
        let runs = vm.run_function_batch(FnId(id as u32), &input).unwrap();
        assert_eq!(runs.len(), rows.len());
        for (j, (case, run)) in rows.iter().zip(runs).enumerate() {
            let label = format!("{name} case {}", 64 * batch + j);
            checks += checked(&run, &label);
            let answer = Value::Option(case.result.clone().map(Box::new));
            assert_eq!(run.outcome, Outcome::Returned(answer), "{label}");
            if let Some(expected) = &case.output {
                assert_eq!(
                    run.referents[0].as_ref(),
                    Some(expected),
                    "{label} destination"
                );
            }
        }
    }
    println!(
        "{name} matched {} cases ({checks} checks held)",
        cases.len()
    );
}

// Standard minimal unsigned LEB128 width and bytes for either length.
fn compact(mut n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    while n >= 128 {
        out.push((n as u8) | 128);
        n >>= 7;
    }
    out.push(n as u8);
    out
}

fn chain(vm: &Interpreter<'_>) {
    let label_id = ty(vm.program(), "chain_id::Label");
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    for n in 1..=128 {
        let label: Vec<_> = (0..n).map(|i| b'A' + (i % 26) as u8).collect();
        let inner = compact(n);
        let mut wire = compact(n + inner.len());
        wire.extend(inner);
        let start = n % 7;
        let text = start + wire.len();
        wire.extend(&label);
        let end = start + wire.len();
        writes.push(write(&label, &wire, start, true));
        writes.push(write(&label, &wire, start, false));
        let mut input = vec![0x93; start];
        input.extend(wire);
        input.push(0x93);
        let expected = Value::Struct(label_id, vec![size(text), size(end)]);
        reads.push(read(&input, start, end, Some(expected)));
        reads.push(read(&input, start, end - 1, None));
        reads.push(read(&input, start, end + 1, None));
        for k in start..text {
            input[k] ^= 1;
            reads.push(read(&input, start, end, None));
            input[k] ^= 1;
        }
        input[text] = b'-';
        reads.push(read(&input, start, end, None));
    }
    for malformed in [
        vec![],
        vec![b'A'; 129],
        b"A-".to_vec(),
        b"a/b".to_vec(),
        vec![0xff],
    ] {
        let unchanged = bytes(&[0x93; 140]);
        writes.push(Case {
            args: vec![unchanged.clone(), size(3), bytes(&malformed)],
            result: None,
            output: Some(unchanged),
        });
    }
    compare(vm, "chain_id::encode", writes);
    compare(vm, "chain_id::decode", reads);
}

fn peer(vm: &Interpreter<'_>) {
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    for seed in [0u8, 1, 127, 255] {
        let key: Vec<_> = (0..32u8)
            .map(|i| seed.wrapping_add(i.wrapping_mul(13)))
            .collect();
        let mut wire = vec![74];
        wire.extend_from_slice(&33u64.to_le_bytes());
        for &b in std::iter::once(&0).chain(&key) {
            wire.extend([1, b]);
        }
        let start = (seed % 7) as usize;
        let end = start + wire.len();
        writes.push(write(&key, &wire, start, true));
        writes.push(write(&key, &wire, start, false));
        let mut input = vec![0x93; start];
        input.extend(wire);
        input.push(0);
        reads.push(read(&input, start, end, Some(bytes(&key))));
        reads.push(read(&input, start, end + 1, None));
        for n in 0..75 {
            reads.push(read(&input, start, start + n, None));
        }
        for k in (0..11).chain((11..75).step_by(2)) {
            input[start + k] ^= 1;
            reads.push(read(&input, start, end, None));
            input[start + k] ^= 1;
        }
    }
    compare(vm, "peer_id::write_ed25519", writes);
    compare(vm, "peer_id::ed25519_key", reads);
}

fn main() {
    let (mut program, _) = probe::load();
    let vm = probe::run_examples(&mut program, MODULES, (17, 40));
    chain(&vm);
    peer(&vm);
}
