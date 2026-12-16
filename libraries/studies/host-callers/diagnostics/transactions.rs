//! Run the original transaction cases and compare complete receipt and executed-wire hash results.
//! The private hash paths receive opaque fields. They do not check a block or signature.
pub mod probe;

use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, hex, size, ty, word};

type Case = (Vec<Value>, Value);

fn compare(vm: &Interpreter, name: &str, cases: &[Case]) {
    let at = vm
        .program()
        .fns
        .iter()
        .position(|f| f.name.to_string() == name)
        .unwrap();
    let mut checks = 0;
    for (i, (args, expected)) in cases.iter().enumerate() {
        let run = vm
            .run_function(FnId(at as u32), args, &[], &mut std::io::sink())
            .unwrap();
        checks += checked(&run, name);
        assert_eq!(
            run.outcome,
            Outcome::Returned(expected.clone()),
            "{name} case {i}"
        );
    }
    println!(
        "{name} matched {} cases ({checks} checks held)",
        cases.len()
    );
}

fn main() {
    let (mut program, _) = probe::load();
    let modules = [
        "transfer_rejection",
        "proof_attachment",
        "proof_input",
        "fee_receipt",
        "certified_outputs",
        "signed_payload",
        "transaction",
    ];
    let vm = probe::run_examples(&mut program, &modules, (21, 48));
    let span_ty = ty(vm.program(), "payload::Span");
    let span = |a, b| Value::Struct(span_ty, vec![size(a), size(b)]);
    let commitment = ty(vm.program(), "certified_outputs::Commitment");
    let empty_root = Value::Array(vec![probe::byte(0); 32]);
    let leaves = Value::Struct(
        ty(vm.program(), "certified_outputs::Leaves"),
        vec![word(1), empty_root.clone()],
    );
    let mut fees = Vec::new();
    let mut certificates = Vec::new();
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let mut row = line.split_ascii_whitespace();
        let kind = row.next().unwrap();
        let length = row.next().unwrap().parse::<u64>().unwrap();
        let digest = hex(row.next().unwrap());
        let data = hex(row.next().unwrap());
        assert_eq!(digest.len(), 32);
        assert!(row.next().is_none());
        let mut wrong = digest.clone();
        wrong[0] ^= 1;
        match kind {
            "fee" => {
                // Two nonzero offsets, a one-byte signature and unrelated trailing data.
                let mut input = vec![0xff; 3];
                input.extend([1, 7]);
                input.extend(data);
                let end = input.len();
                input.extend([1, 0, 0xee]);
                let wire = |hash: &[u8]| bytes(&[&[9, 8][..], hash, &[6]].concat());
                let mut add =
                    |hash: &[u8], source: Value, body: &[u8], stop, expected: Option<u64>| {
                        fees.push((
                            vec![wire(hash), source, bytes(body), span(3, stop)],
                            Value::Option(expected.map(|v| Box::new(word(v)))),
                        ));
                    };
                add(&digest, span(2, 34), &input, end + 2, Some(length));
                add(&wrong, span(2, 34), &input, end + 2, None);
                add(&digest, span(2, 34), &input, end - 1, None);
                add(&digest, span(2, 33), &input, end, None);
                add(&digest, span(4, 36), &input, end, None);
                add(&digest, span(34, 2), &input, end, None);
                input[4] ^= 1;
                add(&digest, span(2, 34), &input, end, Some(length));
            }
            "certificate" => {
                let end = data.len();
                assert_eq!(length, end as u64 + 2);
                let mut add = |input: &[u8], extent, n, digest: &[u8], want| {
                    let exec = Value::Struct(
                        commitment,
                        vec![
                            empty_root.clone(),
                            word(n),
                            bytes(digest),
                            leaves.clone(),
                            word(1),
                        ],
                    );
                    certificates.push((vec![bytes(input), size(extent), exec], Value::Bool(want)));
                };
                add(&data, end, length, &digest, true);
                add(&data, end, length, &wrong, false);
                add(&data, end, length - 1, &digest, false);
                add(&data, end + 1, length + 1, &digest, false);
                add(&data, 40, 42, &digest, false);
                let mut altered = data.clone();
                altered.extend([2, 1, 0]);
                altered[24..40].fill(0);
                add(&altered, end, length, &digest, true);
                altered[end - 1] ^= 1;
                add(&altered, end, length, &digest, false);
            }
            _ => panic!("unexpected vector"),
        }
    }
    assert_eq!((fees.len(), certificates.len()), (84, 84));
    compare(&vm, "fee_receipt::source_matches", &fees);
    compare(&vm, "certified_outputs::same_executed_wire", &certificates);
}
