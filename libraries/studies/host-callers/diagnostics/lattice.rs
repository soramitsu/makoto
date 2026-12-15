//! Compare linked ML-KEM, ML-DSA and little-endian polynomial codecs against reference computations.
pub mod probe;
use makoto_core::{FnId, IntTy};
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{byte, bytes, checked, hex, size};

fn coefficients(data: &[u32], ty: IntTy) -> Value {
    assert_eq!(data.len(), 256);
    Value::Array(data.iter().map(|&x| Value::Int(x.into(), ty)).collect())
}

fn words(s: &str) -> Vec<u32> {
    let data = hex(s);
    assert_eq!(data.len(), 1024);
    data.chunks_exact(4)
        .map(|part| u32::from_le_bytes(part.try_into().unwrap()))
        .collect()
}

#[derive(Default)]
struct Cases(std::collections::BTreeMap<String, Vec<Case>>);
struct Case {
    args: Vec<Value>,
    result: Value,
    output: Vec<(usize, Value)>,
}

impl Cases {
    fn add(&mut self, name: &str, args: Vec<Value>, result: Value, output: Vec<(usize, Value)>) {
        self.0.entry(name.into()).or_default().push(Case {
            args,
            result,
            output,
        });
    }
    fn compare(self, vm: &Interpreter) {
        for (name, cases) in self.0 {
            let id = vm
                .program()
                .fns
                .iter()
                .position(|f| f.name.to_string() == name)
                .unwrap_or_else(|| panic!("missing {name}"));
            let mut held = 0;
            for (chunk, batch) in cases.chunks(16).enumerate() {
                let inputs: Vec<_> = batch.iter().map(|c| (c.args.clone(), vec![])).collect();
                let runs = vm.run_function_batch(FnId(id as u32), &inputs).unwrap();
                assert_eq!(runs.len(), batch.len());
                for (i, (run, case)) in runs.iter().zip(batch).enumerate() {
                    let label = format!("{name} case {}", 16 * chunk + i);
                    held += checked(run, &label);
                    assert_eq!(
                        run.outcome,
                        Outcome::Returned(case.result.clone()),
                        "{label}"
                    );
                    for (index, expected) in &case.output {
                        assert_eq!(
                            run.referents[*index].as_ref(),
                            Some(expected),
                            "{label} output {index}"
                        );
                    }
                }
            }
            println!("{name} matched {} cases ({held} checks held)", cases.len());
        }
    }
}

fn packing(cases: &mut Cases, width: u8, raw: &str, encoded: &str) {
    let vals = words(raw);
    let mut packed = hex(encoded);
    assert_eq!(packed.len(), 32 * usize::from(width));
    let polynomial = |v: &[u32]| coefficients(v, IntTy::U16);
    let values = polynomial(&vals);
    let initial = polynomial(&[0x5aa5; 256]);
    let prefix = [0x5a; 3];
    let suffix = [0xa5; 4];
    let mut before = prefix.to_vec();
    before.extend(packed.iter().map(|b| !b));
    before.extend(suffix);
    let mut wire = prefix.to_vec();
    wire.append(&mut packed);
    wire.extend(suffix);
    let data = bytes(&wire);
    let destination = bytes(&before);
    let encode = "polynomial_encoding::encode";
    let decode = "polynomial_encoding::decode";
    let reduced = "polynomial_encoding::decode12_mod_q";
    let offset = size(prefix.len());
    cases.add(
        encode,
        vec![
            values.clone(),
            byte(width),
            destination.clone(),
            offset.clone(),
        ],
        Value::Bool(true),
        vec![(2, data.clone())],
    );
    cases.add(
        decode,
        vec![data.clone(), offset.clone(), byte(width), initial.clone()],
        Value::Bool(true),
        vec![(3, values.clone())],
    );
    if width == 12 {
        let residues: Vec<_> = vals.iter().map(|x| x % 3329).collect();
        cases.add(
            reduced,
            vec![data.clone(), offset.clone(), initial.clone()],
            Value::Bool(true),
            vec![(2, polynomial(&residues))],
        );
    }
    if width < 16 {
        let mut bad = vals.clone();
        bad[255] = 1 << width;
        cases.add(
            encode,
            vec![polynomial(&bad), byte(width), destination.clone(), offset],
            Value::Bool(false),
            vec![(2, destination.clone())],
        );
    }
    for (at, w) in [(8, width), (usize::MAX, width), (0, 0), (0, 17)] {
        cases.add(
            encode,
            vec![values.clone(), byte(w), destination.clone(), size(at)],
            Value::Bool(false),
            vec![(2, destination.clone())],
        );
        cases.add(
            decode,
            vec![data.clone(), size(at), byte(w), initial.clone()],
            Value::Bool(false),
            vec![(3, initial.clone())],
        );
        if w == 12 {
            cases.add(
                reduced,
                vec![data.clone(), size(at), initial.clone()],
                Value::Bool(false),
                vec![(2, initial.clone())],
            );
        }
    }
}

fn known_answer(cases: &mut Cases, op: &str, input: &str, expected: &str) {
    let data = hex(input);
    let output = hex(expected);
    match op {
        "1" => {
            assert_eq!((data.len(), output.len()), (64, 1184));
            cases.add(
                "mlkem768::public_key",
                vec![bytes(&data), complement(&output)],
                Value::Bool(true),
                vec![(1, bytes(&output))],
            );
        }
        "2" => {
            assert_eq!(data.len(), 1216);
            let (pk, message) = data.split_at(1184);
            let (ok, ct, shared) = match output.as_slice() {
                [0] => (false, vec![0xa5; 1088], vec![0x5a; 32]),
                [1, rest @ ..] if rest.len() == 1120 => {
                    (true, rest[..1088].to_vec(), rest[1088..].to_vec())
                }
                _ => panic!("unexpected encapsulation answer"),
            };
            let (before_ct, before_shared) = if ok {
                (complement(&ct), complement(&shared))
            } else {
                (bytes(&ct), bytes(&shared))
            };
            cases.add(
                "mlkem768::encapsulate",
                vec![bytes(pk), bytes(message), before_ct, before_shared],
                Value::Bool(ok),
                vec![(2, bytes(&ct)), (3, bytes(&shared))],
            );
        }
        "3" => {
            assert_eq!((data.len(), output.len()), (1152, 32));
            let (seed, ct) = data.split_at(64);
            cases.add(
                "mlkem768::decapsulate",
                vec![bytes(seed), bytes(ct), complement(&output)],
                Value::Bool(true),
                vec![(2, bytes(&output))],
            );
        }
        _ => panic!("unknown ML-KEM operation"),
    }
}

fn complement(values: &[u8]) -> Value {
    bytes(&values.iter().map(|x| !x).collect::<Vec<_>>())
}

fn signature(cases: &mut Cases, range: bool, answer: &str, key_sig: &str, frame: &str) {
    let key_sig = hex(key_sig);
    assert_eq!(key_sig.len(), 1952 + 3309);
    let (key, sig) = key_sig.split_at(1952);
    let data = hex(frame);
    let n = usize::from(u16::from_le_bytes(data[..2].try_into().unwrap()));
    let (ctx, msg) = data[2..].split_at(n);
    let len = usize::from(u16::from_le_bytes(msg[..2].try_into().unwrap()));
    let msg = &msg[2..];
    assert_eq!(msg.len(), len);
    let mut padded = if range { vec![0x7f; 3] } else { vec![] };
    let start = padded.len();
    padded.extend(msg);
    let end = padded.len();
    padded.extend([0x80; 4]);
    let mut args = vec![bytes(key), bytes(&padded)];
    if range {
        args.push(size(start));
    }
    args.extend([size(end), bytes(ctx), size(n), bytes(sig)]);
    let name = if range {
        "mldsa65::verify_range"
    } else {
        "mldsa65::verify"
    };
    assert!(matches!(answer, "1" | "0"));
    cases.add(name, args, Value::Bool(answer == "1"), vec![]);
}

fn vectors(vm: &Interpreter) {
    let mut cases = Cases::default();
    let mut counts = [0; 9];
    for line in std::io::stdin().lines().map(Result::unwrap) {
        let fields: Vec<_> = line.split_whitespace().collect();
        let [op, parameter, source, target] = fields.as_slice() else {
            panic!("unexpected vector")
        };
        match *op {
            "bits" => {
                packing(&mut cases, parameter.parse().unwrap(), source, target);
                counts[0] += 1;
            }
            "ntt" => {
                let ty = match *parameter {
                    "mlkem768" => IntTy::U16,
                    "mldsa65" => IntTy::U32,
                    _ => panic!("unexpected transform"),
                };
                let raw = coefficients(&words(source), ty);
                let transformed = coefficients(&words(target), ty);
                let name = format!("{parameter}::transform");
                cases.add(
                    &name,
                    vec![raw.clone(), Value::Bool(false)],
                    Value::Unit,
                    vec![(0, transformed.clone())],
                );
                cases.add(
                    &name,
                    vec![transformed, Value::Bool(true)],
                    Value::Unit,
                    vec![(0, raw)],
                );
                counts[1] += 1;
            }
            "compress" | "decompress" => {
                let width = byte(parameter.parse().unwrap());
                cases.add(
                    &format!("mlkem768::{op}"),
                    vec![coefficients(&words(source), IntTy::U16), width],
                    Value::Unit,
                    vec![(0, coefficients(&words(target), IntTy::U16))],
                );
                counts[2 + usize::from(*op == "decompress")] += 1;
            }
            "sig" | "range" => {
                let range = *op == "range";
                signature(&mut cases, range, parameter, source, target);
                counts[7 + usize::from(range)] += 1;
            }
            "kem" => {
                known_answer(&mut cases, parameter, source, target);
                counts[3 + parameter.parse::<usize>().unwrap()] += 1;
            }
            _ => panic!("unexpected vector type"),
        }
    }
    assert_eq!(counts, [16, 4, 42, 6, 3, 8, 4, 16, 2]);
    cases.compare(vm);
}
fn main() {
    let (mut program, peer) = probe::load();
    assert!(peer);
    let selected = ["polynomial_encoding", "mlkem768", "mldsa65"];
    let vm = probe::run_examples(&mut program, &selected, (7, 16));
    vectors(&vm);
}
