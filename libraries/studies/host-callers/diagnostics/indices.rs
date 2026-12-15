//! Check Argon2id reference indices and word access in the linked peer trial.
pub mod probe;
use makoto_core::{FnId, IntTy, Program};
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, size, ty, word};

fn dword(n: u64) -> Value {
    Value::Int(u32::try_from(n).unwrap().into(), IntTy::U32)
}

fn function(program: &Program, name: &str) -> FnId {
    let full = format!("argon2id::{name}");
    FnId(
        program
            .fns
            .iter()
            .position(|f| f.name.to_string() == full)
            .unwrap_or_else(|| panic!("missing {full}")) as u32,
    )
}

fn indices(vm: &Interpreter) {
    let p = vm.program();
    let settings = ty(p, "argon2id::Settings");
    let mut ranks = vec![];
    let mut references = vec![];
    for line in std::io::stdin().lines() {
        let values: Vec<u64> = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        match values.as_slice() {
            &[count, random, expected] => ranks.push((
                vec![size(count as usize), word(random)],
                size(expected as usize),
            )),
            &[lanes, segment, pass, part, lane, index, random, expected] => {
                let params = Value::Struct(
                    settings,
                    vec![size(lanes as usize), size(segment as usize), dword(2)],
                );
                let args = vec![
                    params,
                    dword(pass),
                    size(part as usize),
                    size(lane as usize),
                    size(index as usize),
                    word(random),
                ];
                references.push((args, size(expected as usize)));
            }
            _ => panic!("unexpected Argon2id vector"),
        }
    }
    assert_eq!((ranks.len(), references.len()), (63, 17808));
    for (name, cases) in [("relative_position", ranks), ("ref_index", references)] {
        let id = function(p, name);
        let mut held = 0;
        for (start, batch) in cases.chunks(64).enumerate() {
            let inputs: Vec<_> = batch.iter().map(|(a, _)| (a.clone(), vec![])).collect();
            let runs = vm.run_function_batch(id, &inputs).unwrap();
            assert_eq!(runs.len(), batch.len());
            for (i, (run, (_, expected))) in runs.iter().zip(batch).enumerate() {
                held += checked(run, name);
                assert_eq!(
                    run.outcome,
                    Outcome::Returned(expected.clone()),
                    "{name} case {}",
                    64 * start + i
                );
            }
        }
        println!(
            "argon2id::{name} matched {} cases ({held} checks held)",
            cases.len()
        );
    }
}

fn words(vm: &Interpreter) {
    let mut held = 0;
    let mut calls = 0;
    for n in [
        0u64,
        1,
        255,
        256,
        65535,
        65536,
        0x12345678,
        0xffffffff,
        1 << 32,
        0x123456789abcdef0,
        u64::MAX,
    ] {
        for at in [0, 1, 4, 9, 24] {
            for (name, value, width) in [
                ("write_u32", dword(n & 0xffffffff), 4),
                ("write_word", word(n), 8),
            ] {
                let mut data = [0xa5; 32];
                let raw = n.to_le_bytes();
                for i in 0..width {
                    data[at + i] = !raw[i];
                }
                let run = vm
                    .run_function(
                        function(vm.program(), name),
                        &[bytes(&data), size(at), value],
                        &[],
                        &mut std::io::sink(),
                    )
                    .unwrap();
                held += checked(&run, name);
                calls += 1;
                data[at..at + width].copy_from_slice(&raw[..width]);
                assert_eq!(run.referents[0], Some(bytes(&data)), "{name} offset {at}");
                if width == 8 {
                    let read = vm
                        .run_function(
                            function(vm.program(), "word"),
                            &[bytes(&data), size(at)],
                            &[],
                            &mut std::io::sink(),
                        )
                        .unwrap();
                    held += checked(&read, "word");
                    calls += 1;
                    assert_eq!(read.outcome, Outcome::Returned(word(n)));
                }
            }
        }
    }
    assert_eq!(calls, 165);
    println!("Argon2id word access matched {calls} cases ({held} checks held)");
}

fn main() {
    let (program, peer) = probe::load();
    assert!(peer);
    let vm = Interpreter::new(&program).unwrap();
    indices(&vm);
    words(&vm);
}
