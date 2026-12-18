//! Compare stock subscription frames and decimal height paths with independent Rust encoders.
pub mod probe;

use makoto_core::FnId;
use makoto_interp::{Outcome, Value};
use probe::{bytes, checked, hex, size, word};

// CRC64-XZ, reflected, one bit at a time, independent of Norito's nibble table.
fn crc64(payload: &[u8]) -> u64 {
    let mut crc = u64::MAX;
    for &byte in payload {
        crc ^= u64::from(byte);
        for _ in 0..8 {
            crc = (crc >> 1)
                ^ if crc & 1 == 0 {
                    0
                } else {
                    0xc96c_5795_d787_0f42
                };
        }
    }
    !crc
}

fn subscription(height: u64) -> Vec<u8> {
    let mut body = vec![8];
    body.extend(height.to_le_bytes());
    let mut frame = b"NRT0\0\0".to_vec();
    frame.extend(hex("efb039bec191d63d3bac6e7a0837350b"));
    frame.push(0);
    frame.extend((body.len() as u64).to_le_bytes());
    frame.extend(crc64(&body).to_le_bytes());
    frame.push(2);
    frame.extend(body);
    assert_eq!(frame.len(), 49);
    frame
}

fn main() {
    assert_eq!(crc64(b"123456789"), 0x995d_c9bb_df19_39fa);
    let (mut program, peer) = probe::load();
    assert!(!peer);
    let vm = probe::run_examples(&mut program, &["torii_http"], (6, 30));
    let heights: Vec<u64> = (0..64)
        .map(|bit| 1u64 << bit)
        .chain((1..=19).flat_map(|i| [10u64.pow(i) - 1, 10u64.pow(i)]))
        .chain([0, u64::MAX, 0x0123_4567_89ab_cdef])
        .collect();
    for (name, path) in [
        ("torii_http::block_subscription", false),
        ("torii_http::height_path", true),
    ] {
        let index = vm
            .program()
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap();
        let mut count = 0;
        let mut held = 0;
        for &height in &heights {
            let base = b"/b/";
            let expected = if path {
                [base.as_slice(), height.to_string().as_bytes()].concat()
            } else {
                subscription(height)
            };
            let n = expected.len();
            // Every shorter capacity for genesis. Check exact fit and an untouched
            // suffix for every height, including the refusal at zero.
            let shorter = if height == 1 { 0..n } else { n - 1..n };
            for cap in shorter.chain([n, n + 5]) {
                let mut out = vec![0xa5; cap];
                let mut args = Vec::new();
                if path {
                    args.push(bytes(base));
                }
                args.extend([word(height), bytes(&out)]);
                let run = vm
                    .run_function(FnId(index as u32), &args, &[], &mut std::io::sink())
                    .unwrap();
                let label = format!("{name}, height {height}, capacity {cap}");
                held += checked(&run, &label);
                let result = (height != 0 && cap >= n).then(|| {
                    out[..n].copy_from_slice(&expected);
                    Box::new(size(n))
                });
                assert_eq!(
                    run.outcome,
                    Outcome::Returned(Value::Option(result)),
                    "{label}"
                );
                assert_eq!(
                    run.referents[args.len() - 1].as_ref(),
                    Some(&bytes(&out)),
                    "{label}"
                );
                count += 1;
            }
        }
        println!("{name} matched {count} calls ({held} checks held)");
    }
}
