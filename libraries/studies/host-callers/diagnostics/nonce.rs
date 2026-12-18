//! Check transaction nonces in all three Norito layouts.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Outcome, Value};
use probe::{bytes, checked, size, ty, word};

fn main() {
    let (mut program, _) = probe::load();
    let layout = ty(&program, "payload::Layout");
    let name = "transaction::optional_nonzero";
    let id = FnId(
        program
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap() as u32,
    );
    let vm = probe::run_examples(&mut program, &["transaction"], (7, 18));
    let (mut count, mut held) = (0, 0);
    let mut check =
        |tag: u32, input: &[u8], at: usize, end: usize, width: usize, expected: Option<u64>| {
            let args = [
                bytes(input),
                size(at),
                size(end),
                Value::Enum(layout, tag),
                size(width),
            ];
            let run = vm
                .run_function(id, &args, &[], &mut std::io::sink())
                .unwrap();
            held += checked(&run, name);
            assert_eq!(
                run.outcome,
                Outcome::Returned(Value::Option(expected.map(|v| Box::new(word(v))))),
                "layout {tag}, input {input:?} [{at},{end}), width {width}"
            );
            count += 1;
        };
    for tag in 0..=2 {
        for (raw, expected) in [
            (&[0][..], Some(0)),
            (&[0, 0], None),
            (&[1], None),
            (&[2], None),
            (&[], None),
        ] {
            check(tag, raw, 0, raw.len(), 4, expected);
        }
        check(tag, &[0], usize::MAX, 0, 4, None);
        check(tag, &[0], 0, usize::MAX, 4, None);
        let option = |body: &[u8]| {
            let mut input = vec![0x42, 0x22, 1];
            if tag == 0 {
                input.extend_from_slice(&(body.len() as u64).to_le_bytes());
            } else {
                input.push(body.len() as u8);
            }
            input.extend_from_slice(body);
            input.push(0x7a);
            input
        };
        for width in 0..=9 {
            let data = option(&[0x11; 9][..width]);
            if width != 4 {
                check(tag, &data, 2, data.len() - 1, 4, None);
            }
        }
        for pos in 0..4 {
            for b in 0..=255 {
                let mut raw = [0u8; 4];
                raw[pos] = b;
                let n = u32::from_le_bytes(raw);
                let data = option(&raw);
                check(
                    tag,
                    &data,
                    2,
                    data.len() - 1,
                    4,
                    (n != 0).then_some(u64::from(n)),
                );
            }
        }
        for value in [0, 1, 0x7fffffff, 0x80000000, 0x12345678, u32::MAX] {
            let data = option(&value.to_le_bytes());
            let expected = (value != 0).then_some(u64::from(value));
            check(tag, &data, 2, data.len() - 1, 4, expected);
            check(tag, &data, 2, data.len(), 4, None);
            for end in 2..data.len() - 1 {
                check(tag, &data, 2, end, 4, None);
            }
        }
        for value in [0, 1, 0x123456789abcdef0, u64::MAX] {
            let data = option(&value.to_le_bytes());
            check(
                tag,
                &data,
                2,
                data.len() - 1,
                8,
                (value != 0).then_some(value),
            );
        }
    }
    println!("{name} matched {count} calls ({held} checks held)");
}
