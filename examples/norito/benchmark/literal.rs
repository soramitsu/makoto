//! Compare the two public Norito literal APIs on the same UTF-8 bodies and candidates.
#[expect(
    dead_code,
    reason = "the literal comparison uses the shared clocks and size runner"
)]
mod timing;

use norito::literal;
use std::hint::black_box;
use timing::{compare_size, time};

unsafe extern "C" {
    fn benchmark_format(
        out: *mut u8,
        cap: usize,
        tag: *const u8,
        ntag: usize,
        body: *const u8,
        nbody: usize,
    ) -> usize;
    fn benchmark_parse(tag: *const u8, ntag: usize, data: *const u8, len: usize) -> u64;
}

fn format<'a>(out: &'a mut [u8], tag: &[u8], body: &[u8]) -> Option<&'a [u8]> {
    // All slices are live, initialized and disjoint during the call.
    let len = unsafe {
        benchmark_format(
            out.as_mut_ptr(),
            out.len(),
            tag.as_ptr(),
            tag.len(),
            body.as_ptr(),
            body.len(),
        )
    };
    (len != 0).then(|| &out[..len])
}

fn parse<'a>(tag: &[u8], data: &'a [u8]) -> Option<&'a [u8]> {
    // The Makoto wrapper returns two byte offsets into the borrowed candidate.
    let range = unsafe { benchmark_parse(tag.as_ptr(), tag.len(), data.as_ptr(), data.len()) };
    (range != 0).then(|| &data[(range >> 32) as usize..(range as u32) as usize])
}

fn corpus(size: usize, mixed: bool) -> Vec<String> {
    let chunk = if mixed {
        "東京💴#é: "
    } else {
        "Tokyo#receipt: "
    };
    (0..16)
        .map(|index| {
            let mut text = format!("{index:02X}:");
            while text.len() + chunk.len() <= size {
                text.push_str(chunk);
            }
            while text.len() < size {
                text.push('#');
            }
            text
        })
        .collect()
}

fn check(tag: &str, bodies: &[String], candidates: &[String]) {
    for (body, candidate) in bodies.iter().zip(candidates) {
        let mut out = vec![0xa5; candidate.len()];
        let encoded = format(&mut out, tag.as_bytes(), body.as_bytes()).unwrap();
        assert_eq!(encoded, candidate.as_bytes());
        let decoded = literal::parse(tag, std::str::from_utf8(encoded).unwrap()).unwrap();
        assert_eq!(decoded, body);
        let borrowed = parse(tag.as_bytes(), candidate.as_bytes()).unwrap();
        assert_eq!(borrowed, body.as_bytes());
        assert_eq!(
            borrowed.as_ptr(),
            candidate.as_bytes()[tag.len() + 1..].as_ptr()
        );
        let short = &mut out[..candidate.len() - 1];
        short.fill(0xa5);
        assert!(format(short, tag.as_bytes(), body.as_bytes()).is_none());
        assert!(short.iter().all(|&b| b == 0xa5));
        let mut corrupted = candidate.clone();
        corrupted.pop();
        corrupted.push('G');
        assert!(literal::parse(tag, &corrupted).is_err());
        assert!(parse(tag.as_bytes(), corrupted.as_bytes()).is_none());
    }
    let mut dst = [0; 32];
    assert!(format(&mut dst, tag.as_bytes(), &[0xff]).is_none());
    assert!(parse(b"x", b"x:6#+1FE").is_none());
    assert!(literal::parse("x", "x:6#+1FE").is_err());
}

fn input<const RAW: bool>(text: &str) -> &str {
    if RAW {
        std::str::from_utf8(black_box(text.as_bytes())).unwrap()
    } else {
        black_box(text)
    }
}

fn consume_encoded(bytes: &[u8], index: usize) -> u64 {
    let bytes = black_box(bytes);
    u64::from(bytes[bytes.len() - 1 - (index % 4)]) + u64::from(bytes[index % bytes.len()])
}

fn compare<const RAW: bool>(
    samples: usize,
    mib: usize,
    size: usize,
    tag: &str,
    bodies: &[String],
    candidates: &[String],
) {
    let kind = if RAW {
        "raw byte inputs"
    } else {
        "Rust str inputs"
    };
    println!("format / {kind}");
    compare_size(
        size,
        samples,
        mib,
        |count| {
            time(count, |i| {
                let text = input::<RAW>(&bodies[i % bodies.len()]);
                let encoded = literal::format(black_box(tag), text);
                consume_encoded(encoded.as_bytes(), i)
            })
        },
        |count| {
            // The public Makoto formatter uses caller-owned storage. Establish capacity before timing.
            let mut out = vec![0u8; candidates[0].len()];
            time(count, |i| {
                let body = black_box(bodies[i % bodies.len()].as_bytes());
                let encoded = format(black_box(&mut out), black_box(tag.as_bytes()), body).unwrap();
                consume_encoded(encoded, i)
            })
        },
    );
    println!("parse / {kind}");
    compare_size(
        size,
        samples,
        mib,
        |count| {
            time(count, |i| {
                let candidate = input::<RAW>(&candidates[i % candidates.len()]);
                let body = black_box(
                    literal::parse(black_box(tag), candidate)
                        .unwrap()
                        .as_bytes(),
                );
                u64::from(body[i % body.len()])
            })
        },
        |count| {
            time(count, |i| {
                let candidate = black_box(candidates[i % candidates.len()].as_bytes());
                let body = black_box(parse(black_box(tag.as_bytes()), candidate).unwrap());
                u64::from(body[i % body.len()])
            })
        },
    );
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let samples: usize = args[1].parse().unwrap();
    let mib: usize = args[2].parse().unwrap();
    timing::prepare_thread();
    println!("{samples} alternating samples of {mib} MiB body bytes per implementation");
    println!(
        " bytes iterations   clock Makoto(ns/op)   Rust(ns/op) Makoto(ns/B)   Rust(ns/B)    ratio Makoto-wins paired-saved-ns byte-sum"
    );
    for size in [64, 4096] {
        for (label, tag, mixed) in [("ASCII", "kind", false), ("mixed UTF-8", "印", true)] {
            let bodies = corpus(size, mixed);
            let candidates: Vec<_> = bodies
                .iter()
                .map(|body| literal::format(tag, body))
                .collect();
            check(tag, &bodies, &candidates);
            println!("{size} body bytes / {label}");
            compare::<true>(samples, mib, size, tag, &bodies, &candidates);
            compare::<false>(samples, mib, size, tag, &bodies, &candidates);
        }
    }
}
