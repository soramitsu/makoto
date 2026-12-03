//! Whole compact Receipt frames with one shared text and changing counters.
#[expect(
    dead_code,
    reason = "this workload uses the common timers without a CRC microbenchmark"
)]
mod timing;
use norito::{
    NoritoDeserialize, NoritoSchema, NoritoSerialize,
    core::{archived_payload_align, to_bytes_in},
    schema::identity::frame_hash,
};
use std::hint::black_box;
use timing::{compare, time};

#[derive(NoritoSerialize)]
struct Receipt<'a> {
    counter: u64,
    text: &'a str,
}

#[derive(Debug, NoritoSchema, NoritoSerialize, NoritoDeserialize)]
#[norito_schema(name = "makoto.benchmark.Receipt")]
struct OwnedReceipt {
    counter: u64,
    text: String,
}

// The borrowed writer is a projection of the declared owned root. A derive
// on the borrowed record would put a lifetime parameter in its nominal name.
impl NoritoSchema for Receipt<'_> {
    fn nominal_name() -> String {
        OwnedReceipt::nominal_name()
    }
    fn static_nominal_name() -> Option<&'static str> {
        OwnedReceipt::static_nominal_name()
    }
}

unsafe extern "C" {
    fn makoto_receipt_batch(
        out: *mut u8,
        cap: usize,
        schema: *const u8,
        text: *const u8,
        len: usize,
        align: usize,
        expected: usize,
        first: u64,
        count: usize,
    ) -> u64;
}

struct Codec {
    hash: [u8; 16],
    align: usize,
    size: usize,
}

impl Codec {
    fn new(text: &str) -> Self {
        let hash = frame_hash::<Receipt>();
        let align = archived_payload_align::<Receipt>();
        assert_eq!(hash, frame_hash::<OwnedReceipt>());
        assert_eq!(align, archived_payload_align::<OwnedReceipt>());
        let wire = norito::to_bytes(&Receipt { counter: 0, text }).unwrap();
        assert_eq!(wire[5], 0);
        assert_eq!(wire[39], norito::core::WireLayout::Compact.code());
        Self {
            hash,
            align,
            size: wire.len(),
        }
    }

    fn makoto(&self, text: &[u8], out: &mut [u8], first: u64, count: usize) -> u64 {
        // Makoto receives ordinary disjoint initialized byte slices and validates the text.
        unsafe {
            makoto_receipt_batch(
                out.as_mut_ptr(),
                out.len(),
                self.hash.as_ptr(),
                text.as_ptr(),
                text.len(),
                self.align,
                self.size,
                first,
                count,
            )
        }
    }

    fn rust(&self, text: &str, out: &mut Vec<u8>, first: u64, count: usize) -> u64 {
        let mut sum = 0u64;
        for n in 0..count {
            let counter = first.wrapping_add(n as u64);
            to_bytes_in(&Receipt { counter, text }, out).unwrap();
            assert_eq!(out.len(), self.size);
            sum = sum.wrapping_add(u64::from(out[31]));
        }
        sum
    }

    fn check(&self, text: &str, batch: usize) {
        let mut actual = vec![0xa5; self.size];
        let mut expected = Vec::with_capacity(self.size);
        // Check every output in the sequence, including an unsigned counter wrap.
        for first in [0, u64::MAX - 1] {
            for count in 1..=batch {
                actual.fill(0xa5);
                let sum = self.makoto(text.as_bytes(), &mut actual, first, count);
                assert_eq!(sum, self.rust(text, &mut expected, first, count));
                assert_eq!(actual, expected);
                let value: OwnedReceipt = norito::decode_from_bytes(&actual).unwrap();
                assert_eq!(value.counter, first.wrapping_add(count as u64 - 1));
                assert_eq!(value.text, text);
            }
        }
        let before = actual.clone();
        assert_eq!(self.makoto(&[0xc1, 0xaf], &mut actual, 0, batch), u64::MAX);
        assert_eq!(before, actual);
        assert_eq!(self.makoto(text.as_bytes(), &mut actual, 0, 0), 0);
        assert_eq!(before, actual);
    }
}

fn text(size: usize, id: usize) -> String {
    let mut out = format!("TX-{id:02} ");
    for ch in "Référence de règlement / 東京支店 / 💴 ".chars().cycle() {
        if ch.len_utf8() > size - out.len() {
            break;
        }
        out.push(ch);
    }
    while out.len() < size {
        out.push(' ');
    }
    out
}

fn measure<const BYTES_PER_BATCH: usize>(n: usize, count: usize, samples: usize, mib: usize) {
    assert_eq!(n * count, BYTES_PER_BATCH);
    let names: Vec<_> = (0..8).map(|i| text(n, i)).collect();
    let raw: Vec<_> = names.iter().map(|s| s.as_bytes()).collect();
    let codec = Codec::new(&names[0]);
    for name in &names {
        codec.check(name, count);
    }
    let mk_sample = |iterations| {
        let mut out = vec![0; codec.size];
        time(iterations, |i| {
            let body = black_box(raw[i % raw.len()]);
            let sum = codec.makoto(body, &mut out, (i * count) as u64, count);
            black_box(out.as_slice());
            assert_ne!(sum, u64::MAX);
            sum
        })
    };
    for raw_input in [true, false] {
        let rust_input = if raw_input { "raw" } else { "prevalidated" };
        println!(
            "{n} UTF-8 bytes, {count} frame(s)/batch, {} bytes/frame, Rust {rust_input}",
            codec.size
        );
        compare::<BYTES_PER_BATCH>(
            samples,
            mib,
            |iterations| {
                let mut out = Vec::with_capacity(codec.size);
                codec.rust(&names[0], &mut out, 0, 1);
                let backing = (out.as_ptr(), out.capacity());
                let sample = time(iterations, |i| {
                    let text = if raw_input {
                        std::str::from_utf8(black_box(raw[i % raw.len()])).unwrap()
                    } else {
                        black_box(names[i % names.len()].as_str())
                    };
                    let sum = codec.rust(text, &mut out, (i * count) as u64, count);
                    black_box(out.as_slice());
                    sum
                });
                assert_eq!((out.as_ptr(), out.capacity()), backing);
                sample
            },
            mk_sample,
        );
    }
}

fn main() {
    timing::prepare_thread();
    let args: Vec<_> = std::env::args().collect();
    let samples: usize = args[1].parse().unwrap();
    let mib: usize = args[2].parse().unwrap();
    println!("{samples} alternating samples of {mib} MiB text; one operation is a complete batch");
    println!(
        " bytes batches     clock  Makoto(ns/batch) Rust(ns/batch) Makoto(ns/B) Rust(ns/B) ratio Makoto-wins paired-saved-ns sum"
    );
    measure::<64>(64, 1, samples, mib);
    measure::<2048>(64, 32, samples, mib);
    measure::<4096>(4096, 1, samples, mib);
    measure::<131072>(4096, 32, samples, mib);
}
