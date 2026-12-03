//! Whole-frame operations on typed Norito String values.
#[expect(
    dead_code,
    reason = "the String workload uses the timing loop without the CRC microbenchmark"
)]
mod timing;

use norito::{
    core::{
        WireLayout, archived_payload_align, decode_from_bytes, frame_bare_with_header_flags,
        to_bytes_in,
    },
    schema::identity::frame_hash,
};
use std::{ffi::c_void, hint::black_box, ptr::NonNull};
use timing::{compare_size, time};

unsafe extern "C" {
    fn makoto_prepare(data: *const u8, len: usize) -> *mut c_void;
    fn makoto_free(value: *mut c_void);
    fn makoto_encode_prepared(
        out: *mut u8,
        cap: usize,
        schema: *const u8,
        value: *const c_void,
        align: usize,
    ) -> usize;
    fn makoto_string_schema(out: *mut u8);
    fn makoto_encode_text(
        out: *mut u8,
        cap: usize,
        schema: *const u8,
        text: *const u8,
        len: usize,
        align: usize,
    ) -> usize;
    fn makoto_borrow_text(frame: *const u8, len: usize, schema: *const u8, align: usize) -> usize;
}

// The adapter owns a Makoto Text. It holds only validated bytes and their length.
// Every timed call still writes the prefix, copies the bytes and computes the CRC.
struct Prepared(NonNull<c_void>);
impl Prepared {
    fn new(bytes: &[u8]) -> Option<Self> {
        // Makoto takes an owned copy during this call.
        NonNull::new(unsafe { makoto_prepare(bytes.as_ptr(), bytes.len()) }).map(Self)
    }

    fn encode(&self, codec: &TextCodec, out: &mut [u8]) -> usize {
        // The private pointer remains live and read-only throughout encoding.
        unsafe {
            makoto_encode_prepared(
                out.as_mut_ptr(),
                out.len(),
                codec.hash.as_ptr(),
                self.0.as_ptr(),
                codec.align,
            )
        }
    }
}
impl Drop for Prepared {
    fn drop(&mut self) {
        unsafe { makoto_free(self.0.as_ptr()) };
    }
}

struct TextCodec {
    hash: [u8; 16],
    align: usize,
}

impl TextCodec {
    fn new() -> Self {
        let mut hash = [0; 16];
        // The adapter writes exactly 16 bytes into the caller's live destination.
        unsafe { makoto_string_schema(hash.as_mut_ptr()) };
        assert_eq!(hash, frame_hash::<String>());
        assert_eq!(hash, frame_hash::<&str>());
        let align = archived_payload_align::<String>();
        assert_eq!(align, archived_payload_align::<&str>());
        Self { hash, align }
    }

    fn encode(&self, text: &[u8], out: &mut [u8]) -> usize {
        // All slices are initialized, live, and disjoint for the Makoto call.
        unsafe {
            makoto_encode_text(
                out.as_mut_ptr(),
                out.len(),
                self.hash.as_ptr(),
                text.as_ptr(),
                text.len(),
                self.align,
            )
        }
    }

    fn borrow<'a>(&self, frame: &'a [u8]) -> Option<&'a [u8]> {
        // The result is an offset, so Rust also checks its bounds before exposing the slice.
        let start = unsafe {
            makoto_borrow_text(frame.as_ptr(), frame.len(), self.hash.as_ptr(), self.align)
        };
        if start == 0 { None } else { frame.get(start..) }
    }
}

fn corpus(size: usize, multilingual: bool) -> Vec<String> {
    let words = if multilingual {
        "Référence de règlement / 東京支店 / 💴 "
    } else {
        "Settlement reference / Tokyo branch / JPY "
    };
    (0..16)
        .map(|id| {
            let mut text = String::with_capacity(size);
            let prefix = format!("TX-{id:02} ");
            for ch in prefix.chars().chain(words.chars().cycle()) {
                if ch.len_utf8() > size - text.len() {
                    break;
                }
                text.push(ch);
            }
            while text.len() < size {
                text.push(' ');
            }
            text
        })
        .collect()
}

fn preflight(codec: &TextCodec, text: &String) -> Vec<u8> {
    let mut reference = Vec::new();
    to_bytes_in(text, &mut reference).unwrap();
    assert_eq!(reference[5], 0);
    assert_eq!(reference[39], WireLayout::Compact.code());
    let mut observed = vec![0xcd; reference.len()];
    let used = codec.encode(text.as_bytes(), &mut observed);
    assert_eq!(used, reference.len());
    assert_eq!(
        observed, reference,
        "complete header, CRC, length, UTF-8 bytes"
    );
    let prepared = Prepared::new(text.as_bytes()).unwrap();
    let mut actual = vec![0x5a; used + 1];
    assert_eq!(prepared.encode(codec, &mut actual[..used - 1]), 0);
    assert_eq!(prepared.encode(codec, &mut actual[..used]), used);
    assert_eq!(&actual[..used], reference);
    assert_eq!(prepared.encode(codec, &mut actual), used);
    assert_eq!(&actual[..used], reference);
    assert_eq!(actual[used], 0x5a);
    let raw = std::str::from_utf8(text.as_bytes()).unwrap();
    let mut borrowed_write = Vec::new();
    to_bytes_in(&raw, &mut borrowed_write).unwrap();
    assert_eq!(
        borrowed_write, observed,
        "validated raw input emits the same String frame"
    );
    let rust = decode_from_bytes::<&str>(&observed).unwrap();
    assert_eq!(rust, text.as_str());
    let makoto = codec.borrow(&observed).unwrap();
    assert_eq!(makoto, rust.as_bytes());
    assert_eq!(
        makoto.as_ptr(),
        rust.as_ptr(),
        "both readers borrow the identical range"
    );
    assert_eq!(decode_from_bytes::<String>(&observed).unwrap(), *text);
    observed
}

fn check_boundaries(codec: &TextCodec) {
    for text in [
        "".to_owned(),
        "é東京💴".to_owned(),
        "x".repeat(127),
        "x".repeat(128),
    ] {
        preflight(codec, &text);
    }
    // The compact frame includes a 40-byte header and a three-byte length.
    let largest_frame = preflight(codec, &"x".repeat(65_535 - 40 - 3));
    assert_eq!(largest_frame.len(), 65_535);

    // Exercise the native adapter beyond the source language's slice bound.
    preflight(codec, &"x".repeat(65_535));
    assert!(Prepared::new(&vec![b'x'; 65_536]).is_none());
    let mut out = [0; 64];
    assert_eq!(codec.encode(&[0xf0, 0x80, 0x80, 0x80], &mut out), 0);
    assert!(Prepared::new(&[0xf0, 0x80, 0x80, 0x80]).is_none());
    let reject = |frame: &[u8]| {
        assert!(codec.borrow(frame).is_none());
        assert!(decode_from_bytes::<&str>(frame).is_err());
    };
    // Correct CRCs let these cases reach the typed prefix and UTF-8 validators.
    for body in [&[1, 0xff][..], &[2, b'x'], &[0, b'x']] {
        reject(&frame_bare_with_header_flags::<String>(body, WireLayout::Compact.code()).unwrap());
    }
    let good = preflight(codec, &"receipt".to_owned());
    reject(&good[..good.len() - 1]);
    for pos in [6, 31, good.len() - 1] {
        let mut corrupt = good.clone();
        corrupt[pos] ^= 1;
        reject(&corrupt);
    }
}

fn rust_sample(
    count: usize,
    frame_len: usize,
    mut write: impl FnMut(usize, &mut Vec<u8>),
) -> timing::Sample {
    let mut out = Vec::with_capacity(frame_len);
    write(0, &mut out);
    let allocation = (out.as_ptr(), out.capacity());
    let sample = time(count, |i| {
        write(i, &mut out);
        assert_eq!(out.len(), frame_len);
        u64::from(black_box(out.as_slice())[31])
    });
    assert_eq!((out.as_ptr(), out.capacity()), allocation);
    sample
}

fn measure(
    codec: &TextCodec,
    n: usize,
    multilingual: bool,
    samples: usize,
    mib: usize,
    prepared_only: bool,
) {
    let texts = corpus(n, multilingual);
    let frames: Vec<_> = texts.iter().map(|s| preflight(codec, s)).collect();
    let frame_len = frames[0].len();
    let label = if multilingual {
        "multilingual"
    } else {
        "ASCII"
    };
    let raw: Vec<_> = texts.iter().map(|s| s.as_bytes()).collect();
    let mk_sample = |count| {
        let mut out = vec![0; frame_len];
        assert_eq!(codec.encode(raw[0], &mut out), frame_len);
        time(count, |i| {
            let bytes = black_box(raw[i % raw.len()]);
            assert_eq!(codec.encode(bytes, &mut out), frame_len);
            u64::from(black_box(out.as_slice())[31])
        })
    };
    let prepared: Vec<_> = raw.iter().map(|s| Prepared::new(s).unwrap()).collect();
    println!("encode prevalidated on both sides: {label}, {frame_len} wire bytes");
    compare_size(
        n,
        samples,
        mib,
        |count| {
            rust_sample(count, frame_len, |i, out| {
                to_bytes_in(black_box(&texts[i % texts.len()]), out).unwrap();
            })
        },
        |count| {
            let mut out = vec![0; frame_len];
            assert_eq!(prepared[0].encode(codec, &mut out), frame_len);
            time(count, |i| {
                let value = black_box(&prepared[i % prepared.len()]);
                assert_eq!(value.encode(codec, &mut out), frame_len);
                u64::from(black_box(out.as_slice())[31])
            })
        },
    );
    if prepared_only {
        return;
    }
    println!("encode Rust String / Makoto bytes: {label}, {frame_len} wire bytes");
    compare_size(
        n,
        samples,
        mib,
        |count| {
            rust_sample(count, frame_len, |i, out| {
                to_bytes_in(black_box(&texts[i % texts.len()]), out).unwrap();
            })
        },
        mk_sample,
    );
    println!("encode raw UTF-8 bytes on both sides: {label}, {frame_len} wire bytes");
    compare_size(
        n,
        samples,
        mib,
        |count| {
            rust_sample(count, frame_len, |i, out| {
                let text = std::str::from_utf8(black_box(raw[i % raw.len()])).unwrap();
                to_bytes_in(&text, out).unwrap();
            })
        },
        mk_sample,
    );
    println!("borrowed decode: {label}, {frame_len} wire bytes");
    let read_sample = |count, read: &dyn for<'a> Fn(&'a [u8]) -> &'a [u8]| {
        time(count, |i| {
            let frame = black_box(frames[i % frames.len()].as_slice());
            let text = black_box(read(frame));
            u64::from(text[i % n])
        })
    };
    compare_size(
        n,
        samples,
        mib,
        |count| {
            read_sample(count, &|frame| {
                decode_from_bytes::<&str>(frame).unwrap().as_bytes()
            })
        },
        |count| read_sample(count, &|frame| codec.borrow(frame).unwrap()),
    );
}

fn main() {
    timing::prepare_thread();
    let args: Vec<_> = std::env::args().collect();
    let samples: usize = args[1].parse().unwrap();
    let mib: usize = args[2].parse().unwrap();
    let codec = TextCodec::new();
    check_boundaries(&codec);
    println!(
        "{samples} alternating samples, {mib} MiB UTF-8 text per sample, compact String frame"
    );
    println!(
        " bytes iterations   clock Makoto(ns/op)   Rust(ns/op) Makoto(ns/B)   Rust(ns/B)    ratio Makoto-wins paired-saved-ns sum"
    );
    let sweep = args.get(3).is_some_and(|a| a == "--prevalidated-sweep");
    // Include compact prefix transitions, partial CRC blocks and the largest
    // compact String frame that fits the source verifier's slice bound.
    let sizes: &[usize] = if sweep {
        &[
            64, 127, 128, 255, 256, 511, 1023, 4095, 4096, 4097, 16383, 16384, 65492,
        ]
    } else {
        &[64, 4096]
    };
    for mixed in [false, true] {
        for &n in sizes {
            measure(&codec, n, mixed, samples, mib, sweep);
        }
    }
}
