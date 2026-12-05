//! Compare borrowed validation of the same prepared, uncompressed dense frames.
#[expect(
    dead_code,
    reason = "the read workload uses the shared timers and excludes the CRC-only workload"
)]
mod timing;

use norito::core::{FixedFrameLayout, WireLayout};
use std::hint::black_box;
use timing::{compare, time};

unsafe extern "C" {
    fn makoto_read_dense(
        data: *const u8,
        used: usize,
        schema: *const u8,
        expected_size: usize,
    ) -> usize;
}

fn open<'a, const N: usize>(frame: &'a [u8], hash: &[u8; 16]) -> Option<&'a [u8]> {
    // Both buffers are live for the call. The Makoto function takes shared
    // slices, and its checked result identifies a suffix of this exact frame.
    let start = unsafe { makoto_read_dense(frame.as_ptr(), frame.len(), hash.as_ptr(), N) };
    (start != 0).then(|| &frame[start..])
}

fn measure<const N: usize>(samples: usize, mib: usize) {
    let layout = FixedFrameLayout::<[u8; N]>::new(N, WireLayout::Dense.code()).unwrap();
    let hash = norito::schema::identity::frame_hash::<[u8; N]>();
    let mut seed = 0x9e3779b97f4a7c15u64;
    let mut frames = Vec::new();
    for _ in 0..16 {
        let mut payload = [0; N];
        for b in &mut payload {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *b = seed as u8;
        }
        let mut bytes = Vec::with_capacity(layout.frame_len());
        layout.write(&mut bytes, &payload).unwrap();
        let expected = layout.payload(&bytes).unwrap();
        let observed = open::<N>(&bytes, &hash).unwrap();
        assert_eq!(expected, payload);
        assert_eq!(observed, expected);
        assert_eq!(observed.as_ptr(), expected.as_ptr());
        frames.push(bytes);
    }

    let reject = |bytes: &[u8]| {
        assert!(layout.payload(bytes).is_err());
        assert!(open::<N>(bytes, &hash).is_none());
    };
    let good = &frames[0];
    reject(&good[..39]);
    reject(&good[..good.len() - 1]);
    // Incorrect magic, major, different layout, schema, compression, length,
    // checksum, flags and payload byte. Keep mutations out of the timed loop.
    for offset in [0, 4, 5, 6, 22, 23, 31, 39, 40, good.len() - 1] {
        let mut bad = good.clone();
        bad[offset] ^= 1;
        reject(&bad);
    }
    let mut extra = good.clone();
    extra.push(0);
    reject(&extra);

    let sample = |count, read: &dyn for<'a> Fn(&'a [u8]) -> &'a [u8]| {
        time(count, |i| {
            let frame = black_box(frames[i % frames.len()].as_slice());
            let payload = black_box(read(frame));
            u64::from(payload[i % N])
        })
    };
    compare::<N>(
        samples,
        mib,
        |count| sample(count, &|frame| layout.payload(frame).unwrap()),
        |count| sample(count, &|frame| open::<N>(frame, &hash).unwrap()),
    );
}

fn main() {
    timing::prepare_thread();
    let args: Vec<_> = std::env::args().collect();
    let samples: usize = args[1].parse().unwrap();
    let mib: usize = args[2].parse().unwrap();
    println!(
        "{samples} alternating samples, {mib} MiB payload per reader per sample, {} CRC selection",
        args[3]
    );
    println!(
        " bytes iterations   clock Makoto(ns/op)   Rust(ns/op) Makoto(ns/B)   Rust(ns/B)    ratio Makoto-wins paired-saved-ns payload-byte-sum"
    );
    measure::<64>(samples, mib);
    measure::<4096>(samples, mib);
}
