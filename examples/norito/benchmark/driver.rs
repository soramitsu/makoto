//! Steady-state frame-writing comparison. Both writers run from the same host loop.
mod timing;
use std::hint::black_box;
use timing::{Sample, compare, compare_crc, time};

use norito::core::{FixedFrameLayout, WireLayout};

unsafe extern "C" {
    fn makoto_portable_crc(data: *const u8, size: usize) -> u64;
    fn makoto_dense_frame(
        out: *mut u8,
        cap: u64,
        hash: *const u8,
        data: *const u8,
        size: u64,
    ) -> u64;
}

fn sample<const N: usize>(iterations: usize, mut encode: impl FnMut(&[u8], &mut [u8])) -> Sample {
    let mut data = [0x5au8; N];
    let mut out = vec![0; N + 40];
    time(iterations, |i| {
        data[..8].copy_from_slice(&(i as u64).to_le_bytes());
        encode(black_box(&data), &mut out);
        u64::from(black_box(out.as_slice())[31])
    })
}

fn measure<const N: usize>(samples: usize, mib: usize) {
    let layout = FixedFrameLayout::<[u8; N]>::new(N, WireLayout::Dense.code()).unwrap();
    let hash = norito::schema::identity::frame_hash::<[u8; N]>();
    let rust = |data: &[u8], mut out: &mut [u8]| layout.write(&mut out, data).unwrap();
    let makoto = |data: &[u8], out: &mut [u8]| {
        // Each buffer remains live and disjoint for the duration of the checked
        // Makoto call. The generated writer only reads the schema and payload.
        let used = unsafe {
            makoto_dense_frame(
                out.as_mut_ptr(),
                out.len() as u64,
                hash.as_ptr(),
                data.as_ptr(),
                data.len() as u64,
            )
        };
        assert_eq!(used, out.len() as u64);
    };

    let mut data = [0x5au8; N];
    let mut expected = vec![0; layout.frame_len()];
    let mut observed = vec![0; layout.frame_len()];
    let mut seed = 0x9e3779b97f4a7c15u64;
    for _ in 0..8 {
        // Compare whole outputs on varied contents before the timed workload.
        observed.fill(0xff);
        expected.fill(0);
        rust(&data, &mut expected);
        makoto(&data, &mut observed);
        assert_eq!(observed, expected);
        assert_eq!(layout.payload(&observed).unwrap(), &data);
        assert_eq!(norito::crc64_fallback(&data), unsafe {
            makoto_portable_crc(data.as_ptr(), data.len())
        });
        for byte in &mut data {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *byte = seed as u8;
        }
    }
    compare::<N>(
        samples,
        mib,
        |count| sample::<N>(count, rust),
        |count| sample::<N>(count, makoto),
    );
}

fn main() {
    timing::prepare_thread();
    let args: Vec<_> = std::env::args().collect();
    let samples: usize = args[1].parse().unwrap();
    let mib: usize = args[2].parse().unwrap();
    println!("{samples} alternating samples, {mib} MiB payload per writer per sample");
    println!(
        " bytes iterations   clock Makoto(ns/op)   Rust(ns/op) Makoto(ns/B)   Rust(ns/B)    ratio Makoto-wins paired-saved-ns checksum-sum"
    );
    println!("Dense frame, {} CRC selection", args[3]);
    measure::<64>(samples, mib);
    measure::<4096>(samples, mib);
    println!("Portable CRC64-XZ only, one thread, no carry-less multiply");
    let makoto = |s: &[u8]| unsafe { makoto_portable_crc(s.as_ptr(), s.len()) };
    compare_crc::<64>(samples, mib, norito::crc64_fallback, makoto);
    compare_crc::<4096>(samples, mib, norito::crc64_fallback, makoto);
}
