//! Single-thread host for two separately compiled portable checksum functions.
mod timing;

unsafe extern "C" {
    fn strict_rust_crc(p: *const u8, n: usize) -> u64;
    fn strict_makoto_crc(p: *const u8, n: usize) -> u64;
}

fn main() {
    timing::prepare_thread();
    let args: Vec<_> = std::env::args().collect();
    let samples: usize = args[1].parse().unwrap();
    let mib: usize = args[2].parse().unwrap();
    let rust = |s: &[u8]| unsafe { strict_rust_crc(s.as_ptr(), s.len()) };
    let makoto = |s: &[u8]| unsafe { strict_makoto_crc(s.as_ptr(), s.len()) };
    assert_eq!(rust(b"123456789"), 0x995dc9bbdf1939fa);
    let bytes: Vec<u8> = (0..4352).map(|i| ((i * 191 + i / 7) & 255) as u8).collect();
    for offset in 0..16 {
        for len in (0..=513).chain([4095, 4096, 4097]) {
            let s = &bytes[offset..offset + len];
            assert_eq!(rust(s), makoto(s));
        }
    }
    println!("{samples} alternating samples, {mib} MiB per checksum implementation per sample");
    println!(
        " bytes iterations   clock Makoto(ns/op)   Rust(ns/op) Makoto(ns/B)   Rust(ns/B)    ratio Makoto-wins paired-saved-ns checksum-sum"
    );
    timing::compare_crc::<64>(samples, mib, rust, makoto);
    timing::compare_crc::<4096>(samples, mib, rust, makoto);
}
