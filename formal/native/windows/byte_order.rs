//! Differential control for the encodings in ByteOrderTests.lean.
//! The Windows jobs execute the actual bytes on the native runner.
use std::arch::asm;

#[inline(never)]
fn reverse(mut x: u64) -> u64 {
    // Both instructions read the low 32 bits and clear the upper half.
    // They have no memory, flags or stack effects.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        asm!(".byte 0x0f, 0xc8", inout("rax") x, options(nomem, nostack, preserves_flags));
        #[cfg(target_arch = "aarch64")]
        asm!(".inst 0x5ac00800", inout("x0") x, options(nomem, nostack, preserves_flags));
    }
    x
}

fn main() {
    let mut checks = 0;
    for port in 0..=u16::MAX {
        let [a, b] = port.to_be_bytes();
        // Each adjacent pair ranges over every possible two-byte sequence.
        // Include high bits to check 32-bit writes zero-extend.
        for [w, x, y, z] in [[a, b, !a, !b], [0, 0, a, b], [a, b, 0, 0]] {
            let arg = u64::from_be_bytes([0xff, 0x80, b, a, w, x, y, z]);
            let expected = u64::from_be_bytes([0, 0, 0, 0, z, y, x, w]);
            assert_eq!(reverse(arg), expected, "input {arg:#018x}");
            checks += 1;
        }
    }
    println!(
        "{} native byte order checks passed on {}",
        checks,
        std::env::consts::ARCH
    );
}
