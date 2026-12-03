//! Differential tests for scalar and vector UTF-8 validation of arbitrary ranges.
unsafe extern "C" {
    fn makoto_valid_utf8(bytes: *const u8, size: usize, start: usize, end: usize) -> i32;
}

fn check(bytes: &[u8], start: usize, end: usize) {
    let expected = bytes
        .get(start..end)
        .is_some_and(|s| std::str::from_utf8(s).is_ok());
    // Makoto checks the given range against the live slice before reading.
    let actual = unsafe { makoto_valid_utf8(bytes.as_ptr(), bytes.len(), start, end) } != 0;
    assert_eq!(actual, expected, "range {start}..{end} of {bytes:02x?}");
}

// Vary the start address independently of the logical lane. The longer spans
// cross several vector loads and the four-vector ASCII prefix scan. Every
// example ends on or near a boundary and every truncated prefix is checked.
fn check_boundaries() -> usize {
    let cases: &[&[u8]] = &[
        b"a",
        &[0xc2, 0x80],
        &[0xdf, 0xbf],
        &[0xe0, 0xa0, 0x80],
        &[0xed, 0x9f, 0xbf],
        &[0xf0, 0x90, 0x80, 0x80],
        &[0xf4, 0x8f, 0xbf, 0xbf],
        &[0x80],
        &[0xc1, 0xbf],
        &[0xe0, 0x9f, 0xbf],
        &[0xed, 0xa0, 0x80],
        &[0xf0, 0x8f, 0xbf, 0xbf],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf5, 0x80, 0x80, 0x80],
        &[0xc2, 0xd0, 0x80],
        &[0xf0, 0x90, 0xc2, 0x80],
        &[0xff],
    ];
    let mut count = 0;
    let mut data = [b'.'; 288];
    for boundary in [16, 32, 48, 64, 80, 128, 192, 256] {
        for start in 0..16 {
            for at in start + boundary - 4..=start + boundary + 2 {
                for value in cases {
                    let end = at + value.len();
                    data[at..end].copy_from_slice(value);
                    for cut in at..=end {
                        check(&data, start, cut);
                        count += 1;
                    }
                    check(&data, start, data.len());
                    count += 1;
                    data[at..end].fill(b'.');
                }
            }
        }
    }
    count
}

fn main() {
    let boundaries = check_boundaries();
    let mut single = [0u8; 4];
    let mut scalars = 0;
    let mut frames = 0;
    let mut data = [b'.'; 40];
    // Force the first loop into the multibyte path at a known position; the
    // next scalar samples every phase relative to this word's first lane.
    data[..2].copy_from_slice("é".as_bytes());
    for code in 0..=0x10ffff {
        let Some(ch) = char::from_u32(code) else {
            continue;
        };
        let value = ch.encode_utf8(&mut single).as_bytes();
        scalars += 1;
        check(value, 0, value.len());
        for phase in 0..8 {
            // The range stays long enough for the word path even when a
            // truncation cuts off the target Unicode scalar.
            let at = 24 + phase;
            let end = at + value.len();
            data[at..end].copy_from_slice(value);
            check(&data, 0, data.len());
            for off in 1..value.len() {
                let saved = data[at + off];
                data[at + off] = 0x7f;
                check(&data, 0, data.len());
                data[at + off] = saved;
                check(&data, 0, at + off);
            }
            data[at..end].fill(b'.');
            frames += 1 + 2 * (value.len() - 1);
        }
    }
    // All lead/second byte combinations, including illegal C0/C1, E0/ED,
    // F0/F4 restrictions and forbidden F5..FF. Complete the declared width
    // where possible so a second-byte failure cannot hide behind truncation.
    let mut pairs = 0;
    for lead in 0u8..=255 {
        let width = match lead {
            0xc0..=0xdf => 2,
            0xe0..=0xef => 3,
            0xf0..=0xff => 4,
            _ => 2,
        };
        for second in 0u8..=255 {
            for phase in 0..8 {
                let at = 16 + phase;
                data[at..at + width].fill(0x80);
                data[at] = lead;
                data[at + 1] = second;
                check(&data, 0, data.len());
                data[at..at + width].fill(b'.');
                pairs += 1;
            }
        }
    }
    // Fuzz arbitrary buffers, nonzero start, empty, reversed and clipped
    // ranges. Include out-of-buffer bounds for the public range validator.
    check(&data, usize::MAX, usize::MAX);
    check(&data, 0, usize::MAX);
    check(&data, usize::MAX, 0);
    let mut seed = 42u64;
    for _ in 0..32_768 {
        for b in &mut data {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *b = seed as u8;
        }
        let start = (seed as usize >> 8) % 42;
        let end = seed as usize % 42;
        check(&data, start, end);
    }
    println!(
        "Passed {scalars} Unicode scalars, {frames} valid/corrupted/truncated phased cases, {pairs} lead/second-byte cases, {boundaries} aligned/misaligned block-boundary cases and 32768 seeded byte ranges"
    );
}
