//! Independent streaming and derive-key prefixes, using the pinned blake3 crate.
fn main() {
    let data: Vec<_> = (0usize..=4096).map(|i| (i * 157 + i / 13) as u8).collect();
    let context = "時系列/例2026";
    for (mode, stream) in [
        blake3::Hasher::new(),
        blake3::Hasher::new_derive_key(""),
        blake3::Hasher::new_derive_key(context),
    ]
    .into_iter()
    .enumerate()
    {
        for n in [
            0, 1, 31, 63, 64, 65, 256, 1023, 1024, 1025, 2048, 2049, 3072, 3073, 4096, 4097,
        ] {
            let mut h = stream.clone();
            h.update(&data[..n]);
            let mut out = [0u8; 193];
            h.finalize_xof().fill(&mut out);
            println!(
                "{mode} {n} {}",
                out.iter().map(|v| format!("{v:02x}")).collect::<String>()
            );
        }
    }
}
