//! Independent corpus from the Rust crate versions used directly by Iroha.
use base64::Engine;
use base64::engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD};

fn emit(bytes: &[u8]) {
    for byte in bytes {
        print!("{byte} ");
    }
    println!();
}

fn main() {
    let bytes: Vec<u8> = (0..=u8::MAX).collect();
    emit(hex::encode(&bytes).as_bytes());
    emit(hex::encode_upper(&bytes).as_bytes());
    emit(STANDARD.encode(&bytes).as_bytes());
    emit(URL_SAFE_NO_PAD.encode(&bytes).as_bytes());
    let masks: Vec<_> = bytes
        .iter()
        .map(|&b| {
            u8::from(hex::decode([b, b]).is_ok())
                | u8::from(STANDARD.decode([b, b'A', b'=', b'=']).is_ok()) << 1
                | u8::from(URL_SAFE_NO_PAD.decode([b, b'A']).is_ok()) << 2
                | u8::from(STANDARD.decode([b'A', b, b'=', b'=']).is_ok()) << 3
                | u8::from(URL_SAFE_NO_PAD.decode([b'A', b]).is_ok()) << 4
        })
        .collect();
    emit(&masks);
    let whole = adler2::adler32_slice(&bytes);
    let mut twice = adler2::Adler32::from_checksum(whole);
    twice.write_slice(&bytes);
    let mut resumed = adler2::Adler32::from_checksum(u32::MAX);
    resumed.write_slice(&bytes);
    println!("{whole} {} {}", twice.checksum(), resumed.checksum());
}
