// Only the typed wire boundary and canonical writer are under comparison.
include!("niue.rs");
use std::io::{self, Read, Write};

fn main() -> io::Result<()> {
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    let mut data = input.as_slice();
    let mut out = io::BufWriter::new(io::stdout().lock());
    while !data.is_empty() {
        let mut size = [0; 4];
        data.read_exact(&mut size)?;
        let doc = data.split_off(..u32::from_be_bytes(size) as usize).unwrap();
        let Ok(receipt) = serde_json::from_slice::<BrowserFeeVerificationReceiptV1>(doc) else {
            writeln!(out, "read")?;
            continue;
        };
        match canonical_json(&receipt.payload) {
            Ok(bytes) => {
                write!(out, "ok ")?;
                for byte in bytes {
                    write!(out, "{byte:02x}")?;
                }
                writeln!(out)?;
            }
            Err(error) if error == "receipt JSON requires exact browser-safe integer numbers" => {
                writeln!(out, "range")?;
            }
            Err(error) => panic!("unexpected canonicalization error {error}"),
        }
    }
    out.flush()
}
