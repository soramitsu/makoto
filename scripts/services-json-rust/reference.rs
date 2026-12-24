mod canonical_json;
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
        let Ok(v) = serde_json::from_slice::<Value>(doc) else {
            writeln!(out, "err")?;
            continue;
        };
        let mut kasumi = Vec::new();
        let mut writer = serde_json::Serializer::new(&mut kasumi);
        canonical_json::serialize(&v, &mut writer)?;
        write!(out, "ok")?;
        for bytes in [
            Some(kasumi),
            canonical_json(&v).ok(),
            canonical_json_string(&v).ok().map(String::into_bytes),
        ] {
            write!(out, " ")?;
            if let Some(bytes) = bytes {
                for byte in bytes {
                    write!(out, "{byte:02x}")?;
                }
            } else {
                write!(out, "err")?;
            }
        }
        writeln!(out)?;
    }
    out.flush()
}
