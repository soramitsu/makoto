//! Toolchain discovery and canonical A2 decoding for the two concrete Norito heap proofs.
use makoto_base::Digest;
use saniwa::{Evidence, Toolchain};
use std::path::Path;

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [mode] if mode == "tools" => {
            let tool = Toolchain::locate().map_err(|e| format!("{e:?}"))?;
            println!(
                "{}",
                serde_json::json!({
                    "lean": tool.lean(), "kernel": tool.kernel_lib(), "exporter": tool.exporter(),
                    "kernel_identity": tool.kernel_digest(), "distribution": tool.release_archive_sha256(),
                })
            );
        }
        [mode, base, id, goal, path] if mode == "decode" => {
            let bytes = saniwa::evidence_bytes(Path::new(path)).map_err(|e| format!("{e:?}"))?;
            let parse = |value: &str| value.parse::<Digest>().map_err(|e| format!("{e:?}"));
            let object = Evidence::decode_bound(&bytes, parse(base)?, id, parse(goal)?)
                .map_err(|e| format!("{e:?}"))?;
            if object.encode().map_err(|e| format!("{e:?}"))? != bytes {
                return Err("noncanonical concrete evidence".into());
            }
            println!(
                "{}",
                serde_json::json!({"auxiliary_declarations":object.decls.len(), "expression_nodes":object.exprs.len()})
            );
        }
        _ => return Err("expected tools or decode BASE ID GOAL EVIDENCE".into()),
    }
    Ok(())
}
