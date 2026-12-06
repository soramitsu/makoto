"""Compare the canonical certificate reader with the production serde schema, including released evidence."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import evidence_decoder as schema
import receipt_identity as identity


RUST = """
use makoto_base::{to_canonical, Digest};
use serde::{Serialize, Deserialize};
mod derivation { use super::*; STEPS }
DECLS
fn main() {
    let index = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let files: Vec<std::path::PathBuf> = serde_json::from_slice(&index).unwrap();
    for file in files {
        let bytes = std::fs::read(file).unwrap();
        let read = bytes.len() <= MAX_EVIDENCE_BYTES && serde_json::from_slice::<Certificate>(&bytes)
            .ok().and_then(|c| c.encode().ok()).as_deref() == Some(bytes.as_slice());
        println!("{}", read);
    }
}
"""

LEAN = """
import Lean.Data.Json.Parser
import audit.NativeProof.EvidenceRead
open NativeProof

def main (args : List String) : IO Unit := do
  let [index] := args | throw (IO.userError "expected an index")
  let paths ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile index))
  for item in (← IO.ofExcept paths.getArr?) do
    let bytes ← IO.FS.readBinFile (← IO.ofExcept item.getStr?)
    let ok := bytes.size ≤ EvidenceSource.byteLimit && (EvidenceRead.read bytes.toList).isSome
    IO.println (toString ok)
"""


def rust_reader(work, items):
    selectors, steps, cert, encode, _, _, limit, _ = items
    dependencies = schema.rust_dependencies()
    src = work / "reader.rs"
    src.write_text(RUST.replace("STEPS", steps).replace("DECLS", "\n".join([limit, selectors, cert, encode])))
    exe = work / "reader"
    compile_args = ["rustc", "--edition=2021", str(src), "-L", f"dependency={dependencies['serde'].parent}"]
    for lib in ("serde", "serde_json", "makoto_base"):
        compile_args.extend(["--extern", f"{lib}={dependencies[lib]}"])
    subprocess.run([*compile_args, "-o", exe], cwd=schema.ROOT, check=True)
    return exe


def samples(work, names, tags, profile):
    payloads = {key: data for key, (data, _, _) in schema.payloads(names, tags, profile).items()}
    original = json.loads(payloads["direct"])
    payloads["escaped-name"] = identity.canonical(dict(original, id='λ\\\t\n\r\b\f\x00\x1f"ß/'))
    payloads["isolated-surrogate"] = payloads["direct"].replace("λ".encode(), br"\ud800")
    payloads["huge-exponent"] = payloads["direct"].replace(b"[17]", b"[1e1000000000]")
    payloads["zero-fraction"] = payloads["direct"].replace(b"[17]", b"[17.0]")
    payloads["invalid-pair"] = identity.canonical(dict(original, steps=[{"specialize": [0, 1, 2]}]))
    payloads["negative-split"] = identity.canonical(dict(original, steps=[{"split": -1}]))
    payloads["exists-min"] = identity.canonical(dict(original, steps=[{"exists": -32768}]))
    payloads["exists-underflow"] = identity.canonical(dict(original, steps=[{"exists": -32769}]))
    payloads["wrong-depth"] = identity.canonical(dict(original, weights=[[[[17]]]]))
    # A complete encoded object is prefix-free, including before another
    # object, an extra closing delimiter or an invalid Unicode continuation.
    payloads["extra-close"] = payloads["direct"] + b"}"
    payloads["second-certificate"] = payloads["direct"] + payloads["direct"]
    payloads["truncated-utf8-suffix"] = payloads["direct"] + bytes([0xf0, 0x9f])
    for name, data in payloads.items():
        (work / name).write_bytes(data)
    return {name: work / name for name in payloads}


def archive_evidence(archive):
    ofuda = json.loads(archive.read_bytes())
    if ofuda["toolchain"]["saniwa_profile"] != identity.PROFILE:
        raise ValueError(f"{archive} uses a different profile")
    paths = []
    for goal in ofuda["obligations"]:
        if goal["status"] != "proved":
            raise ValueError(f'{goal["id"]} has no accepted witness')
        p = archive.with_suffix(".evidence") / identity.file_key(goal["evidence"])
        if identity.tagged("evidence", p.read_bytes()) != goal["evidence"]:
            raise ValueError(f'{goal["id"]} has incorrect evidence bytes')
        paths.append(p)
    return paths


def compare(work, archives, lean_path):
    schema.source_writer()
    _, items, selectors, tags = schema.extract(schema.MODULE.read_text(), schema.DERIVATION.read_text())
    exe = rust_reader(work, items)
    fixtures = samples(work, selectors, tags, items[-1].split('"')[1])
    paths = list(fixtures.values())
    released = [p for a in archives for p in archive_evidence(a)]
    paths.extend(released)
    index = work / "files.json"
    index.write_text(json.dumps([str(p) for p in paths]))
    lean_file = work / "Reader.lean"
    lean_file.write_text(LEAN)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lean_path), os.environ.get("LEAN_PATH", "")]))
    lean = Path(subprocess.check_output(["lake", "env", "which", "lean"], cwd=schema.HERE.parents[1], text=True).strip())
    actual = subprocess.check_output([exe, index], text=True).splitlines()
    reference = subprocess.check_output([lean, "-DwarningAsError=true", "--run", lean_file, index],
                                        cwd=work, env=env, text=True).splitlines()
    if len(paths) != len(reference) or len(actual) != len(paths):
        raise ValueError("incomplete reader output")
    for p, a, b in zip(paths, actual, reference, strict=True):
        if a != b:
            raise ValueError(f"reader disagreement for {p}: Rust {a}, Lean {b}")
    verdicts = dict(zip(fixtures, reference[:len(fixtures)], strict=True))
    for name in ("direct", "wire-steps", "escaped-name", "max-i64", "exists-min"):
        if verdicts[name] != "true":
            raise ValueError(f"canonical fixture refused: {name}")
    for name in ("duplicate", "unknown-field", "bad-utf8", "empty-steps", "above-signed", "trailing",
                 "isolated-surrogate", "huge-exponent", "zero-fraction", "negative-split", "wrong-depth",
                 "invalid-pair", "exists-underflow", "too-long", "extra-close", "second-certificate",
                 "truncated-utf8-suffix"):
        if verdicts[name] != "false":
            raise ValueError(f"invalid encoding accepted: {name}")
    for p, result in zip(released, reference[len(fixtures):], strict=True):
        if result != "true":
            raise ValueError(f"released evidence refused: {p}")
    print(f"Both typed readers agreed on {len(fixtures)} controls and accepted {len(released)} released certificates.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ofuda", type=Path, action="append", default=[])
    parser.add_argument("--lean-path", type=Path, default=schema.HERE.parents[1] / ".lake/build/lib/lean")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-evidence-read-") as tmp:
        compare(Path(tmp), [p.resolve(strict=True) for p in args.ofuda], args.lean_path.resolve())


if __name__ == "__main__":
    main()
