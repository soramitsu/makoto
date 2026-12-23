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
    payloads.update({key: data for key, (data, _, _) in schema.services_cases(names, tags).items()})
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


def check_binding(profile, base, goal, cert):
    if (not identity.matches_profile(profile, cert)
            or (cert["base"], cert["id"], cert["goal"]) != (base, goal["id"], goal["goal"])):
        raise ValueError(f'{goal["id"]} has an incompatible certificate identity')


def binding_controls(fixtures):
    # Wire validity alone does not imply that a witness belongs at this
    # occurrence. Test the two versions and each prepared subprofile separately.
    for name in ("direct", "v4-raw", "v4-prepare", "v4-contiguous", "v4-push", "v4-host", "v4-crypto", "v4-constructor", "v4-data", "v4-records",
                 "v4-finite", "v4-equality", "v4-sequences", "v4-contracts", "v4-models", "v4-symbolic", "v4-closed_store", "v4-record_paths", "v4-structural_wf",
                 "v4-fold_step", "v4-map_cancel", "v4-map_updates", "v4-record_concat", "v4-joined_reads",
                 "v4-branch_reads", "v4-vector_slice", "v4-field_slice",
                 "v4-frame_reads", "v4-big_integers",
                 "v4-signed_ranges", "v4-offset_frames"):
        cert = json.loads(fixtures[name].read_bytes())
        profile = identity.PROFILE if name == "direct" else identity.PROFILE_4
        goal = {"id": cert["id"], "goal": cert["goal"]}
        check_binding(profile, cert["base"], goal, cert)
        other = identity.PROFILE_4 if profile == identity.PROFILE else identity.PROFILE
        for changed in (dict(cert, id="other"), dict(cert, base=cert["goal"]),
                        dict(cert, goal=cert["base"]), dict(cert, profile=other),
                        dict(cert, prepared=False), dict(cert, profile=identity.CONTIGUOUS, prepared=False)):
            try:
                check_binding(profile, cert["base"], goal, changed)
            except ValueError:
                continue
            raise ValueError(f"{name}: mismatched identity accepted")


def archive_evidence(archive, work):
    ofuda = json.loads(archive.read_bytes())
    identity.native_rules(ofuda["toolchain"])
    paths = []
    seen = set()
    for goal in ofuda["obligations"]:
        if goal["id"] in seen:
            raise ValueError(f'duplicate obligation {goal["id"]}')
        seen.add(goal["id"])
        if goal["status"] != "proved":
            raise ValueError(f'{goal["id"]} has no accepted witness')
        p = archive.with_suffix(".evidence") / identity.file_key(goal["evidence"])
        with p.open("rb") as stream:
            data = stream.read((1 << 20) + 1)
        if len(data) > 1 << 20 or identity.tagged("evidence", data) != goal["evidence"]:
            raise ValueError(f'{goal["id"]} has incorrect evidence bytes')
        check_binding(ofuda["toolchain"]["saniwa_profile"], ofuda["base"], goal, json.loads(data))
        # Feed both readers exactly the bytes just authenticated, even if the
        # package is rebuilt concurrently.
        snapshot = work / ("released-" + p.name)
        snapshot.write_bytes(data)
        paths.append(snapshot)
    return paths


def compare(work, archives, lean_path):
    schema.source_writer()
    schema.contract_projections()
    _, items, selectors, tags = schema.extract(schema.MODULE.read_text(), schema.DERIVATION.read_text())
    exe = rust_reader(work, items)
    fixtures = samples(work, selectors, tags, items[-1].split('"')[1])
    paths = list(fixtures.values())
    binding_controls(fixtures)
    released = [p for a in archives for p in archive_evidence(a, work)]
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
    for name in ("direct", "wire-steps", "escaped-name", "max-i64", "exists-min",
                 "v4-raw", "v4-prepare", "v4-contiguous", "v4-push", "v4-host", "v4-constructor", "v4-data", "v4-records",
                 "v4-crypto", "v4-crypto-tree", "v4-crypto-pruned", "v4-crypto-parts",
                 "v4-finite", "v4-equality", "v4-equality-tree", "v4-equality-pruned", "v4-equality-parts",
                 "v4-sequences", "v4-sequences-tree", "v4-sequences-pruned", "v4-sequences-parts",
                 "v4-closed_store", "v4-closed_store-tree", "v4-closed_store-pruned", "v4-closed_store-parts",
                 "v4-record_paths", "v4-record_paths-tree", "v4-record_paths-pruned", "v4-record_paths-parts",
                 "v4-structural_wf", "v4-structural_wf-tree", "v4-structural_wf-pruned", "v4-structural_wf-parts",
                 "v4-fold_step", "v4-fold_step-tree", "v4-fold_step-pruned", "v4-fold_step-parts",
                 "v4-map_cancel", "v4-map_cancel-tree", "v4-map_cancel-pruned", "v4-map_cancel-parts",
                 "v4-map_updates", "v4-map_updates-tree", "v4-map_updates-pruned", "v4-map_updates-parts",
                 "v4-contracts", "v4-contracts-tree", "v4-contracts-pruned", "v4-contracts-parts",
                 "v4-models", "v4-models-tree", "v4-models-pruned", "v4-models-parts",
                 "v4-symbolic", "v4-symbolic-tree", "v4-symbolic-pruned", "v4-symbolic-parts",
                 "v4-record_concat", "v4-record_concat-tree", "v4-record_concat-pruned", "v4-record_concat-parts",
                 "v4-joined_reads", "v4-joined_reads-tree", "v4-joined_reads-pruned", "v4-joined_reads-parts",
                 "v4-branch_reads", "v4-branch_reads-tree", "v4-branch_reads-pruned", "v4-branch_reads-parts",
                 "v4-vector_slice", "v4-vector_slice-tree", "v4-vector_slice-pruned", "v4-vector_slice-parts",
                 "v4-field_slice", "v4-field_slice-tree", "v4-field_slice-pruned", "v4-field_slice-parts",
                 "v4-frame_reads", "v4-frame_reads-tree", "v4-frame_reads-pruned", "v4-frame_reads-parts",
                 "v4-big_integers", "v4-big_integers-tree", "v4-big_integers-pruned", "v4-big_integers-parts",
                 "v4-signed_ranges", "v4-signed_ranges-tree", "v4-signed_ranges-pruned", "v4-signed_ranges-parts",
                 "v4-offset_frames", "v4-offset_frames-tree", "v4-offset_frames-pruned", "v4-offset_frames-parts",
                 "v4-prepare-pruned", "v4-contiguous-tree"):
        if verdicts[name] != "true":
            raise ValueError(f"canonical fixture refused: {name}")
    for name in ("duplicate", "unknown-field", "bad-utf8", "empty-steps", "above-signed", "trailing",
                 "isolated-surrogate", "huge-exponent", "zero-fraction", "negative-split", "wrong-depth",
                 "invalid-pair", "exists-underflow", "too-long", "extra-close", "second-certificate",
                 "truncated-utf8-suffix", "v4-explicit-false", "v4-integer"):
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
