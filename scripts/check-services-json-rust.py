#!/usr/bin/env python3
"""Compare the checked Makoto driver to the pinned Rust JSON writers.

Read Git objects without changing either service checkout. Compile only
the vendored serde_json, the Kasumi literal writer and the two Niue writer
functions. This exercises serde_json::Value inputs, not typed HTTP requests.
"""
import argparse
from collections import Counter
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = ROOT / "scripts/services-json-rust"
SOURCE = ROOT / "libraries/serde_json"
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(SOURCE / "conformance"))
from libraries.studies.qualification import isolated_env, require
import compare as corpus

KASUMI = "ec0e5db0e5dd518a8ec1c07af0ed85ce971c0381"
NIUE = "d3111b81cc2aa89971a3d8c3c46c50969dfada85"
INPUTS = "02f89aecd9390783db1a9387088b2f06b0594034d8438158540ccbf6069ad523"
# Pin the exact differences. A change in either direction needs inspection.
DIFFERENCES = "dd8db3ff0b93f4edc61bc6deae8437a3e83ca7b01a5f25f2a9cb170115eaca37"
NAMES = ("parse", "kasumi", "receipt", "audit")
REASONS = {13: "range", 14: "float", 15: "duplicate"}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def function(source, signature):
    start = "\n" + signature
    require(source.count(start) == 1, "missing or ambiguous " + signature)
    pos = source.index(start)
    # Each pinned definition has one closing brace at column zero.
    return source[pos:source.index("\n}", pos)+2] + "\n"


def build_reference(work, kasumi, niue, *, typed_receipt=False):
    src = work / "src"
    src.mkdir(parents=True)
    data = git(kasumi, "archive", "--format=tar", KASUMI,
               "vendor/serde_json-1.0.151", "crates/kasumi-types/src/canonical_json.rs")
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(work, filter="data")
    shutil.copyfile(work / "crates/kasumi-types/src/canonical_json.rs", src / "canonical_json.rs")
    receipt = git(niue, "show", NIUE + ":niue-core/src/validation_fee_browser_receipt.rs").decode()
    if typed_receipt:
        marker = ("#[derive(Debug, Clone, Serialize, Deserialize)]\n"
                  "#[serde(deny_unknown_fields)]\npub struct BrowserFeeVerificationPayloadV1")
        types = receipt[receipt.index(marker):receipt.index("\npub fn lower_hash")]
        require(types.count("#[serde(deny_unknown_fields)]") == 2
                and types.count("pub struct BrowserFeeVerificationReceiptV1") == 1,
                "changed Niue receipt types")
        source = ("use serde::{Deserialize, Serialize};\n" + types + "\n"
                  + function(receipt, "pub fn canonical_json<"))
    else:
        audit = git(niue, "show", NIUE + ":niue-core/src/audit/mod.rs").decode()
        source = ("use serde::Serialize;\nuse serde_json::Value;\n"
                  + function(receipt, "pub fn canonical_json<")
                  + function(audit, "pub fn canonicalize_value(")
                  + function(audit, "fn canonical_json_string<"))
    (src / "niue.rs").write_text(source)
    shutil.copyfile(SUPPORT / ("receipt.rs" if typed_receipt else "reference.rs"), src / "main.rs")
    shutil.copyfile(SUPPORT / "Cargo.toml.in", work / "Cargo.toml")
    shutil.copyfile(SUPPORT / "reference.lock", work / "Cargo.lock")
    flags = ["--features", "receipt"] if typed_receipt else []
    subprocess.run(["cargo", "build", "--locked", "--offline", *flags], check=True, cwd=work,
                   env=dict(os.environ, CARGO_TARGET_DIR=str(work / "target")))
    return work / "target/debug/json-reference"


def build_makoto(work, tool, *, receipt_driver=None):
    pkg = work / "serde_json"
    app = pkg / "conformance"
    for source, target in ((SOURCE, pkg), (SOURCE / "conformance", app)):
        target.mkdir()
        shutil.copyfile(source / "Kamotsu.toml", target / "Kamotsu.toml")
        shutil.copytree(source / "src", target / "src")
    if receipt_driver is not None:
        path = app / "src/main.mkt"
        main = path.read_text()
        anchor = "                        if op == 118 {"
        require(main.count(anchor) == 1, "changed conformance driver dispatch")
        dispatch = "                        if op == 116 { op_receipt(&data[0..n], root); }\n"
        path.write_text(main.replace(anchor, dispatch + anchor) + "\n" + receipt_driver)
    env = isolated_env(work)
    subprocess.run([tool, "--package", app, "build"], check=True, cwd=app, env=env)
    return app / "target/debug/json_vectors"


def compare(docs, rust, native):
    require(len(rust) == len(docs) and len(native) == 3*len(docs), "wrong response count")
    counts = {name: Counter() for name in NAMES}
    differences = []
    for i, ((label, doc), line) in enumerate(zip(docs, rust, strict=True)):
        if line == "err":
            expected = ["err"] * 4
        else:
            require(re.fullmatch(r"ok (?:[0-9a-f]{2})+ (err|(?:[0-9a-f]{2})+) (err|(?:[0-9a-f]{2})+)", line),
                    f"malformed Rust output at {i}")
            expected = line.split()
        valid, canonical, receipt = native[3*i:3*i+3]
        for mode, row, wanted in zip(NAMES, [valid, canonical, receipt, canonical], expected, strict=True):
            err = re.fullmatch(r"err ([1-9][0-9]*) (0|[1-9][0-9]*)", row)
            if err:
                # This driver calls json_scan::parse or json_canon::canonical.
                # Buffer failures cannot count as agreement on invalid JSON.
                kind = int(err[1])
                require(1 <= kind <= 10 or (mode != "parse" and kind in REASONS),
                        f"unexpected {mode} error kind at {i}")
                require(int(err[2]) <= len(doc), f"invalid error offset at {i}")
                got = "err"
            elif mode == "parse":
                require(row == "ok", f"invalid validation result at {i}")
                got = row
            else:
                success = re.fullmatch(r"ok ((?:[0-9a-f]{2})+) ICLV([Ss])", row)
                require(success, f"invalid canonical output at {i}")
                got = success[1]
                require((success[2] == "S") == (bytes.fromhex(got) == doc),
                        f"incorrect canonical input flag at {i}")
            if got == wanted:
                counts[mode]["both_refuse" if got == "err" else "agree"] += 1
                continue
            require(err and mode != "parse" and wanted != "err" and int(err[1]) in REASONS,
                    f"unexpected {mode} disagreement at {i} ({label})")
            reason = REASONS[int(err[1])]
            counts[mode][reason] += 1
            differences.append(dict(index=i, label=label, mode=mode, reason=reason, offset=int(err[2]),
                                    input_sha256=sha256(doc).hexdigest(),
                                    rust_sha256=sha256(bytes.fromhex(wanted)).hexdigest()))
    return counts, differences


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    parser.add_argument("--kasumi", type=Path, default=ROOT.parent / "kasumi")
    parser.add_argument("--niue-payments", type=Path, default=ROOT.parent / "niue-payments")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--require-parity", action="store_true",
                        help="also fail on the recorded differences")
    args = parser.parse_args()
    docs = list(corpus.handwritten()) + list(corpus.generated(600, 8259))
    payload = b"".join(struct.pack(">I", len(doc)) + doc for _, doc in docs)
    require(len(docs) == 1259 and sha256(payload).hexdigest() == INPUTS, "changed corpus")
    vectors = b"".join(corpus.record(op, d) for _, d in docs for op in "vcr")
    with tempfile.TemporaryDirectory(prefix="services-json-") as tmp:
        work = Path(tmp).resolve()
        reference = build_reference(work, args.kasumi, args.niue_payments)
        driver = build_makoto(work, args.kamotsu.resolve(strict=True))
        rust = subprocess.check_output([reference], input=payload, cwd=work).decode().splitlines()
        native = subprocess.check_output([driver], input=vectors, cwd=work).decode().splitlines()
    counts, differences = compare(docs, rust, native)
    digest = sha256(json.dumps(differences, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    affected = len({row["index"] for row in differences})
    report = dict(kasumi=KASUMI, niue_payments=NIUE, inputs_sha256=INPUTS, documents=len(docs),
                  counts=counts, affected_documents=affected, differences_sha256=digest,
                  differences=differences)
    print(json.dumps(counts, sort_keys=True))
    print(f"{len(differences)} differences on {affected} documents, sha256 {digest}")
    if args.report:
        with args.report.open("x") as dest:
            json.dump(report, dest, indent=2, sort_keys=True)
            dest.write("\n")
    require(digest == DIFFERENCES, "changed service comparison, inspect --report before updating the pin")
    if args.require_parity and differences:
        raise SystemExit("canonical writer parity remains open")


if __name__ == "__main__":
    main()
