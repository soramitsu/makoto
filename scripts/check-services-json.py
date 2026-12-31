#!/usr/bin/env python3
"""Compare the serde_json client with an independent Makoto service model."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = ROOT / "scripts/services-json"
SOURCE = ROOT / "libraries/serde_json"
SEED = ROOT / "target/toolchain/makoto-seed"
sys.path.insert(0, str(SOURCE / "conformance"))
import compare as corpus

KASUMI = "ec0e5db0e5dd518a8ec1c07af0ed85ce971c0381"
NIUE = "d3111b81cc2aa89971a3d8c3c46c50969dfada85"
INPUTS = "02f89aecd9390783db1a9387088b2f06b0594034d8438158540ccbf6069ad523"
REFERENCE = "713ac9a4e83e12629e206cf253e248292143b7dedddc2037856c25303bff1e5d"
# Pin the exact differences. A change in either direction needs inspection.
DIFFERENCES = "dd8db3ff0b93f4edc61bc6deae8437a3e83ca7b01a5f25f2a9cb170115eaca37"
NAMES = ("parse", "kasumi", "receipt", "audit")
REASONS = {13: "range", 14: "float", 15: "duplicate"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def arguments(parser):
    parser.add_argument("--seed", type=Path, default=SEED, help="self-hosted Makoto compiler")
    parser.add_argument("--kamotsu", type=Path, help="also compare a legacy checked client")
    parser.add_argument("--kasumi", type=Path, help="verify the historical Kasumi revision locally")
    parser.add_argument("--report", type=Path, help="create a new report file")


def build_checked(work, tool, *, receipt_driver=None):
    # Keep the separate checked-package comparison available on request.
    sys.path.insert(0, str(ROOT))
    from libraries.studies.qualification import isolated_env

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


def run_drivers(args, mode, payload, vectors, reference_digest):
    if args.kasumi:
        git(args.kasumi, "cat-file", "-e", KASUMI + "^{commit}")
    seed = args.seed.resolve(strict=True)
    identities = {"seed": sha256(seed.read_bytes()).hexdigest(), "reference_sha256": reference_digest}
    with tempfile.TemporaryDirectory(prefix="services-json-") as tmp:
        work = Path(tmp).resolve()
        subprocess.run(["sh", SUPPORT / "build.sh", seed, work, mode], check=True)
        reference = subprocess.check_output([work / "reference"], input=payload, cwd=work)
        require(sha256(reference).hexdigest() == reference_digest, "changed service reference output")
        native = subprocess.check_output([work / "client"], input=vectors, cwd=work)
        if args.kamotsu:
            tool = args.kamotsu.resolve(strict=True)
            identities["kamotsu"] = sha256(tool.read_bytes()).hexdigest()
            receipt = (SUPPORT / "receipt.mkt").read_text() if mode == "typed" else None
            checked = build_checked(work, tool, receipt_driver=receipt)
            require(subprocess.check_output([checked], input=vectors, cwd=work) == native,
                    "checked package and self-hosted client disagree")
            require(sha256(tool.read_bytes()).hexdigest() == identities["kamotsu"], "changed Kamotsu")
    require(sha256(seed.read_bytes()).hexdigest() == identities["seed"], "changed Makoto seed")
    return reference.decode("ascii").splitlines(), native.decode("ascii").splitlines(), identities


def compare(docs, reference, native):
    require(len(reference) == len(docs) and len(native) == 3*len(docs), "wrong response count")
    counts = {name: Counter() for name in NAMES}
    differences = []
    for i, ((label, doc), line) in enumerate(zip(docs, reference, strict=True)):
        if line == "err":
            expected = ["err"] * 4
        else:
            require(re.fullmatch(r"ok (?:[0-9a-f]{2})+ (err|(?:[0-9a-f]{2})+) (err|(?:[0-9a-f]{2})+)", line),
                    f"malformed service reference output at {i}")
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
            # Preserve the historical field name and the pinned difference digest.
            differences.append(dict(index=i, label=label, mode=mode, reason=reason, offset=int(err[2]),
                                    input_sha256=sha256(doc).hexdigest(),
                                    rust_sha256=sha256(bytes.fromhex(wanted)).hexdigest()))
    return counts, differences


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument("--niue-payments", type=Path, help="verify the historical Niue revision locally")
    parser.add_argument("--require-parity", action="store_true",
                        help="also fail on the recorded differences")
    args = parser.parse_args()
    docs = list(corpus.handwritten()) + list(corpus.generated(600, 8259))
    payload = b"".join(struct.pack(">I", len(doc)) + doc for _, doc in docs)
    require(len(docs) == 1259 and sha256(payload).hexdigest() == INPUTS, "changed corpus")
    vectors = b"".join(corpus.record(op, d) for _, d in docs for op in "vcr")
    if args.niue_payments:
        git(args.niue_payments, "cat-file", "-e", NIUE + "^{commit}")
    reference, native, identities = run_drivers(args, "generic", payload, vectors, REFERENCE)
    counts, differences = compare(docs, reference, native)
    digest = sha256(json.dumps(differences, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    affected = len({row["index"] for row in differences})
    report = dict(kasumi=KASUMI, niue_payments=NIUE, inputs_sha256=INPUTS, documents=len(docs),
                  counts=counts, affected_documents=affected, differences_sha256=digest,
                  differences=differences, **identities)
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
