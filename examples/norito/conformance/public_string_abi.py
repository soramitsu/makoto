"""Compare public Makoto entry calls with Rust's Norito String encoder on Darwin ARM64."""

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def sha(data):
    return sha256(data).hexdigest()


ENTRIES = ("text::empty", "text::assign", "text::length", "encoder::start", "encoder::write_text", "encoder::seal")
ALIGNMENTS = (1, 8, 16, 32, 64, 128)


def check_abi(core, names):
    types = {}
    definitions = {}
    for index, item in enumerate(core["types"]):
        kind, body = next(iter(item.items()))
        name = body["name"]["module"] + "::" + body["name"]["name"]
        types[name] = {kind: index}
        definitions[name] = body

    text, writer, layout = (types[name] for name in ("text::Text", "encoder::Writer", "payload::Layout"))
    byte, size = {"Int": "U8"}, {"Int": "Usize"}
    span = {"Slice": byte}
    expected_fields = {
        "text::Text": [("bytes", {"Array": [byte, 65535]}), ("used", size)],
        "encoder::Writer": [("layout", layout), ("alignment", size), ("pos", size), ("failed", "Bool"),
                            ("compact_length", "Bool"), ("open", size)],
    }
    for name, fields in expected_fields.items():
        if [(f["name"], f["ty"]) for f in definitions[name]["fields"]] != fields:
            raise ValueError("different native ABI for " + name)
    if definitions["payload::Layout"]["variants"] != ["Fixed", "Compact", "Dense"]:
        raise ValueError("different native layout tags")
    signatures = {
        "text::empty": ([], text),
        "text::assign": ([("RefMut", text), ("Ref", span)], "Bool"),
        "text::length": ([("Ref", text)], size),
        "encoder::start": ([("Value", layout), ("Value", size)], writer),
        "encoder::write_text": ([("RefMut", writer), ("RefMut", span), ("Ref", text)], "Unit"),
        "encoder::seal": ([("Ref", writer), ("RefMut", span), ("Ref", span)], {"Option": size}),
    }
    for name, signature in signatures.items():
        f = core["fns"][names[name]]
        parameters = [(p["mode"], f["locals"][p["local"]]["ty"]) for p in f["params"]]
        if not f["public"] or (parameters, f["ret"]) != signature:
            raise ValueError("different public signature for " + name)


def entry_indices(core_bytes, build, entries=ENTRIES, validate=check_abi):
    canonical = core_bytes.removesuffix(b"\n")
    if "sha256:" + sha(b"makoto.core.v1\0" + canonical) != build["canonical_core"]:
        raise ValueError("Core differs from the library build receipt")
    core = json.loads(canonical)
    functions = core["fns"]
    names = {f"{f['name']['module']}::{f['name']['name']}": i
             for i, f in enumerate(functions) if f["intrinsic"] is None}
    if len(names) != build["entries"]:
        raise ValueError("Core entry inventory differs from the library build")
    validate(core, names)
    return [names[name] for name in entries]


def boundary_rows(csv_file):
    with csv_file.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    sizes = set(range(545)) | set(range(65530, 65536))
    for boundary in (768, 1024, 4096, 16383, 16384, 65535 - 40 - 3):
        sizes.update(range(boundary - 3, boundary + 4))
    expected = {(n, text, a) for n in sizes for text in ("ASCII", "multilingual") for a in ALIGNMENTS}
    if len(rows) != len(expected) or {(int(r["bytes"]), r["corpus"], int(r["alignment"])) for r in rows} != expected:
        raise ValueError("incomplete public writer boundary coverage")
    for row in rows:
        n, align = int(row["bytes"]), int(row["alignment"])
        start = (40 + align - 1) // align * align
        prefix = max(1, (n.bit_length() + 6) // 7)
        actual = tuple(int(row[k]) for k in ("padding", "prefix_bytes", "payload_bytes", "returned_cursor"))
        if actual != (start - 40, prefix, prefix + n, start + prefix + n):
            raise ValueError(f"incorrect compact result at {n} bytes, alignment {align}")
    return len(sizes), len(rows)


def run_replay(script, description, entries, validate, summarize):
    parser = argparse.ArgumentParser(description=description)
    for key in ("image", "core", "build", "rust-reference", "iroha", "rlib", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    if sys.platform != "darwin" or platform.machine() != "arm64":
        parser.error("the library ABI is Darwin ARM64")
    reference = json.loads(args.rust_reference.read_bytes())["rust_reference"]
    build = json.loads(args.build.read_bytes())
    core = args.core.read_bytes()
    ids = entry_indices(core, build, entries, validate)
    rustc = subprocess.check_output(["rustc", "--version"], cwd=args.iroha, text=True).strip()
    if sha(args.rlib.read_bytes()) != reference["rlib_sha256"] or rustc != "rustc " + reference["rustc"]:
        raise ValueError("Rust library or toolchain differs from its benchmark receipt")
    library = args.image.read_bytes()
    if sha(library) != build["image_sha256"]:
        raise ValueError("native library differs from its build receipt")
    deps = args.rlib.resolve().parent
    if deps.name != "deps":
        deps /= "deps"
    driver = script.with_suffix(".rs")
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out) as tmp:
        stage = Path(tmp).resolve()
        # Load the exact authenticated bytes even if a concurrent build replaces the input.
        candidate = stage / "library.dylib"
        candidate.write_bytes(library)
        exe = stage / "public-abi-check"
        subprocess.run(["rustc", "--edition=2024", "-O", driver,
                        "--extern", f"norito={args.rlib.resolve()}", "-L", f"dependency={deps}", "-o", exe],
                       cwd=args.iroha, check=True)
        observations = stage / "observations.csv"
        with observations.open("w") as rows:
            subprocess.run([exe, candidate, *map(str, ids)], stdout=rows, check=True)
        metrics = summarize(observations)
        csv_sha = sha(observations.read_bytes())
        csv_name = f"observations-{csv_sha}.csv"
        observations.replace(args.out / csv_name)
        report = {
            "image_sha256": sha(library), "core_sha256": sha(core), "canonical_core": build["canonical_core"],
            "native_build_receipt_sha256": sha(args.build.read_bytes()), "core_entries": dict(zip(entries, ids)),
            "rust_reference": reference, "rust_reference_receipt_sha256": sha(args.rust_reference.read_bytes()),
            "driver_sha256": sha(driver.read_bytes()), "replay_sha256": sha(script.read_bytes()),
            "shared_runner_sha256": sha(Path(__file__).read_bytes()),
            "observations": csv_name, "observations_sha256": csv_sha, **metrics,
        }
        (stage / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
        (stage / "report.json").replace(args.out / "report.json")
    return metrics


def writer_summary(observations):
    count, cases = boundary_rows(observations)
    return {
        "text_lengths": count, "cases": cases, "alignments": ALIGNMENTS,
        "successful_writes": 2 * cases, "short_refusals": cases,
        "invalid_assignments": 3, "invalid_alignments": 3, "invalid_schema": 1,
    }


def main():
    result = run_replay(Path(__file__).resolve(), __doc__, ENTRIES, check_abi, writer_summary)
    print(f"{result['cases']} public ABI cases passed across {result['text_lengths']} string lengths")


if __name__ == "__main__":
    main()
