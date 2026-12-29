#!/usr/bin/env python3
"""Recheck the grouped Darwin ARM64 adapter call, entry and continuation.

Read only two pinned Mach-O images from the grouped archive. Regenerate
all Lean imports from trusted source, including the original helper modules
needed by the guard, and check each before compiling its dependants.
"""
import argparse
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import grouped_verify as audit
else:
    import grouped_verify as audit

HERE = Path(__file__).resolve().parent
verify, require = audit.verify, audit.require
IMAGES = {
    "run": "13412e5b3f790c796509370ad9cc78cc1c6f2d7f11674b9872dbbb746056bd9e",
    "grouped-run": "5bbf6144efd3c23176b6bbf9282b2935a19ec0daaa391e50cc8c909912cda07a",
}
IMPORTS = ("Batch", "Spec", "Decode", "Machine", "Instructions", "Headroom",
           "Totals", "Chunks", "ColumnMemory", "RecordMemory",
           "ByteBatch", "DescriptorMemory", "AdapterExit", "AdapterGuard", "FrameBytes")
TARGETS = ("signedExact", "relocate", "endian", "binding", "linkedCall", "inputs",
           "callee", "returnLink", "linkedReturn", "singleBit")


def generate(image, out, entry):
    """Bind the entry report to the same bytes supplied to the native reader."""
    data = image.read_bytes()
    start, dest, raw = verify.arm.adapter_bytes(data)
    require(entry["address"] == hex(dest) and
            entry["image_sha256"] == verify.digest(data), "disconnected batch entry")
    payload = verify.run_checker(verify.arm.ADAPTER, ["call", str(start), str(dest)], [raw],
                                 trailing=[HERE / "AdapterCall.lean.in"])
    header, module = payload.split(b"\n", 1)
    (out / "AdapterCall.lean").write_bytes(module)
    return json.loads(header)


def prove(names, report, out, lean_bin):
    audit.prove(names, report, out, lean_bin)
    if names == ["AdapterCall"]:
        lines = (out / "AdapterCall.log").read_text().splitlines()
        require(len(lines) == len(TARGETS), "unexpected output for adapter proof")
        for name, line in zip(TARGETS, lines):
            prefix = f"'NiuePay.A64.AdapterCall.{name}' depends on axioms: "
            require(line.startswith(prefix) and line[len(prefix):] in (
                "[propext]", "[propext, Quot.sound]", "[propext, Classical.choice, Quot.sound]"),
                "unexpected dependencies for " + name)
        report["theorems"] = lines
    return report


def check(archive, out, lean_bin, objdump=None):
    out, lean_bin = out.absolute(), lean_bin.absolute()
    out.mkdir()
    for name in IMPORTS:
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    with tempfile.TemporaryDirectory(prefix="adapter-call-") as tmp:
        for name, digest in IMAGES.items():
            data = (archive / name / "measure").read_bytes()
            require(verify.digest(data) == digest, "different pinned image for " + name)
            (Path(tmp) / name).write_bytes(data)
        base, image = Path(tmp) / "run", Path(tmp) / "grouped-run"
        linked, _ = verify.arm.module(verify.arm.linked(base))
        (out / "Linked.lean").write_text(linked)
        guard = verify.arm.adapter(base)["expression"]
        (out / "Wrapper.lean").write_text((HERE / "Wrapper.lean.in").read_text()
                                          .replace("@GUARD@", guard))
        entry = verify.arm.entry("grouped", image, out, objdump)
        call = generate(image, out, entry)
    sources = verify.inventory(out)
    modules = verify.prove_modules([*IMPORTS, "Linked", "Wrapper", "GroupedEntry",
                                           "AdapterCall"], out, lean_bin, prove=prove)
    for name, digest in sources.items():
        require(verify.digest((out / name).read_bytes()) == digest, "changed source " + name)
    report = dict(images=IMAGES, call=call, entry=entry, source=sources, modules=modules)
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--objdump", type=Path)
    args = parser.parse_args()
    result = check(args.archive, args.output, args.lean_bin, args.objdump)
    print("Checked", len(result["modules"]), "Lean modules.", json.dumps(result["call"]))
