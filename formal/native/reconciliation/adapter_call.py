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
IMPORTS = (*audit.grouped_arm.DEPS, "Totals", "Chunks", "ColumnMemory", "RecordMemory",
           "ByteBatch", "DescriptorMemory", "AdapterExit", "AdapterGuard", "FrameBytes")
TARGETS = ("signedExact", "relocate", "endian", "binding", "linkedCall", "inputs",
           "callee", "returnLink", "linkedReturn", "singleBit")


def matches(start, dest, words):
    if len(words) != 77 * 4 or start % 4 or dest % 4:
        return False
    word = int.from_bytes(words[284:288], "little")
    # The sign bit contributes a negative weight of 2^25 instructions.
    delta = (word & 0x1ffffff) - (word & 0x2000000)
    return word >> 26 == 0b100101 and start + 4 * (71 + delta) == dest


def generate(image, out, entry):
    """Export octets directly. The Lean proof splits and interprets the adapter."""
    start, dest, raw = verify.wrapper.linked(image)
    require(entry["address"] == hex(dest) and
            entry["image_sha256"] == verify.digest(image.read_bytes()), "disconnected batch entry")
    require(matches(start, dest, raw), "unexpected adapter extent or call")
    for i in range(32):
        changed = bytearray(raw)
        changed[284 + i // 8] ^= 1 << (i % 8)
        require(not matches(start, dest, changed), f"accepted changed BL bit {i}")
    for args in ((start + 4, dest, raw), (start, dest + 4, raw), (start, dest, raw[:-4])):
        require(not matches(*args), "accepted changed call binding")
    word = int.from_bytes(raw[284:288], "little")
    template = (HERE / "AdapterCall.lean.in").read_text()
    source = (template.replace("@START@", hex(start)).replace("@BATCH@", hex(dest))
              .replace("@WORD@", hex(word)).replace("@BYTES@", ", ".join(map(str, raw))))
    (out / "AdapterCall.lean").write_text(source)
    return dict(start=hex(start), pc=hex(start + 284), instruction=hex(word), batch=hex(dest),
                lr=hex(start + 288), adapter_sha256=verify.digest(raw), words=len(raw) // 4,
                changed_bits=32, changed_bindings=3)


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
        guard = verify.wrapper.lift(base)["expression"]
        (out / "Wrapper.lean").write_text((HERE / "Wrapper.lean.in").read_text()
                                          .replace("@GUARD@", guard))
        entry = audit.grouped_arm.generate(image, out, objdump)
        call = generate(image, out, entry)
    sources = verify.inventory(out)
    modules = audit.compare_batches.build([*IMPORTS, "Linked", "Wrapper", "GroupedEntry",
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
