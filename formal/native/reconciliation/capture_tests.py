#!/usr/bin/env python3
"""Exercise driver, layout and proof readers on disposable edited copies."""
import argparse
from contextlib import contextmanager
from copy import copy
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import lifetime_archive as archive, room_tests
else:
    import lifetime_archive as archive
    import room_tests

audit, require = archive.audit, archive.require
code = audit.capture_code


# These controls also run on the source through Lean when a local rebuild
# is available. Record the first theorem expected to lose its proof.
PROOF_EDITS = (
    ("seed transition", "Retail", "0x2545f4914f6cdd1d", "0x2545f4914f6cdd1c", "prefix"),
    ("waiver draw", "Retail", "draw.1 % s", "fee % s", "prefix"),
    ("encoded scheduled amount", "Encoding", "11 => r.scheduled", "11 => r.collected", "readable"),
    ("buffer overlap", "Layout", "8388608 * c", "4194304 * c", "layout"),
    ("wrong return SP", "Initialized", "ret.sp = c.space.s", "ret.sp = c.space.s+16", "success"),
    ("kind flip", "Defects", "i = 11 then 3", "i = 11 then 2", "outcome"),
    ("off by one", "Fault", "report.accepted = i ∧", "report.accepted = i+1 ∧", "exactIndex"),
)


def proof_controls(root, rebuilt, lean_bin):
    """Compile edits to local sources using only the trusted fresh imports."""
    archive.caller.compare_proofs(root / "proof", rebuilt)
    env = dict(os.environ, LEAN_PATH=str(rebuilt.resolve()))
    lean = lean_bin.resolve() / "lean"
    rejected = []
    with TemporaryDirectory(prefix="capture-lean-") as tmp:
        for label, module, old, new, theorem in PROOF_EDITS:
            name = "Capture" + module
            source = (audit.HERE / (name + ".lean")).read_text()
            require(old in source, "missing edit site " + label)
            edited = Path(tmp) / (name + ".lean")
            edited.write_text(source.replace(old, new, 1))
            result = subprocess.run(
                [lean, "-j1", "-s65536", "-DautoImplicit=false", "-DwarningAsError=true", edited.name],
                cwd=tmp, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            qualified = "NiuePay." + audit.PLAN["capture"]["modules"][name][0] + "." + theorem
            ax = re.search(re.escape("'" + qualified + "' depends on axioms: ") + r"\[([^\]]*)\]",
                           result.stdout)
            require(result.returncode == 1 and ax and "sorryAx" in ax[1],
                    f"expected a failed proof of {qualified} for {label}: {result.stdout[:500]}")
            rejected.append(label)
    return rejected


def check(root):
    previous, out = root / "stack", root / "proof"
    run = audit.capture_path(previous)
    modules, machine = audit.generate("capture", None, previous)
    prior = {"modules": 78, "reports": 290}
    _, _, record = archive.extension("capture", previous, out, prior)
    require(sum(record["rejected_bits"].values()) == 8288, "instruction edit coverage")
    tested = []

    @contextmanager
    def reject(label, reason):
        try:
            yield
        except ValueError as e:
            require(reason in str(e), f"{label} rejected for a different reason: {e}")
            tested.append(label)
        else:
            raise ValueError("accepted " + label)

    image = code.driver.arm.Image(run / "measure")
    main, body = code._code(image, "_4main4main")

    def block(addr, count):
        i = (addr - main) // 4
        return body[i:i+count]

    ptr = machine["main"]["vtable"] + 40
    section = image._section("__DATA_CONST", "__const")
    variant = copy(image)
    variant.data = bytearray(image.data)
    struct.pack_into("<Q", variant.data, section.offset + ptr - section.addr,
                     machine["vtables"]["entries"][1][5])
    with reject("Rust closure substituted", "wrong Rust vtable"):
        code._tables(variant)
    variant = copy(image)
    variant.rebases = image.rebases - {ptr}
    with reject("missing method rebase", "wrong Rust vtable fixups"):
        code._tables(variant)
    variant = copy(image)
    variant.bindings = image.bindings | {ptr}
    with reject("conflicting binding", "wrong Rust vtable fixups"):
        code._tables(variant)
    variant = copy(image)
    variant.data = bytearray(image.data)
    variant.data[0x4a700] ^= 1
    with reject("arm order", "wrong trial order table"):
        code._orders(variant, block)
    variant = copy(image)
    variant.bind_names = {}
    with reject("allocator", "wrong allocator binding"):
        code._receipt_allocation(variant, block)
    for label, address in (("allocation size", 0x100003790), ("receipt field", 0x1000038d8),
                           ("receipt stride", 0x1000038fc)):
        i = (address - main) // 4
        body[i] ^= 32
        with reject(label, "wrong instruction"):
            code._receipt_allocation(image, block)
        body[i] ^= 32

    with TemporaryDirectory(prefix="capture-tests-") as temp:
        work = Path(temp)
        for name in (*machine["files"], "manifest.json"):
            shutil.copyfile(run / name, work / name)
        for name in (*machine["files"], "manifest.json"):
            path = work / name
            with room_tests.edited(path, path.read_bytes() + b" "), reject(name, "changed measured"):
                code.check(work)
        path = work / "main.rs"
        path.unlink()
        path.symlink_to((run / "main.rs").resolve())
        with reject("indirect source", "missing measured file"):
            code.check(work)

        tree = shutil.copytree(out, work / "proof")
        archive.caller.compare_proofs(out, tree)
        for label, name, old, new in (
            ("option load", "Receipt", "offset p 48", "offset p 56"),
            ("validity", "Validity", "a.month = r.month", "True"),
            ("growth", "Vector", "2*v.cap", "v.cap"),
            ("loop", "Loop", "cursor+160", "cursor+152"),
            ("capacity", "Capacity", "1048576", "1048575"),
            ("column", "Heap", "addr - (b c).toNat", "addr - (b c).toNat + 1"),
            ("copy", "Header", "(128,128)", "(128,160)"),
            ("capture", "Frame", "offset s 472", "offset s 480"),
            ("trait", "Trait", "offset table 40", "offset table 32"),
            ("dispatch", "Code", "0xd63f0120", "0xd63f0100"),
            ("handoff", "Input", "slide+link.method", "slide+link.resume"),
            ("refusal", "Driver", "report.code = status r", "True"),
            ("separation", "Safety", "160000000", "159999999"),
            *(edit[:4] for edit in PROOF_EDITS),
        ):
            path = tree / ("Capture" + name + ".lean")
            changed = path.read_text().replace(old, new, 1).encode()
            with room_tests.edited(path, changed), reject(label, "capture report: invalid proof extension"):
                audit.report(previous, tree, modules, machine, stage="capture")
        log = tree / "CaptureDriver.log"
        with room_tests.edited(log, log.read_bytes().replace(b"propext", b"sorryAx", 1)), \
                reject("axiom", "capture report: invalid proof extension"):
            audit.report(previous, tree, modules, machine, stage="capture")
        with room_tests.edited(tree / "SpillImage.olean", b""), reject("parent object", "capture report: invalid proof extension"):
            audit.report(previous, tree, modules, machine, stage="capture")
        with room_tests.edited(tree / "CaptureReceipt.olean", b""), reject("object", "changed data"):
            archive.compare(tree / "capture-report.json", audit.report(previous, tree, modules, machine, stage="capture"))
        with room_tests.edited(tree / "CaptureDriver.log", b""), reject("rebuild", "different proof rebuild"):
            archive.caller.compare_proofs(out, tree)
        (tree / "extra.log").touch()
        with reject("unexpected file", "driver proof inventory"):
            archive.extension("capture", previous, tree, prior)

    probe = json.loads((root / "probe.json").read_bytes())
    return {"reader_changes": tested, "rejected_bits": record["rejected_bits"],
            "probe_changes": archive.capture_probe.controls(run, probe)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--rebuilt", type=Path, help="trusted local build from projection_verify.py --stage capture")
    parser.add_argument("--lean-bin", type=Path, help="also check the source edits through local Lean")
    args = parser.parse_args()
    if bool(args.rebuilt) != bool(args.lean_bin):
        parser.error("pass --rebuilt and --lean-bin together")
    result = check(args.archive)
    if args.rebuilt:
        result["lean_changes"] = proof_controls(args.archive, args.rebuilt, args.lean_bin)
    print(json.dumps(result, indent=2))

