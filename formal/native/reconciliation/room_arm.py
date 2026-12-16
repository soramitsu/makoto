#!/usr/bin/env python3
"""Check the headroom selector of the linked 1,635-obligation batch.

Read the Mach-O without executing it. Compare all 290 decoded instructions
with LLVM and prove the entry paths up to both initial indexed reads or RET.
The two loop bodies are outside this execution proof.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

if __package__:
    from . import arm, compare_decode
else:
    import arm
    import compare_decode

HERE = Path(__file__).resolve().parent
BODY = "8652be63d4cb0b9f010a14bcbb80fa44d3019305fe16099b977f179ab9bedf52"
COUNT = 290
DEPS = ("Batch", "Spec", "Decode", "Machine", "Instructions", "Headroom")
# Seven unsigned tests in physical register order, plus both loop spills.
CHECKS = (50, 53, 55, 57, 59, 61, 63)
HIGH = (9, 13, 15, 2, 10, 11, 4)
HI_BRANCHES = tuple(range(52, 65, 2))
EDITS = {
    48: 1 << 21,   # MVN -> MOV
    51: 1,         # wrong low limb for both paths
    **{pc: 1 << 5 for pc in CHECKS},  # independently change each compared word
    52: 1,         # HI -> LS
    54: 1 << 5,    # fallback destination
    68: 1 << 16,   # fast index
    87: 1 << 13,   # CINC HS -> CINC EQ
    122: 1,        # fallback payments spill
    129: 1 << 16,  # fallback scheduled low
    130: 1 << 5,   # fallback column
}


def operation(text, word, base):
    """Normalize two extra opcodes and share the existing LLVM operand reader."""
    if m := re.fullmatch(r"b\.hi\s+(0x[0-9a-f]+)", text):
        off = int(m[1], 16) - base
        arm.require(0 <= off < 4 * COUNT and off % 4 == 0, "bad HI target")
        return f".higher {off // 4}"
    if m := re.fullmatch(r"cinc\s+x(\d+),\s*x(\d+),\s*hs", text):
        return f".incHs {int(m[1])} {int(m[2])}"
    return compare_decode.instruction(text, word, base, COUNT)


def disassemble(objdump, data, base, raw, log):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "image"
        path.write_bytes(data)
        listing = subprocess.check_output(
            [objdump, "--disassemble-symbols=" + arm.SYMBOL, "--print-imm-hex", path],
            text=True)
    log.write_text(listing, encoding="utf-8")
    labels = re.findall(rf"^\s*([0-9a-f]+) <{arm.SYMBOL}>:$", listing, re.MULTILINE)
    arm.require(len(labels) == 1 and int(labels[0], 16) == base, "LLVM symbol mismatch")
    rows = [line.strip() for line in listing.splitlines() if re.match(r"^\s*[0-9a-f]+:", line)]
    arm.require(len(rows) == COUNT, "wrong LLVM row count")
    terms = []
    for pc, line in enumerate(rows):
        m = compare_decode.ROW.fullmatch(line)
        arm.require(m and int(m[1], 16) == base + 4 * pc, f"bad LLVM row {pc}")
        # LLVM versions print either a word or four bytes in address order.
        data = struct.pack("<I", int(m[2], 16)) if len(m[2]) == 8 else bytes.fromhex(m[2])
        arm.require(raw[4 * pc:4 * pc + 4] == data, f"LLVM byte mismatch at {pc}")
        text = re.split(r"\s+(?:<|;|//)", m[3], 1)[0].strip()
        terms.append(operation(text, int.from_bytes(data, "little"), base))
    return terms


def term(instruction):
    if instruction.startswith((".higher ", ".incHs ")):
        return instruction
    return f".base ({instruction})"


def selector_operands(ops):
    """Independent landmarks for checking each single mutation without a digest."""
    expected = {
        48: ".invert 8 19", 51: ".memory false 17 31 8",
        68: ".indexed true 30 20 8", 87: ".incHs 13 13",
        122: ".memory false 12 31 0", 129: ".mov 12 14", 130: ".indexed true 30 20 8",
        **{pc: f".cmp {r} 8" for pc, r in zip(CHECKS, HIGH)},
        **{pc: ".higher 121" for pc in HI_BRANCHES},
    }
    return all(ops[pc] == op for pc, op in expected.items())


def controls(data, offset, raw, base, objdump, out, original):
    changed = bytearray(data)
    for pc, bit in EDITS.items():
        word, = struct.unpack_from("<I", raw, pc * 4)
        struct.pack_into("<I", changed, offset + pc * 4, word ^ bit)
    altered = changed[offset:offset + len(raw)]
    terms = disassemble(objdump, changed, base, altered, out / "room-changed.txt")
    arm.require({i for i in range(COUNT) if terms[i] != original[i]} == EDITS.keys(),
                "LLVM missed a changed operand")
    lines = []
    for pc in EDITS:
        one = original.copy()
        one[pc] = terms[pc]
        arm.require(not selector_operands(one), f"accepted changed operand at {pc}")
        word, = struct.unpack_from("<I", altered, pc * 4)
        lines.append(f"example : decodeRoom {pc} {word:#x} = some ({term(terms[pc])}) := by rfl")
    return "\n".join(lines)


def generate(image: Path, output: Path, objdump=None):
    """Emit RoomEntry.lean into an existing trusted build directory."""
    objdump = objdump or shutil.which("llvm-objdump")
    if not objdump:
        objdump = subprocess.check_output(["xcrun", "--find", "llvm-objdump"], text=True).strip()
    binary = arm.Image(image)
    base, raw = binary.symbol(arm.SYMBOL)
    arm.require(base % 4 == 0 and binary.function(base) == (arm.SYMBOL, raw), "ambiguous entry")
    arm.require(not any(base - 8 < p < base + len(raw) for p in binary.patches), "runtime patch")
    offset = binary.text.offset + base - binary.text.addr
    arm.require(binary.data[offset:offset + len(raw)] == raw, "unmapped instructions")
    arm.require(len(raw) == COUNT * 4 and sha256(raw).hexdigest() == BODY, "unexpected batch body")
    ops = disassemble(objdump, binary.data, base, raw, output / "room-llvm.txt")
    branches = {pc: int(op.split()[-1]) for pc, op in enumerate(ops)
                if op.split()[0] in (".jump", ".bCond", ".higher", ".cbz", ".tbz", ".tbnz")}
    arm.require(len(branches) == 69, "unexpected branch inventory")
    arm.require(selector_operands(ops), "unexpected selector or loop entry")
    arm.require([i for i, op in enumerate(ops) if op.startswith(".higher ")] == list(HI_BRANCHES),
                "unexpected unsigned tests")
    mutations = controls(binary.data, offset, raw, base, objdump, output, ops)
    template = (HERE / "RoomEntry.lean.in").read_text(encoding="utf-8")
    source = (template.replace("@BYTES@", ", ".join(map(str, raw)))
              .replace("@WORDS@", ", ".join(hex(w) for w, in struct.iter_unpack("<I", raw)))
              .replace("@LLVM@", ",\n  ".join(map(term, ops)))
              .replace("@CONTROLS@", mutations))
    (output / "RoomEntry.lean").write_text(source, encoding="utf-8")
    return dict(image_sha256=sha256(binary.data).hexdigest(), body_sha256=BODY,
                address=hex(base), instructions=COUNT, branches=len(branches),
                destinations=branches, higher=list(HI_BRANCHES), first_reads=[68, 130],
                llvm_changes=sorted(EDITS), module_sha256=sha256(source.encode()).hexdigest(),
                llvm=subprocess.check_output([objdump, "--version"], text=True).splitlines()[0])


def checked_axioms(output: Path):
    """Require the expected kernel dependencies after compiling RoomEntry."""
    log = (output / "RoomEntry.log").read_text(encoding="utf-8")
    arm.require("sorry" not in log and "error:" not in log, "incomplete entry proof")
    messages = []
    for name in ("endian", "llvmInventory", "selector", "fastIff", "checkedIff"):
        if name == "llvmInventory":
            message = f"'NiuePay.A64.Room.{name}' does not depend on any axioms"
        else:
            deps = "propext" if name == "endian" else "propext, Classical.choice, Quot.sound"
            message = f"'NiuePay.A64.Room.{name}' depends on axioms: [{deps}]"
        arm.require(message in log.splitlines(), f"unexpected dependencies in {name}")
        messages.append(message)
    return messages


def check(image: Path, output: Path, lean_bin: Path, objdump=None):
    """Build all imports from trusted source. No files from the archive are run."""
    output, lean_bin = output.absolute(), lean_bin.absolute()
    output.mkdir()
    report = generate(image, output, objdump)
    env = dict(os.environ, LEAN_PATH=str(output), PATH=str(lean_bin) + os.pathsep + os.environ["PATH"])
    lean = lean_bin / "lean"
    for name in DEPS + ("RoomEntry",):
        if name != "RoomEntry":
            shutil.copyfile(HERE / (name + ".lean"), output / (name + ".lean"))
        log = output / (name + ".log")
        with log.open("wb") as f:
            for command in ([lean, "-j1", "-s65536", "-DautoImplicit=false", "-DwarningAsError=true",
                             "-o", name + ".olean", name + ".lean"], [lean_bin / "leanchecker", name]):
                subprocess.run(command, check=True, cwd=output, env=env, stdout=f, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8")
        arm.require("sorry" not in text and "error:" not in text, f"incomplete proof in {name}")
    report["lean"] = subprocess.check_output([lean, "--version"], text=True, env=env).strip()
    report["theorems"] = checked_axioms(output)
    report["sources"] = {p.name: sha256(p.read_bytes()).hexdigest() for p in output.glob("*.lean")}
    (output / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--image", type=Path, help="linked ARM64 measure binary")
    source.add_argument("--archive", type=Path, help="directory containing the linked measure binary")
    parser.add_argument("--output", type=Path, required=True, help="new proof and log directory")
    parser.add_argument("--lean-bin", type=Path, required=True, help="Lean 4.30 bin directory")
    parser.add_argument("--objdump", type=Path, help="path to llvm-objdump")
    args = parser.parse_args()
    report = check(args.image or args.archive / "measure", args.output, args.lean_bin, args.objdump)
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
