#!/usr/bin/env python3
"""Check the headroom selector of the linked grouped batch.

Read the Mach-O without executing it. Compare all 280 decoded instructions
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
BODY = "1768043b401f5ac186c5b7737ff9af4bf448d22147db334c06c5b524b5cd195e"
COUNT = 280
DEPS = ("Batch", "Spec", "Decode", "Machine", "Instructions", "Headroom")
# Seven unsigned tests in physical register order, plus both pointer spills.
CHECKS = (51, 54, 56, 58, 60, 62, 64)
HIGH = (9, 13, 15, 12, 10, 11, 20)
HI_BRANCHES = tuple(range(53, 66, 2))
EDITS = {
    42: 1,         # assessed-fee pointer
    44: 1,         # maintenance receipt count
    49: 1 << 21,   # MVN -> MOV
    52: 1,         # flags pointer
    **{pc: 1 << 5 for pc in CHECKS},
    53: 1,         # HI -> LS
    55: 1 << 5,    # fallback destination
    68: 1 << 16,   # fast index
    77: 1 << 16,   # SUBS right operand
    78: 1,         # LO -> HS
    86: 1 << 13,   # CINC HS -> CINC EQ
    120: 1 << 5,   # checked column
    129: 1 << 5,   # SUBS left operand
    130: 1 << 5,   # borrow destination
}


def operation(text, word, base, count=COUNT):
    """Use LLVM's printed registers, including the SUBS destination."""
    if m := re.fullmatch(r"(sub|add)\s+sp,\s*sp,\s*#(?:0x80|128)", text):
        return ".enter128" if m[1] == "sub" else ".leave128"
    if m := re.fullmatch(r"subs\s+x(\d+),\s*x(\d+),\s*x(\d+)", text):
        return f".subs {int(m[1])} {int(m[2])} {int(m[3])}"
    if m := re.fullmatch(r"b\.hi\s+(0x[0-9a-f]+)", text):
        off = int(m[1], 16) - base
        arm.require(0 <= off < 4 * count and off % 4 == 0, "bad HI target")
        return f".higher {off // 4}"
    if m := re.fullmatch(r"cinc\s+x(\d+),\s*x(\d+),\s*hs", text):
        return f".incHs {int(m[1])} {int(m[2])}"
    return compare_decode.instruction(text, word, base, count)


def disassemble(objdump, data, base, raw, log, *, count=COUNT, parse=operation):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "image"
        path.write_bytes(data)
        listing = subprocess.check_output(
            [objdump, "--disassemble-symbols=" + arm.SYMBOL, "--print-imm-hex", path],
            text=True)
    # Keep repeated LLVM exports independent of the private scratch path.
    log.write_text(listing.replace(str(path) + ":\tfile format", "image:\tfile format", 1),
                   encoding="utf-8")
    return parse_listing(listing, base, raw, count=count, parse=parse)


def parse_listing(listing, base, raw, *, count=COUNT, parse=operation):
    """Check offsets and every instruction before using even a retained listing."""
    labels = re.findall(rf"^\s*([0-9a-f]+) <{arm.SYMBOL}>:$", listing, re.MULTILINE)
    arm.require(len(labels) == 1 and int(labels[0], 16) == base, "LLVM symbol mismatch")
    rows = [line.strip() for line in listing.splitlines() if re.match(r"^\s*[0-9a-f]+:", line)]
    arm.require(len(rows) == count, "wrong LLVM row count")
    terms = []
    for pc, line in enumerate(rows):
        m = compare_decode.ROW.fullmatch(line)
        arm.require(m and int(m[1], 16) == base + 4 * pc, f"bad LLVM row {pc}")
        # LLVM versions print either a word or four bytes in address order.
        data = struct.pack("<I", int(m[2], 16)) if len(m[2]) == 8 else bytes.fromhex(m[2])
        arm.require(raw[4 * pc:4 * pc + 4] == data, f"LLVM byte mismatch at {pc}")
        text = re.split(r"\s+(?:<|;|//)", m[3], 1)[0].strip()
        terms.append(parse(text, int.from_bytes(data, "little"), base, count))
    return terms


def term(instruction):
    if instruction.startswith((".higher ", ".incHs ", ".subs ")):
        return instruction
    return f".base ({instruction})"


def selector_operands(ops):
    """Independent landmarks for checking each single mutation without a digest."""
    expected = {
        0: ".enter128", 42: ".memory false 8 31 24", 44: ".pair true 9 13 0 0",
        49: ".invert 8 19", 52: ".memory false 3 31 16",
        68: ".indexed true 30 1 8", 86: ".incHs 13 13", 120: ".indexed true 30 1 8",
        77: ".subs 3 25 26", 78: ".bCond .lo 217",
        129: ".subs 3 25 26", 130: ".bCond .lo 217", 215: ".leave128",
        **{pc: f".cmp {r} 8" for pc, r in zip(CHECKS, HIGH)},
        **{pc: ".higher 118" for pc in HI_BRANCHES},
    }
    return all(ops[pc] == op for pc, op in expected.items())


def controls(data, offset, raw, base, objdump, out, original):
    changed = bytearray(data)
    for pc, bit in EDITS.items():
        word, = struct.unpack_from("<I", raw, pc * 4)
        struct.pack_into("<I", changed, offset + pc * 4, word ^ bit)
    altered = changed[offset:offset + len(raw)]
    terms = disassemble(objdump, changed, base, altered, out / "grouped-changed.txt")
    arm.require({i for i in range(COUNT) if terms[i] != original[i]} == EDITS.keys(),
                "LLVM missed a changed operand")
    lines = []
    for pc in EDITS:
        one = original.copy()
        one[pc] = terms[pc]
        arm.require(not selector_operands(one), f"accepted changed operand at {pc}")
        word, = struct.unpack_from("<I", altered, pc * 4)
        lines.append(f"example : decodeGrouped {pc} {word:#x} = some ({term(terms[pc])}) := by rfl")
    return "\n".join(lines)


def generate(image: Path, output: Path, objdump=None):
    """Emit GroupedEntry.lean into an existing trusted build directory."""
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
    ops = disassemble(objdump, binary.data, base, raw, output / "grouped-llvm.txt")
    branches = {pc: int(op.split()[-1]) for pc, op in enumerate(ops)
                if op.split()[0] in (".jump", ".bCond", ".higher", ".cbz", ".tbz", ".tbnz")}
    arm.require(len(branches) == 64, "unexpected branch inventory")
    arm.require(selector_operands(ops), "unexpected selector or loop entry")
    arm.require([i for i, op in enumerate(ops) if op.startswith(".higher ")] == list(HI_BRANCHES),
                "unexpected unsigned tests")
    mutations = controls(binary.data, offset, raw, base, objdump, output, ops)
    template = (HERE / "GroupedEntry.lean.in").read_text(encoding="utf-8")
    source = (template.replace("@BYTES@", ", ".join(map(str, raw)))
              .replace("@WORDS@", ", ".join(hex(w) for w, in struct.iter_unpack("<I", raw)))
              .replace("@LLVM@", ",\n  ".join(map(term, ops)))
              .replace("@CONTROLS@", mutations))
    (output / "GroupedEntry.lean").write_text(source, encoding="utf-8")
    return dict(image_sha256=sha256(binary.data).hexdigest(), body_sha256=BODY,
                address=hex(base), instructions=COUNT, branches=len(branches),
                destinations=branches, higher=list(HI_BRANCHES), first_reads=[68, 120],
                llvm_changes=sorted(EDITS), module_sha256=sha256(source.encode()).hexdigest(),
                llvm=subprocess.check_output([objdump, "--version"], text=True).splitlines()[0])


def checked_axioms(output: Path):
    """Require the expected kernel dependencies after compiling GroupedEntry."""
    log = (output / "GroupedEntry.log").read_text(encoding="utf-8")
    arm.require("sorry" not in log and "error:" not in log, "incomplete entry proof")
    messages = []
    for name in ("endian", "llvmInventory", "selector", "fastIff", "checkedIff"):
        if name == "llvmInventory":
            message = f"'NiuePay.A64.Grouped.{name}' does not depend on any axioms"
        else:
            deps = "propext" if name == "endian" else "propext, Classical.choice, Quot.sound"
            message = f"'NiuePay.A64.Grouped.{name}' depends on axioms: [{deps}]"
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
    for name in DEPS + ("GroupedEntry",):
        if name != "GroupedEntry":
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
