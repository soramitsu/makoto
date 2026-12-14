#!/usr/bin/env python3
"""Compare the Lean batch decoder with LLVM on the linked words and three edits.

This optional audit checks instruction selection and operands, including absolute
branch destinations. It does not check the execution semantics of either tool.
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
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require

SYMBOL = "_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"
# Branch polarity, indexed load register, backward branch destination.
LAYOUTS = {
    182: (46, {15: 1, 61: 1 << 16, 108: 1 << 5}),
    187: (39, {15: 1, 53: 1 << 16, 93: 1 << 5}),
    179: (40, {15: 1, 64: 1 << 16, 107: 1 << 5}),
}
ROW = re.compile(r"([0-9a-f]+):\s+([0-9a-f]{8}|[0-9a-f]{2}(?:\s+[0-9a-f]{2}){3})\s+(.+)")


def instruction(text, word, base, count=182):
    """Translate LLVM's printed operands. Only integers and fixed names enter Lean."""
    op, *rest = text.split(maxsplit=1)
    args = "".join(rest).replace(" ", "")
    immediate = r"#(-?0x[0-9a-f]+|-?[0-9]+)"
    address = r"\[(sp|x[0-9]+)(?:," + immediate + r")?\]"

    def number(x):
        return int(x, 0)

    if text == "ret":
        return ".ret"
    if op in ("add", "sub") and (m := re.fullmatch("sp,sp," + immediate, args)):
        require(number(m[1]) == (128 if count == 179 else 112), "wrong frame size")
        return (".enter" if op == "sub" else ".leave") + ("128" if count == 179 else "")
    if op in ("ldp", "stp") and (m := re.fullmatch(r"x(\d+),x(\d+)," + address, args)):
        base_reg = 31 if m[3] == "sp" else int(m[3][1:])
        return (f".pair {str(op == 'ldp').lower()} {int(m[1])} {int(m[2])} "
                f"{base_reg} {number(m[4] or '0')}")
    if op in ("ldr", "str") and (m := re.fullmatch(r"x(\d+)," + address, args)):
        base_reg = 31 if m[2] == "sp" else int(m[2][1:])
        return f".memory {str(op == 'ldr').lower()} {int(m[1])} {base_reg} {number(m[3] or '0')}"
    if op == "ldr" and (m := re.fullmatch(r"x(\d+),\[x(\d+),x(\d+),lsl#(?:3|0x3)\]", args)):
        return f".indexed false {int(m[1])} {int(m[2])} {int(m[3])}"
    if op == "ldrb" and (m := re.fullmatch(r"w(\d+),\[x(\d+),x(\d+)\]", args)):
        return f".indexed true {int(m[1])} {int(m[2])} {int(m[3])}"
    if op == "mov" and (m := re.fullmatch(r"([wx])(\d+)," + immediate, args)):
        # Both widths of MOVZ have the same zero-extended value in Instr.
        wide = m[1] == "x"
        require(wide == bool(word >> 31), "wrong MOV immediate width")
        return f".movImm {int(m[2])} {number(m[3]) % (1 << (64 if wide else 32))}"
    binary = {"cmp": "cmp", "cmn": "cmn", "mov": "mov", "mvn": "invert"}
    if op in binary and (m := re.fullmatch(r"x(\d+),x(\d+)", args)):
        return f".{binary[op]} {int(m[1])} {int(m[2])}"
    if op == "adcs" and (m := re.fullmatch(r"x(\d+),x(\d+),xzr", args)):
        return f".adcsZero {int(m[1])} {int(m[2])}"
    if op == "cset" and (m := re.fullmatch(r"w(\d+),hs", args)):
        return f".csetHs {int(m[1])}"
    if op in ("add", "adds") and (m := re.fullmatch(r"x(\d+),x(\d+),x(\d+)", args)):
        return f".{op} {int(m[1])} {int(m[2])} {int(m[3])}"
    if op == "add" and (m := re.fullmatch(r"x(\d+),x(\d+),#(?:1|0x1)", args)):
        return f".inc {int(m[1])} {int(m[2])}"
    if op == "lsr" and (m := re.fullmatch(r"x(\d+),x(\d+)," + immediate, args)):
        return f".shift {int(m[1])} {int(m[2])} {number(m[3])}"
    if op == "and" and (m := re.fullmatch(r"w(\d+),w(\d+)," + immediate, args)):
        return f".mask {int(m[1])} {int(m[2])} {number(m[3])}"
    if op == "cmp" and (m := re.fullmatch(r"w(\d+)," + immediate, args)):
        return f".cmpByteImm {int(m[1])} {number(m[2])}"
    if op == "cmn" and (m := re.fullmatch(r"x(\d+),#(?:1|0x1)", args)):
        return f".cmnOne {int(m[1])}"
    if op == "ccmp" and (m := re.fullmatch(r"x(\d+),x(\d+),#(?:0|0x0),ls", args)):
        return f".ccmpLs {int(m[1])} {int(m[2])}"

    if op == "ccmp" and (m := re.fullmatch(r"w(\d+)," + immediate + r",#(?:0|0x0),eq", args)):
        return f".ccmpByteEq {int(m[1])} {number(m[2])}"
    if op == "csinc" and (m := re.fullmatch(r"x(\d+),x(\d+),xzr,eq", args)):
        return f".csincZeroEq {int(m[1])} {int(m[2])}"
    if op == "cinc" and (m := re.fullmatch(r"x(\d+),x(\d+),eq", args)):
        return f".cincEq {int(m[1])} {int(m[2])}"
    if op == "tst" and (m := re.fullmatch(r"w(\d+),#(?:1|0x1)", args)):
        return f".tstOne {int(m[1])}"
    if op == "csel" and (m := re.fullmatch(r"x(\d+),x(\d+),x(\d+),ne", args)):
        return f".cselNe {int(m[1])} {int(m[2])} {int(m[3])}"

    def dest(x):
        delta = int(x, 16) - base
        require(0 <= delta < count * 4 and delta % 4 == 0, "bad branch destination")
        return delta // 4

    if op in ("b", "b.eq", "b.ne", "b.hs", "b.lo", "b.ls") and re.fullmatch("0x[0-9a-f]+", args):
        return f".jump {dest(args)}" if op == "b" else f".bCond {op[1:]} {dest(args)}"
    if op in ("cbz", "cbnz") and (m := re.fullmatch(r"([wx])(\d+),(0x[0-9a-f]+)", args)):
        return (f".cbz {str(m[1] == 'w').lower()} {str(op == 'cbnz').lower()} "
                f"{int(m[2])} {dest(m[3])}")
    if op in ("tbz", "tbnz") and (m := re.fullmatch(r"w(\d+)," + immediate + r",(0x[0-9a-f]+)", args)):
        return f".{op} {int(m[1])} {number(m[2])} {dest(m[3])}"
    raise ValueError(f"unexpected LLVM instruction {text!r}")


def parse(listing, base, raw):
    labels = re.findall(rf"^\s*([0-9a-f]+) <{SYMBOL}>:$", listing, re.MULTILINE)
    require(len(labels) == 1 and int(labels[0], 16) == base, "LLVM symbol mismatch")
    rows = [line.strip() for line in listing.splitlines() if re.match(r"^\s*[0-9a-f]+:", line)]
    require(len(rows) in LAYOUTS and len(raw) == len(rows) * 4, "wrong instruction count")
    result = []
    for pc, line in enumerate(rows):
        m = ROW.fullmatch(line)
        require(m and int(m[1], 16) == base + 4 * pc, f"bad LLVM row {pc}")
        # LLVM versions print either a word or four bytes in address order.
        data = struct.pack("<I", int(m[2], 16)) if len(m[2]) == 8 else bytes.fromhex(m[2])
        require(raw[4 * pc:4 * pc + 4] == data, f"LLVM byte mismatch at {pc}")
        word = int.from_bytes(data, "little")
        text = re.split(r"\s+(?:<|;|//)", m[3], 1)[0].strip()
        result.append((word, instruction(text, word, base, len(rows))))
    return result


def disassemble(objdump, data, base, raw, log):
    # Use the same snapshot as the Mach-O reader. Never execute the image.
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "image"
        path.write_bytes(data)
        listing = subprocess.check_output(
            [objdump, "--disassemble-symbols=" + SYMBOL, "--print-imm-hex", path], text=True)
    log.write_text(listing, encoding="utf-8")
    return parse(listing, base, raw)


def compare(image, objdump, output):
    base, raw = image.symbol(SYMBOL)
    require(base % 4 == 0 and image.function(base) == (SYMBOL, raw), "ambiguous symbol")
    require(not any(base - 8 < p < base + len(raw) for p in image.patches), "patched code")
    rows = disassemble(objdump, image.data, base, raw, output / "llvm.txt")
    branches = {pc: int(term.split()[-1]) for pc, (_, term) in enumerate(rows)
                if term.split()[0] in (".jump", ".bCond", ".cbz", ".tbz", ".tbnz")}
    expected, edits = LAYOUTS[len(rows)]
    require(len(branches) == expected, "wrong branch count")
    offset = image.text.offset + base - image.text.addr
    require(image.data[offset:offset + len(raw)] == raw, "unmapped instructions")
    changed = bytearray(image.data)
    for pc, bit in edits.items():
        struct.pack_into("<I", changed, offset + pc * 4, rows[pc][0] ^ bit)
    controls = disassemble(objdump, changed, base, changed[offset:offset + len(raw)],
                           output / "changed.txt")
    require({p for p in range(len(rows)) if controls[p][1] != rows[p][1]} == set(edits),
            "LLVM changes do not match the edits")
    lines = ["import Decode", "open NiuePay.A64", ""]
    for pc, (word, term) in enumerate(rows):
        lines.append(f"theorem decoded_{pc} : decode {pc} {word:#x} = some ({term}) := by decide +kernel")
    for pc in edits:
        word, term = controls[pc]
        lines.append(f"theorem changed_{pc} : decode {pc} {word:#x} = some ({term}) ∧ "
                     f"decode {pc} {word:#x} ≠ some ({rows[pc][1]}) := by decide +kernel")
    lines.extend(["#print axioms roundTrip", "#print axioms target_exact", ""])
    shutil.copyfile(HERE / "Decode.lean", output / "Decode.lean")
    (output / "Compare.lean").write_text("\n".join(lines), encoding="utf-8")
    return dict(image_sha256=sha256(image.data).hexdigest(), body_sha256=sha256(raw).hexdigest(),
                address=hex(base), instructions=len(rows), branches=len(branches),
                destinations=branches, changed_words=sorted(edits))


def check(lean_bin, output):
    env = dict(os.environ, LEAN_PATH=str(output), PATH=str(lean_bin) + os.pathsep + os.environ["PATH"])
    lean = lean_bin / "lean"
    for name in ("Decode", "Compare"):
        log = output / (name + ".log")
        with log.open("wb") as f:
            for command in ([lean, "-DwarningAsError=true", "-DautoImplicit=false",
                             "-o", name + ".olean", name + ".lean"], [lean_bin / "leanchecker", name]):
                subprocess.run(command, check=True, cwd=output, env=env, stdout=f, stderr=subprocess.STDOUT)
        text = log.read_text()
        require("sorry" not in text and "error:" not in text, f"incomplete proof in {name}")
    for name, deps in [("roundTrip", "propext, Quot.sound"),
                       ("target_exact", "propext, Classical.choice, Quot.sound")]:
        require(f"'NiuePay.A64.{name}' depends on axioms: [{deps}]" in text.splitlines(),
                f"unexpected dependencies for {name}")
    return subprocess.check_output([lean, "--version"], text=True, env=env).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True, help="linked ARM64 measure binary")
    parser.add_argument("--output", type=Path, required=True, help="new directory for proofs and logs")
    parser.add_argument("--lean-bin", type=Path, required=True, help="Lean 4.30 bin directory")
    parser.add_argument("--objdump", type=Path, help="path to llvm-objdump")
    args = parser.parse_args()
    objdump = args.objdump or shutil.which("llvm-objdump")
    if not objdump and shutil.which("xcrun"):
        objdump = subprocess.check_output(["xcrun", "--find", "llvm-objdump"], text=True).strip()
    if not objdump:
        parser.error("pass --objdump with the path to llvm-objdump")
    output = args.output.absolute()
    output.mkdir()
    report = compare(Image(args.image), objdump, output)
    report["llvm"] = subprocess.check_output([objdump, "--version"], text=True).splitlines()[0]
    report["lean"] = check(args.lean_bin.absolute(), output)
    report["source"] = {p.name: sha256(p.read_bytes()).hexdigest() for p in output.glob("*.lean")}
    text = json.dumps(report, sort_keys=True, indent=2)
    (output / "report.json").write_text(text + "\n", encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
