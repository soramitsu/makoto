"""Bind the linked deferred-maintenance symbol to Lean and LLVM independently."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import struct
import subprocess

if __package__:
    from . import arm, grouped_arm
else:
    import arm
    import grouped_arm

COUNT = 354
BODY = "61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2"
# Anchor LLVM operands as data too, even when no Lean process is run.
OPERANDS = "00f1ce4720848787880eae36f034225c54f7974ba5ee36d848ede6d28a7a174f"
require = arm.require


def operation(text, _word, base, count):
    """Use only LLVM's mnemonic and operands. The binary word is checked in Lean."""
    op, *rest = text.split(maxsplit=1)
    args = "".join("".join(rest).split())
    imm = r"#(0x[0-9a-f]+|[0-9]+)"
    address = r"\[(sp|x\d+)(?:," + imm + r")?\]"
    label = r"(0x[0-9a-f]+)"

    def reg(name):
        if name == "sp":
            return 31
        require(int(name[1:]) < 31, "invalid base register")
        return int(name[1:])

    def target(addr):
        offset = int(addr, 16) - base
        require(0 <= offset < count * 4 and offset % 4 == 0, "bad deferred branch destination")
        return offset // 4

    if text == "ret":
        return ".ret"
    if op in ("sub", "add") and (m := re.fullmatch("sp,sp," + imm, args)):
        return f".{op}Sp {int(m[1], 0)}"
    if op in ("stp", "ldp") and (m := re.fullmatch(r"x(\d+),x(\d+)," + address, args)):
        return f".{op} {int(m[1])} {int(m[2])} {reg(m[3])} {int(m[4] or '0', 0)}"
    if op in ("str", "ldr") and (m := re.fullmatch(r"x(\d+)," + address, args)):
        return f".{op} {int(m[1])} {reg(m[2])} {int(m[3] or '0', 0)}"
    if op == "ldr" and (m := re.fullmatch(r"x(\d+),\[x(\d+),x(\d+),lsl#(?:3|0x3)\]", args)):
        return f".indexed false {int(m[1])} {int(m[2])} {int(m[3])}"
    if op == "ldrb" and (m := re.fullmatch(r"w(\d+),\[x(\d+),x(\d+)\]", args)):
        return f".indexed true {int(m[1])} {int(m[2])} {int(m[3])}"
    if op in ("mov", "mvn", "neg", "cmp", "cmn") and (m := re.fullmatch(r"x(\d+),x(\d+)", args)):
        return f".{op} {int(m[1])} {int(m[2])}"
    if op == "mov" and (m := re.fullmatch(r"([wx])(\d+)," + imm, args)):
        return f".imm {str(m[1] == 'w').lower()} {int(m[2])} {int(m[3], 0)}"
    if op in ("lsr", "sub", "add") and (m := re.fullmatch(r"x(\d+),x(\d+)," + imm, args)):
        return f".{op if op == 'lsr' else op + 'Imm'} {int(m[1])} {int(m[2])} {int(m[3], 0)}"
    if op == "and" and (m := re.fullmatch(r"w(\d+),w(\d+)," + imm, args)):
        return f".andImm {int(m[1])} {int(m[2])} {int(m[3], 0)}"
    if op in ("add", "sub", "adds", "subs", "adc") and (
            m := re.fullmatch(r"x(\d+),x(\d+),x(\d+)", args)):
        return f".{op} {int(m[1])} {int(m[2])} {int(m[3])}"
    if op == "adcs" and (m := re.fullmatch(r"x(\d+),x(\d+),xzr", args)):
        return f".adcs {int(m[1])} {int(m[2])} 31"
    if op in ("cmp", "tst") and (m := re.fullmatch(r"w(\d+)," + imm, args)):
        return f".{'cmpImm' if op == 'cmp' else 'tst'} {int(m[1])} {int(m[2], 0)}"
    if op == "cmn" and (m := re.fullmatch(r"x(\d+)," + imm + r"(,lsl#(?:12|0xc))?", args)):
        return f".cmnImm {int(m[1])} {int(m[2], 0) << (12 if m[3] else 0)}"
    if op == "ccmp" and (m := re.fullmatch(r"x(\d+),x(\d+),#(?:0|0x0),hs", args)):
        return f".ccmpHs {int(m[1])} {int(m[2])}"
    if op == "ccmp" and (m := re.fullmatch(r"w(\d+)," + imm + r",#(?:0|0x0),eq", args)):
        return f".ccmpEqImm {int(m[1])} {int(m[2], 0)}"
    if op == "cset" and (m := re.fullmatch(r"w(\d+),hs", args)):
        return f".cset {int(m[1])} .hs"
    if op == "cinc" and (m := re.fullmatch(r"x(\d+),x(\d+),(hs|eq)", args)):
        return f".cinc {int(m[1])} {int(m[2])} .{m[3]}"
    if op == "csinc" and (m := re.fullmatch(r"x(\d+),x(\d+),xzr,eq", args)):
        return f".csinc {int(m[1])} {int(m[2])} 31 .eq"
    if op == "csel" and (m := re.fullmatch(r"x(\d+),x(\d+),x(\d+),ne", args)):
        return f".csel {int(m[1])} {int(m[2])} {int(m[3])} .ne"
    if op in ("b", "b.eq", "b.ne", "b.hs", "b.lo", "b.hi") and re.fullmatch(label, args):
        return (".jump" if op == "b" else ".bCond " + op[1:]) + f" {target(args)}"
    if op in ("cbz", "cbnz") and (m := re.fullmatch(r"([wx])(\d+)," + label, args)):
        return (f".cbz {str(m[1] == 'w').lower()} {str(op == 'cbnz').lower()} "
                f"{int(m[2])} {target(m[3])}")
    if op == "tbnz" and (m := re.fullmatch(r"w(\d+)," + imm + "," + label, args)):
        return f".tbnz {int(m[1])} {int(m[2], 0)} {target(m[3])}"
    raise ValueError("unsupported deferred instruction " + text)


def listing(image: Path, out: Path, objdump=None, *, saved=None):
    """Use local objdump for a fresh listing or validate a retained listing as data."""
    binary = arm.Image(image)
    base, raw = binary.symbol(arm.SYMBOL)
    require(raw == arm.linked(image) and len(raw) == COUNT * 4 and sha256(raw).hexdigest() == BODY,
            "different deferred batch")
    log = out / "deferred-llvm.txt"
    if saved is not None:
        text = saved.read_text(encoding="utf-8")
        ops = grouped_arm.parse_listing(text, base, raw, count=COUNT, parse=operation)
        log.write_text(text, encoding="utf-8")
    else:
        objdump = objdump or shutil.which("llvm-objdump") or subprocess.check_output(
            ["xcrun", "--find", "llvm-objdump"], text=True).strip()
        ops = grouped_arm.disassemble(objdump, binary.data, base, raw, log, count=COUNT, parse=operation)
    require(sha256(("\n".join(ops) + "\n").encode()).hexdigest() == OPERANDS,
            "changed deferred LLVM operands")
    return raw, ops


# One changed word per example. A legal replacement must retain its actual
# operands in the result. Unsupported encodings must not alias the old operation.
CHANGES = {
    12: (1 << 24, ".cbz false false 10 345"),
    31: (1 << 10, ".ldr 10 31 152"),
    49: (1 << 21, ".mov 8 19"),
    53: (1 << 5, ".bCond .hi 128"),
    54: (1 << 22, ".cmnImm 17 32"),
    55: (1, ".bCond .lo 127"),
    67: (1 << 24, ".cbz false true 19 221"),
    73: (1 << 5, ".add 11 2 4"),
    76: (1 << 16, ".indexed false 11 5 9"),
    88: (1 << 16, ".ccmpEqImm 1 10"),
    101: (1 << 29, ".add 10 11 10"),
    102: (1 << 13, ".cinc 9 9 .eq"),
    108: (1 << 5, ".bCond .ne 77"),
    110: (1 << 16, ".subs 2 2 17"),
    111: (1 << 16, ".ccmpHs 2 6"),
    122: (1 << 10, ".addImm 8 8 0"),
    125: (1, ".bCond .eq 76"),
    130: (1 << 16, ".indexed true 7 20 9"),
    137: (1, ".bCond .ne 183"),
    167: (1 << 19, ".tbnz 6 1 305"),
    181: (1 << 5, ".bCond .ne 129"),
    214: (1, ".bCond .eq 130"),
    233: (1 << 16, ".adc 11 15 10"),
    236: (1 << 16, ".sub 15 15 24"),
    241: (1 << 5, ".adc 15 29 15"),
    249: (1 << 5, ".imm true 1 5"),
    327: (1 << 16, ".neg 15 14"),
    330: (1 << 16, ".adc 16 17 17"),
    335: (1 << 5, ".adc 16 29 16"),
    340: (1 << 16, ".adc 12 26 13"),
    341: (1 << 15, ".stp 12 11 0 32"),
    344: (1 << 10, ".str 13 0 80"),
}
INVALID = {
    0: 1 << 10,       # frame size
    1: 1 << 21,       # negative pair offset
    7: 1 << 10,       # shifted move
    11: 1 << 10,      # bitfield end
    15: 1 << 4,       # reserved condition bit
    31: 1 << 23,      # other addressing mode
    49: 1 << 16,      # platform register x18
    76: 1 << 12,      # unscaled indexed load
    88: 1,            # nonzero alternate flags
    102: 1 << 16,     # dissimilar CINC sources
    110: 1 << 10,     # shifted subtraction
    111: 1 << 12,     # different CCMP condition
    130: 1 << 13,     # changed extension
    155: 1 << 16,     # nonzero ADCS operand
    156: 1 << 12,     # other CSET condition
    167: 1 << 24,     # TBZ
    233: 1 << 10,     # ADC subopcode
    266: 1 << 16,     # nonzero CSINC operand
    267: 1 << 10,     # unmodeled TST mask
    268: 1 << 12,     # other CSEL condition
    346: 3 << 10,     # aliased pair destinations
    352: 1 << 31,     # narrow stack operation
    353: 1 << 5,      # alternate return register
}


def controls(words, ops):
    lines = []
    for pc, (bit, expected) in CHANGES.items():
        require(ops[pc] != expected, f"ineffective edit at {pc}")
        lines.append(f"example : decode {pc} {words[pc] ^ bit:#x} = some ({expected}) := by rfl")
    for pc, bit in INVALID.items():
        lines.append(f"example : decode {pc} {words[pc] ^ bit:#x} = none := by rfl")
    return "\n".join(lines)


def generate(image: Path, out: Path, objdump=None, *, saved=None):
    """Emit the decoder certificate from a fresh LLVM export or a checked data copy."""
    raw, ops = listing(image, out, objdump, saved=saved)
    words = struct.unpack(f"<{COUNT}I", raw)
    destinations = {str(pc): int(op.split()[-1]) for pc, op in enumerate(ops)
                    if op.split()[0] in (".jump", ".bCond", ".cbz", ".tbnz")}
    require(len(destinations) == 67, "wrong branch count")
    code = Path(__file__).with_name("DeferredCode.lean.in").read_text(encoding="utf-8")
    for key, text in (("BYTES", ", ".join(map(str, raw))), ("WORDS", ", ".join(map(hex, words))),
                      ("LLVM", ",\n  ".join(ops)), ("CONTROLS", controls(words, ops))):
        token = "@" + key + "@"
        require(code.count(token) == 1, "missing or repeated token " + token)
        code = code.replace(token, text)
    (out / "DeferredCode.lean").write_text(code, encoding="utf-8")
    return {
        "body_sha256": BODY, "instructions": COUNT, "branches": len(destinations),
        "destinations": destinations, "constructors": len({op.split()[0] for op in ops}),
        "changes": sorted(CHANGES), "invalid": sorted(INVALID),
        "llvm_sha256": sha256((out / "deferred-llvm.txt").read_bytes()).hexdigest(),
        "module_sha256": sha256(code.encode()).hexdigest(),
    }
