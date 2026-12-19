"""Encoding correspondence with the pinned Armv9.4-A instrs64.sail.

Check the literal pattern, discriminator order and field slices. This
reader does not interpret the Sail runtime. EXT has a separate bit-vector
comparison because Ghidra represents it as a user-defined operation.
"""
from collections import Counter
from hashlib import sha256
import re

import z3 as z

if __package__:
    from .isa_crosscheck_spec import check
    from .path_evidence import read_regular
else:
    from isa_crosscheck_spec import check
    from path_evidence import read_regular

COMMIT = "329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8"
SHA256 = "f46630385fb146b2f74254566a16528ae2c26d41246fca84beeb49a8d35c7fc8"
# The accepted assembly spellings include the aliases used in this image.
SPELLINGS = {
    6: "adc", 7: "adcs", 11: "add", 14: "add", 15: "adds cmn", 16: "sub",
    17: "cmp subs", 18: "add mov", 19: "cmn", 20: "sub", 21: "cmp", 32: "addp",
    35: "adrp", 40: "and", 41: "tst", 43: "mov", 44: "and", 47: "mov",
    54: "mvn", 55: "mov", 67: "b", 68: "bl", 69: "b.eq b.hi b.hs b.lo b.ne",
    78: "lsl lsr", 83: "movi", 94: "ret", 117: "cbnz", 118: "cbz",
    120: "ccmp", 122: "ccmp", 138: "cmeq", 187: "csel", 188: "cinc cset csinc",
    201: "dup", 205: "ext", 295: "fmov", 485: "ld1r", 603: "ldp", 605: "ldp",
    607: "stp", 608: "stp", 611: "ldp", 616: "stp", 617: "stp",
    620: "ldr", 623: "str", 630: "ldr", 633: "ldrb", 648: "str", 654: "strh",
    655: "ldr", 656: "ldrb", 678: "ldur", 680: "ldur", 687: "stur", 688: "sturb",
    696: "movk", 697: "mov", 698: "mov", 707: "mvn", 968: "ushll ushll2", 1009: "tbnz",
}


def patterns(source):
    clauses = source.split("function clause __DecodeA64_")[1:]
    check(len(clauses) == 1036, "incomplete Sail decoder")
    records = []
    for i, text in enumerate(clauses, 1):
        prefix, body = text.split(f"SEE < {i}) = {{", 1)
        pattern, guard = prefix.split("((pc, (", 1)[1].split(" as __opcode)) if ")
        # Only 661 has a second guard. No audited word matches its bit
        # pattern. Reject any such match before using the simplified table.
        check(bool(guard) == (i == 661), "unexpected Sail guard")
        if pattern.startswith("0b"):
            digits = pattern[2:]
        else:
            bits = {"bitone": "1", "bitzero": "0", "_": "_"}
            digits = "".join(bits[bit] for bit in pattern[1:-1].split(", "))
        check(len(digits) == 32, "wrong Sail instruction width")
        body = body.split("\n}", 1)[0]
        fields = re.findall(r"let (\w+) = Slice\(__opcode, (\d+), (\d+)\);", body)
        check(body.strip().startswith(f"SEE = {i};"), "misordered Sail tag")
        fns = re.findall(r"\n\s*decode_(\w+)\(", body)
        mask = int(re.sub("[10]", "1", digits).replace("_", "0"), 2)
        records.append((mask, int(digits.replace("_", "0"), 2), i, fields, fns))
    return records


def extract(clause, word, *, spellings=SPELLINGS):
    mask, fixed, tag, fields, fns = clause
    check(len(fns) == 1 and tag in spellings and word & mask == fixed, "unmapped Sail clause")
    values = {}
    covered = mask
    rebuilt = fixed
    for name, low, size in fields:
        i, n = int(low), int(size)
        check(0 < n <= 32-i and name not in values, "bad Sail bit field")
        values[name] = (word >> i) & ((1 << n)-1)
        rebuilt |= values[name] << i
        covered |= ((1 << n)-1) << i
    check(covered == 0xffffffff and rebuilt == word, "incomplete Sail field reconstruction")
    return values


def ext(effect, parts):
    # Sail reads V[m] as the high half and V[n] as the low half.
    # Derive the 16 result bytes directly from the encoded fields.
    check(parts["Q"] == 1 and 0 <= parts["imm4"] < 16, "wrong EXT shape")
    regs = [z.BitVec("pre_q" + str(parts[k]), 128) for k in ("Rn", "Rm")]
    lanes = [z.Extract(8*i+7, 8*i, reg) for reg in regs for i in range(16)]
    start = parts["imm4"]
    result = z.Concat(*reversed(lanes[start:start+16]))
    dst = "q" + str(parts["Rd"])
    check(set(effect.changes) == {"pc", dst} and not effect.memory, "unexpected EXT state")
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=30000)
    solver.add(result != effect.changes[dst])
    check(solver.check() == z.unsat, "wrong EXT byte order")


def audit(path, regions):
    raw = read_regular(path, 3*1024*1024, "invalid Sail file")
    check(sha256(raw).hexdigest() == SHA256, "wrong Sail revision")
    records = patterns(raw.decode())
    counts = Counter()
    aliases = Counter()
    for instructions in regions.values():
        for effect in instructions:
            word = int.from_bytes(effect.ins.bytes, "little")
            hits = [r for r in records if word & r[0] == r[1]]
            ids = tuple(r[2] for r in hits)
            check(ids and 661 not in ids and (len(ids) == 1 or ids in ((83,84,772), (485,487))),
                  "unknown or ambiguous Sail encoding")
            tag = ids[0]
            fields = extract(hits[0], word)
            check(effect.ins.mnemonic in SPELLINGS[tag].split(), "Sail instruction family mismatch")
            if len(ids) > 1:
                aliases[str(ids)] += 1
            if tag == 205:
                ext(effect, fields)
            counts[tag] += 1
    check(set(counts) == set(SPELLINGS) and counts.total() == 1448 and counts[205] == 16,
          "incomplete Sail coverage")
    return dict(commit=COMMIT, sha256=SHA256, clauses=len(records), words=counts.total(),
                first_masks={str(k):v for k,v in sorted(counts.items())}, overlapping=aliases,
                ext=counts[205])

