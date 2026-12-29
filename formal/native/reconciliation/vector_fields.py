"""Compare structured operands on both grouped A64 regions.

Read the first matching clause of the pinned Armv9.4-A Sail decoder. A
separate translation of its named fields reconstructs the complete ordered
operand list consumed by the symbolic effect checker. Check all operand
widths, SIMD lanes, flags, addressing modes and absolute branch targets.
This checks decoding, not execution of the Sail instruction definitions.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path

from capstone import arm64_const as a
import z3 as z

if __package__:
    from . import isa_crosscheck as cross, path_evidence, vector_isa
else:
    import isa_crosscheck as cross
    import path_evidence
    import vector_isa

check = vector_isa.check
CONDITIONS = {0: "eq", 1: "ne", 2: "hs", 3: "lo", 8: "hi", 9: "ls"}
VECTOR = {getattr(a, f"ARM64_VAS_{count}{width}"): (count, bits)
          for width, bits, counts in (("B", 8, (1, 8, 16)), ("H", 16, (4, 8)),
                                      ("S", 32, (2, 4)), ("D", 64, (1, 2)))
          for count in counts}
DIRECT = {67, 68, 69, 117, 118, 1009, 1010}


@dataclass(frozen=True)
class Instruction:
    mnemonic: str
    operands: tuple
    flags: bool = False
    condition: int = -1
    writeback: bool = False
    post_index: bool = False


def _register(ins, reg):
    name = ins.reg_name(reg)
    return {"lr": "x30", "fp": "x29"}.get(name, name)


def _observed(effect):
    """Use typed Capstone detail, never the assembly rendering."""
    ins = effect.ins
    args = []
    for op in ins.operands:
        check(not op.ext and op.shift.type == (a.ARM64_SFT_LSL if op.shift.value else 0),
              "unexpected operand modifier")
        if op.type == a.ARM64_OP_REG:
            check(not op.shift.value, "shifted register")
            name = _register(ins, op.reg)
            if op.vas:
                check(op.vas in VECTOR, "unknown vector arrangement")
                args.append(("vec", name, *VECTOR[op.vas], op.vector_index))
            else:
                check(op.vector_index == -1, "unexpected lane")
                args.append(name)
        else:
            check(not op.vas and op.vector_index == -1, "unexpected vector modifier")
            if op.type == a.ARM64_OP_IMM:
                args.append(("imm", op.imm, op.shift.value))
            else:
                check(op.type == a.ARM64_OP_MEM, "unknown operand")
                m = op.mem
                args.append(("mem", _register(ins, m.base),
                             _register(ins, m.index) if m.index else None, m.disp, op.shift.value))
    if ins.mnemonic == "ld1r":
        # Capstone hides the implicit post-index size. Observe the actual
        # base increment supplied to the instruction equivalence checker.
        check(ins.writeback and ins.post_index and len(args) == 2, "LD1R form")
        base = args[1][1]
        step = z.simplify(effect.changes[base] - effect.inputs[base])
        check(z.is_bv_value(step), "nonconstant lane increment")
        args.append(("imm", step.as_long(), 0))
    return Instruction(ins.mnemonic, tuple(args), ins.update_flags,
                       ins.cc-1, ins.writeback, ins.post_index)


def _signed(bits, width):
    sign = 1 << (width-1)
    return (bits ^ sign) - sign


def _general(index, sf=1, allow_sp=False):
    if index == 31:
        return ("sp" if sf else "wsp") if allow_sp else ("xzr" if sf else "wzr")
    return ("x" if sf else "w")+str(index)


def _imm(value, shift=0):
    return ("imm", value, shift)


def _vec(index, bits=8, q=1):
    return ("vec", "v"+str(index), (128 if q else 64)//bits, bits, -1)


def _mask(n, r, s, sf):
    """A64 logical immediate: rotate a run of ones and replicate it."""
    length = ((n << 6) | (s ^ 63)).bit_length()-1
    check(1 <= length <= 5+sf, "reserved mask length")
    width, count = 1 << length, 64 if sf else 32
    ones, shift = (s % width)+1, r % width
    check(ones < width, "reserved mask value")
    elem = (1 << ones)-1
    elem = ((elem >> shift) | (elem << (width-shift))) & ((1 << width)-1)
    return sum(elem << i for i in range(0, count, width))


def _from_fields(tag, fields, pc):
    # Consume every named field, including op selectors already constrained
    # by a fixed mask. A new field or unrecognized encoding leaves no result.
    remaining = fields.copy()
    take = remaining.pop

    def fixed(**values):
        check(all(take(k) == v for k, v in values.items()), f"unsupported selector {tag}")

    def emit(op, *args, flags=False, condition=-1, wb=False, post=False):
        check(not remaining, f"unused fields {tag}: {sorted(remaining)}")
        check(condition == -1 or condition in CONDITIONS, "unexpected condition")
        return Instruction(op, args, bool(flags), condition, wb, post)

    def target(width):
        return _imm(pc + 4*_signed(take(f"imm{width}"), width))

    if tag in (67, 68):
        fixed(op=int(tag == 68))
        return emit("bl" if tag == 68 else "b", target(26))
    if tag == 69:
        cond = take("cond")
        check(cond in CONDITIONS, "unknown branch condition")
        return emit("b."+CONDITIONS[cond], target(19), condition=cond)
    if tag in (117, 118):
        fixed(op=int(tag == 117))
        return emit("cbnz" if tag == 117 else "cbz", _general(take("Rt"), take("sf")), target(19))
    if tag in (1009, 1010):
        fixed(op=int(tag == 1009))
        high = take("b5")
        return emit("tbnz" if tag == 1009 else "tbz", _general(take("Rt"), high),
                    _imm((high << 5) + take("b40")), target(14))
    if tag == 94:
        fixed(Rm=0, Rn=30, M=0, A=0, op=2, Z=0)
        return emit("ret")

    if tag in (6, 7, 9, 14, 15, 16, 17, 18, 19, 20, 21):
        flag = tag in (7, 9, 15, 17, 19, 21)
        subtract = tag in (9, 16, 17, 20, 21)
        fixed(S=int(flag), op=int(subtract))
        immediate = tag >= 18
        sf = take("sf")
        rd = _general(take("Rd"), sf, immediate and not flag)
        rn = _general(take("Rn"), sf, immediate)
        if tag in (6, 7, 9):
            return emit({6: "adc", 7: "adcs", 9: "sbcs"}[tag],
                        rd, rn, _general(take("Rm"), sf), flags=flag)
        if immediate:
            last = _imm(take("imm12"), 12*take("sh"))
        else:
            fixed(imm6=0, shift=0)
            last = _general(take("Rm"), sf)
        if flag and rd in ("xzr", "wzr"):
            return emit("cmp" if subtract else "cmn", rn, last, flags=True)
        return emit(("sub" if subtract else "add")+("s" if flag else ""),
                    rd, rn, last, flags=flag)

    if tag in (40, 41):
        fixed(opc=0 if tag == 40 else 3)
        sf = take("sf")
        rn = _general(take("Rn"), sf)
        mask = _imm(_mask(take("N"), take("immr"), take("imms"), sf))
        if tag == 41:
            fixed(Rd=31)
            return emit("tst", rn, mask, flags=True)
        return emit("and", _general(take("Rd"), sf), rn, mask)
    if tag in (54, 55):
        fixed(N=int(tag == 54), shift=0, imm6=0, opc=1)
        sf = take("sf")
        rd, rn, rm = _general(take("Rd"), sf), take("Rn"), _general(take("Rm"), sf)
        if rn == 31:
            return emit("mvn" if tag == 54 else "mov", rd, rm)
        check(tag == 55, "unhandled ORN")
        return emit("orr", rd, _general(rn, sf), rm)
    if tag == 78:
        fixed(N=1, sf=1, opc=2)
        rd, rn = _general(take("Rd")), _general(take("Rn"))
        r, s = take("immr"), take("imms")
        if s == 63:
            return emit("lsr", rd, rn, _imm(r))
        check(s+1 == r, "unknown UBFM alias")
        return emit("lsl", rd, rn, _imm(64-r))
    if tag in (120, 122):
        fixed(op=1)
        sf = take("sf")
        rhs = _imm(take("imm5")) if tag == 122 else _general(take("Rm"), sf)
        return emit("ccmp", _general(take("Rn"), sf), rhs, _imm(take("nzcv")),
                    flags=True, condition=take("cond"))
    if tag in (187, 188):
        fixed(op=0, o2=int(tag == 188))
        sf, cond = take("sf"), take("cond")
        rd, rn, rm = _general(take("Rd"), sf), take("Rn"), take("Rm")
        if tag == 188 and rn == rm:
            if rn == 31:
                return emit("cset", rd, condition=cond ^ 1)
            return emit("cinc", rd, _general(rn, sf), condition=cond ^ 1)
        return emit("csinc" if tag == 188 else "csel", rd, _general(rn, sf),
                    _general(rm, sf), condition=cond)
    if tag in (691, 782):
        sf = take("sf")
        args = [_general(take(reg), sf) for reg in ("Rd", "Rn", "Rm")]
        if tag == 691:
            fixed(o0=1)
            return emit("msub", *args, _general(take("Ra"), sf))
        fixed(o1=0)
        return emit("udiv", *args)
    if tag == 698:
        fixed(hw=0, opc=2)
        return emit("mov", _general(take("Rd"), take("sf")), _imm(take("imm16")))


    if tag in (485, 603, 605, 607, 608, 611, 617, 620, 623, 630, 648, 655, 656, 665, 678):
        rt, base = take("Rt"), _general(take("Rn"), allow_sp=True)

        def address(offset=0, index=None, shift=0):
            return ("mem", base, index, offset, shift)

        if tag == 485:
            fixed(size=0, S=0, opcode=6, Rm=31, R=0, L=1, Q=1)
            return emit("ld1r", _vec(rt), address(), _imm(1), wb=True, post=True)
        if tag in (603, 605, 607, 608, 611, 617):
            load = tag in (603, 605, 611)
            fixed(L=int(load))
            opc, rt2, displacement = take("opc"), take("Rt2"), _signed(take("imm7"), 7)
            if tag in (611, 617):
                check(opc == 2, "unexpected integer pair size")
                pair, scale = (_general(rt), _general(rt2)), 8
            else:
                check(opc in (1, 2), "unexpected SIMD pair size")
                prefix = "d" if opc == 1 else "q"
                pair, scale = (prefix+str(rt), prefix+str(rt2)), 4 << opc
            if tag == 603:
                return emit("ldp", *pair, address(), _imm(scale*displacement), wb=True, post=True)
            return emit("ldp" if load else "stp", *pair, address(scale*displacement), wb=tag == 607)
        if tag in (655, 656, 665):
            byte = tag == 656
            fixed(size=0 if byte else 3, option_name=3, opc=1)
            dest = "d"+str(rt) if tag == 665 else _general(rt, int(not byte))
            rm, scaled = take("Rm"), take("S")
            check(not (scaled and byte), "unexpected byte scale")
            return emit("ldrb" if byte else "ldr", dest, address(0, _general(rm), 3*scaled))
        if tag == 678:
            fixed(size=0, opc=3)
            return emit("ldur", "q"+str(rt), address(_signed(take("imm9"), 9)))
        simd, load = tag in (620, 623), tag in (620, 630)
        fixed(size=0 if simd else 3, opc=int(load)+2*int(simd))
        return emit("ldr" if load else "str", "q"+str(rt) if simd else _general(rt),
                    address(take("imm12")*(16 if simd else 8)))

    rd = take("Rd")
    if tag == 83:
        fixed(cmode=14)
        q, op = take("Q"), take("op")
        imm = sum(take(name) << j for j, name in enumerate("hgfedcba"))
        if op:
            check(q == 1, "unexpected MOVI type")
            imm = sum(255 << (8*j) for j in range(8) if imm & (1 << j))
        return emit("movi", _vec(rd, 64 if op else 8, q), _imm(imm))
    rn = take("Rn")
    if tag == 32:
        fixed(size=3)
        return emit("addp", "d"+str(rd), _vec(rn, 64))
    if tag == 295:
        sf = take("sf")
        fixed(opcode=6, rmode=0, ftype=sf)
        return emit("fmov", _general(rd, sf), ("d" if sf else "s")+str(rn))

    q = take("Q")
    if tag in (11, 13, 130, 138, 140, 146):
        fixed(U=int(tag in (13, 138, 146)))
        bits = 8 << take("size")
        check(bits < 64 or q == 1, "invalid SIMD arithmetic width")
        dst, left = _vec(rd, bits, q), _vec(rn, bits, q)
        if tag == 130:
            fixed(op=1)
            return emit("cmeq", dst, left, _imm(0))
        if tag == 146:
            fixed(eq=0)
        name = {11: "add", 13: "sub", 138: "cmeq", 140: "cmtst", 146: "cmhi"}[tag]
        return emit(name, dst, left, _vec(take("Rm"), bits, q))
    if tag in (44, 45, 47, 88, 89, 205, 707):
        dst, left = _vec(rd, 8, q), _vec(rn, 8, q)
        if tag == 707:
            return emit("mvn", dst, left)
        rm = take("Rm")
        right = _vec(rm, 8, q)
        if tag == 205:
            shift = take("imm4")
            check(shift < (8 << q), "EXT shift")
            return emit("ext", dst, left, right, _imm(shift))
        if tag in (88, 89):
            fixed(opc2=int(tag == 88))
        else:
            fixed(size={44: 0, 45: 1, 47: 2}[tag])
        if tag == 47 and rn == rm:
            return emit("mov", dst, left)
        name = {44: "and", 45: "bic", 47: "orr", 88: "bsl", 89: "eor"}[tag]
        return emit(name, dst, left, right)
    if tag == 201:
        fixed(imm5=8)
        check(q == 1, "invalid DUP width")
        return emit("dup", _vec(rd, 64), _general(rn))
    if tag in (763, 844):
        fixed(size=0, U=1)
        if tag == 844:
            fixed(op=0)
            return emit("umaxv", "b"+str(rd), _vec(rn, 8, q))
        return emit("uaddlv", "h"+str(rd), _vec(rn, 8, q))
    if tag == 766:
        fixed(o1=0, size=2, U=1)
        return emit("uaddw2" if q else "uaddw", _vec(rd, 64), _vec(rn, 64),
                    _vec(take("Rm"), 32, q))
    if tag == 968:
        fixed(U=1)
        h, b = take("immh"), take("immb")
        check(0 < h < 8, "invalid USHLL size")
        bits = 8 << (h.bit_length()-1)
        return emit("ushll2" if q else "ushll", _vec(rd, 2*bits), _vec(rn, bits, q),
                    _imm(8*h+b-bits))
    if tag == 1022:
        imm5 = take("imm5")
        bits = 8*(imm5 & -imm5)
        check((bits, q) in ((8, 0), (64, 1)), "invalid UMOV width")
        lane = (4*imm5)//bits
        return emit("mov" if q else "umov", _general(rd, q), ("vec", "v"+str(rn), 1, bits, lane))
    raise ValueError(f"unsupported Sail form {tag}")


def _selections(source, words):
    rows = [[word] for word in words]
    decoded = cross.sail_query("decode", source, dict(scope="vector", words=rows,
                                                       spellings=vector_isa.SPELLINGS))
    return {word: (tags[0], fields) for (word,), (tags, fields) in zip(rows, decoded, strict=True)}


def _compare(clauses, word, effect, pc):
    tag, fields = clauses[word]
    try:
        expected = _from_fields(tag, fields, pc)
    except KeyError as exc:
        raise ValueError(f"incomplete or unsupported Sail fields at {pc:#x}") from exc
    observed = _observed(effect)
    if expected != observed:
        raise ValueError(f"operand mismatch at {pc:#x}: {expected} != {observed}")
    return tag, fields, observed



def _target(name, index, tag, ins, bodies):
    if tag not in DIRECT:
        return
    dest = ins.operands[-1][1]
    if tag == 68:
        check(name == "batch" and index == 411 and dest == bodies["scalar"][0],
              "wrong scalar call destination")
    else:
        base, raw = bodies[name]
        check(base <= dest < base+len(raw) and dest % 4 == 0, "nonlocal branch")


def _controls(source, clauses, bodies, effects):
    # Compare modified named fields with the original loaded effect. The
    # changed word is deliberately below both file and instruction pins.
    changed = (
        ("frame", "batch", 0, 10), ("byte_constant", "batch", 72, 5),
        ("vector_destination", "batch", 83, 0), ("index", "batch", 114, 16),
        ("pair_offset", "batch", 118, 15), ("high_half", "batch", 141, 30),
        ("source_register", "batch", 255, 5), ("back_edge", "batch", 269, 5),
        ("branch_condition", "batch", 277, 0), ("lane", "batch", 290, 20),
        ("inverted_condition", "batch", 292, 12), ("bit_number", "batch", 311, 19),
        ("call", "batch", 411, 0), ("pre_index", "scalar", 0, 15),
        ("immediate_shift", "scalar", 52, 22), ("index_scale", "scalar", 93, 12),
        ("nzcv", "scalar", 107, 0), ("extract_start", "scalar", 352, 11),
        ("post_index", "scalar", 1521, 15),
    )
    edits = [int.from_bytes(bodies[name][1][i*4:i*4+4], "little") ^ (1 << bit)
             for _, name, i, bit in changed]
    edits.append(int.from_bytes(bodies["batch"][1][411*4:412*4], "little")+1)
    clauses.update(_selections(source, edits))
    rejected = {}
    for label, name, i, bit in changed:
        op = effects[name][i]
        base, raw = bodies[name]
        word = int.from_bytes(raw[i*4:i*4+4], "little")
        mutated = word ^ (1 << bit)
        check(clauses[word][0] == clauses[mutated][0], "changed Sail family")
        try:
            _compare(clauses, mutated, op, base+4*i)
        except ValueError as exc:
            check(str(exc).startswith("operand mismatch at "), f"unexpected {label} rejection: {exc}")
            rejected[label] = f"{name}[{i}]"
        else:
            raise ValueError(f"accepted {label} mutation")

    # A changed BL with agreeing decoders must still call the real entry.
    base, raw = bodies["batch"]
    word = int.from_bytes(raw[411*4:412*4], "little")+1
    at = base+411*4
    changed, = vector_isa.decode({"batch": (at, word.to_bytes(4, "little"))})["batch"]
    tag, _, decoded = _compare(clauses, word, changed, at)
    try:
        _target("batch", 411, tag, decoded, bodies)
    except ValueError as exc:
        check(str(exc) == "wrong scalar call destination", "unexpected call rejection")
        rejected["scalar_interior"] = str(exc)
    else:
        raise ValueError("accepted interior scalar call")
    return rejected


def audit(image: Path, kind: str, sail: Path, *, mutations=False):
    check(kind in ("chain", "slices"), "invalid grouped driver")
    source = path_evidence.read_regular(sail, 3*1024*1024, "invalid Sail decoder")
    check(sha256(source).hexdigest() == cross.SAIL_SHA256, "wrong Sail revision")
    digest, bodies = vector_isa.regions(image, kind)
    effects = vector_isa.decode(bodies)
    check({n: len(ops) for n, ops in effects.items()} == dict(batch=422, scalar=1527),
          "incomplete grouped regions")
    clauses = _selections(source, (int.from_bytes(raw[i:i+4], "little")
                                   for _, raw in bodies.values() for i in range(0, len(raw), 4)))
    forms, counts = Counter(), Counter()
    for name, ops in effects.items():
        base, raw = bodies[name]
        for index, op in enumerate(ops):
            word = int.from_bytes(raw[index*4:index*4+4], "little")
            tag, fields, ins = _compare(clauses, word, op, base+4*index)
            _target(name, index, tag, ins, bodies)
            forms[tag] += 1
            counts.update(words=1, fields=len(fields), operands=len(ins.operands),
                          direct=int(tag in DIRECT), conditions=int(ins.condition != -1),
                          writes_flags=int(ins.flags), writeback=int(ins.writeback),
                          post_index=int(ins.post_index))
            for arg in ins.operands:
                if isinstance(arg, str):
                    counts["reg"] += 1
                else:
                    counts[arg[0]] += 1
                    if arg[0] == "vec" and arg[-1] >= 0:
                        counts["indexed_lanes"] += 1
    check(counts["words"] == 1949 and forms[68] == 1 and
          sum(counts[k] for k in ("reg", "vec", "mem", "imm")) == counts["operands"],
          "inconsistent operand coverage")
    return dict(kind=kind, image_sha256=digest, words=counts["words"],
                batch_sha256=sha256(bodies["batch"][1]).hexdigest(),
                scalar_sha256=sha256(bodies["scalar"][1]).hexdigest(),
                sail_commit=cross.SAIL_COMMIT, sail_sha256=cross.SAIL_SHA256, clauses=cross.SAIL_CLAUSES,
                coverage=dict(counts), masks={str(k): v for k, v in sorted(forms.items())},
                rejected=_controls(source, clauses, bodies, effects) if mutations else {})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=["chain", "slices"], required=True)
    parser.add_argument("--sail", type=Path, required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

