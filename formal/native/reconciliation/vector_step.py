"""Replay the linked record_batch NEON loop against blocked.h on symbolic rows.

Word numbers are relative to the public entry.  The cutpoints are 72 (initial
layout), 83 (group), 114 (eight rows), 270 (reduction), 280 and 368.  Assume
stable, readable input objects of the supplied lengths and a separate writable
stack frame.  Addresses are checked before supplying symbolic load values.
Capstone decoding, these instruction semantics, the transcription of blocked.h
and Z3 are trusted. This is a local equivalence check, not an ISA model.
"""
import argparse
import sys
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import capstone as cs
from capstone import arm64 as a
import z3 as z

if __package__:
    from . import arm
else:
    import arm

import core_binding

HEADER = Path(__file__).resolve().parents[3] / "crates/makoto-cgen/benchmarks/reconciliation/blocked.h"
SOURCE_SHA = "4e714664b367140fc5dfa92df2ad18bfb73405fcb6c6ddda42a8c436dc8aefad"
BATCH_SHA = {
    "chain": "f64bd79044fdaa23181b7fc7f4b5566fda343d8e1c47e4facb594387354c872d",
    "slices": "22376febd1da629fd9247640c5f3591c03f9e3c8e35d24a6d197c6f4cef23814",
}
STEP_SHA = "6ff045437b6a82f66b28579545781b722d7208000a67117c71d7992599e3716b"
INNER_SHA = "7bbe862323e7e9799c2473526af75d938fb33f58d8b296b6c99ca80cac4ee2ab"
COLUMNS = ("k", "s", "c", "w", "n", "ac", "af", "f")
# Register pairs for the low words and carry words, each with two lanes.
SUMS = {"total": (17, 18), "pc": (7, 16), "mc": (21, 23), "mw": (20, 22)}
ACC = (5, 6, 24, *(r for pair in SUMS.values() for r in pair))
CONSTANTS = (1, 7, 15, 4, 11)
BIASES = {"n": (25, 48), "ac": (12, 32), "c": (14, 48),
          "af": (15, 32), "s": (9, 48), "w": (30, 32)}
TABLE = {98: "k", 100: "f", 101: "c", 102: "s", 103: "n",
         104: "w", 105: "ac", 106: "af"}
LOADS = {114: "k", 118: "n", 121: "ac", 125: "c", 126: "af", 130: "s", 135: "w",
         186: "n", 187: "ac", 189: "c", 190: "af", 193: "s", 195: "w", 215: "f"}
STACK = {73: ("ldr", 0x108), 74: ("stp", 0x58), 80: ("ldp", 0xe8), 81: ("stp", 0x68),
         82: ("str", 0x98), 97: ("str", 0x50), 99: ("ldr", 0x40), 270: ("ldr", 0x50)}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _prove(label, claim, *premises):
    goal = z.simplify(claim)
    if z.is_true(goal):
        return
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=60000)
    solver.add(*premises, z.Not(goal))
    status = solver.check()
    require(status == z.unsat, f"{label}: counterexample check {status}")


def _bv(x, bits=64):
    return z.BitVecVal(x, bits)


def _wide(x, width=128):
    return z.ZeroExt(width - x.size(), x)


def _lane(x, j, width):
    return z.Extract((j+1)*width-1, j*width, x)


def _pack(items):
    # Increasing addresses correspond to increasing lane numbers.
    return z.Concat(*reversed(tuple(items)))


def _mask(test, width=64):
    return z.If(test, _bv(-1, width), _bv(0, width))


def _common(descriptors, totals, length, ledger):
    require(len(descriptors) == 8 and len(totals) == 12, "wrong vector entry arity")
    x = {f"x{j}": d for j, d in enumerate(descriptors[:7], 1)}
    x.update(x0=length, x28=totals[0], x11=totals[1], x23=totals[2])
    if ledger is not None:
        x["x19"] = ledger
    stack = {0x40: descriptors[7], 0x78: totals[6], 0x80: totals[5],
             0x88: totals[4], 0x90: totals[3]}
    return x, stack


def _initial(descriptors, totals, length, ledger):
    x, stack = _common(descriptors, totals, length, ledger)
    x.update(x9=totals[9], x10=totals[10], x22=_bv(0), x24=_bv(0))
    stack.update({0xe8: totals[7], 0xf0: totals[8], 0x108: totals[11]})
    return x, stack


def _matches(actual, expected):
    return z.And(*[actual[key] == value for key, value in expected.items()])


def entry72(regs, stack, descriptors, totals, length, ledger=None):
    """Predicate consumed by the independent public entry check.

    Registers use xN keys. Stack keys are byte displacements from the current
    SP. Descriptors follow the column order and totals follow arm.FIELDS.
    """
    x, slots = _initial(descriptors, totals, length, ledger)
    return z.And(_matches(regs, x), _matches(stack, slots))


def _group(inputs, i):
    x, stack = _common(*inputs)
    totals = inputs[1]
    x.update(x22=i, x24=i*8, x17=i+256)
    stack.update({0x58: totals[11], 0x60: totals[10], 0x68: totals[8],
                  0x70: totals[9], 0x98: totals[7]})
    v = {n: _wide(_bv(b * 0x0101010101010101)) for n, b in enumerate(CONSTANTS)}
    return x, stack, v


def _inner(inputs, pointers, i, iteration, acc):
    x, stack, v = _group(inputs, i)
    stack[0x50] = x.pop("x28")
    x.update(x20=i + 8*iteration, x26=x.pop("x17"), x27=pointers["k"], x28=pointers["f"])
    for name, (reg, bias) in BIASES.items():
        x[f"x{reg}"] = pointers[name] + bias + 64*iteration
    return x, stack, v | acc


_SHAPES = {a.ARM64_VAS_16B: "16b", a.ARM64_VAS_8B: "8b", a.ARM64_VAS_1B: "1b",
           a.ARM64_VAS_8H: "8h", a.ARM64_VAS_4H: "4h", a.ARM64_VAS_4S: "4s",
           a.ARM64_VAS_2S: "2s", a.ARM64_VAS_2D: "2d"}


def _name(ins, reg):
    name = ins.reg_name(reg)
    return {"lr": "x30", "fp": "x29"}.get(name, name)


def _operand(ins, op):
    require(not (op.ext or op.shift.type or op.shift.value), "unexpected shift or extension")
    if op.type == a.ARM64_OP_IMM:
        return "imm", op.imm
    if op.type == a.ARM64_OP_MEM:
        return "mem", op.mem
    require(op.type == a.ARM64_OP_REG, "unexpected operand type")
    name = _name(ins, op.reg)
    require(name[0] in "xwvqdbhs" and name[1:].isdigit(), "unhandled register")
    n = int(name[1:])
    if name[0] in "xw":
        require(0 <= n <= 30 and not op.vas, "unexpected integer register")
        return name[0], f"x{n}"
    require(0 <= n <= 31, "unexpected SIMD register")
    if name[0] == "v":
        require(op.vas in _SHAPES, "unknown lane arrangement")
        return _SHAPES[op.vas], n
    require(not op.vas, "unexpected scalar arrangement")
    return name[0], n


def _neon(mn, shape, args, v):
    """Interpret the admitted SIMD forms, including destination zeroing."""
    dst, src = args[:2]
    if mn == "movi" and shape in ("8b imm", "2d imm"):
        require((shape == "2d imm" and src == 0) or
                (shape == "8b imm" and 0 <= src < 256), "invalid movi")
        return _wide(_pack([_bv(src, 8)] * 8))
    left = v[src]
    if mn == "mov" and shape == "8b 8b":
        return _wide(_lane(left, 0, 64))
    if mn in ("umaxv", "uaddlv"):
        require((mn == "umaxv" and shape in ("b 8b", "b 16b")) or
                (mn == "uaddlv" and shape == "h 8b"), "bad horizontal reduction")
        lanes = [_lane(left, j, 8) for j in range(16 if shape == "b 16b" else 8)]
        if mn == "uaddlv":
            return _wide(sum(_wide(b, 16) for b in lanes))
        top = lanes[0]
        for b in lanes[1:]:
            top = z.If(z.UGT(top, b), top, b)
        return _wide(top)

    if mn in ("ushll", "ushll2"):
        require(args[2] == 0 and (mn, shape) in {
            ("ushll", "8h 8b imm"), ("ushll", "4s 4h imm"), ("ushll2", "4s 8h imm")
        }, "unexpected widen shape or shift")
        width = 8 if shape.startswith("8h") else 16
        first = 0 if mn == "ushll" else 64 // width
        return _pack(_wide(_lane(left, first+j, width), width*2) for j in range(64//width))
    if mn in ("uaddw", "uaddw2"):
        require((mn, shape) in {("uaddw", "2d 2d 2s"), ("uaddw2", "2d 2d 4s")},
                "unexpected widen-add shape")
        first = 0 if mn == "uaddw" else 2
        return _pack(_lane(left, j, 64) + _wide(_lane(v[args[2]], first+j, 32), 64)
                     for j in range(2))

    if mn == "cmeq" and shape == "2d 2d imm":
        require(args[2] == 0, "unexpected cmeq immediate")
        right = _bv(0, 128)
    else:
        require(shape in ("8b 8b 8b", "16b 16b 16b", "2d 2d 2d"), "unexpected SIMD shape")
        right = v[args[2]]
    if shape in ("8b 8b 8b", "16b 16b 16b") and mn in ("and", "orr", "eor", "bic", "bsl"):
        if mn == "and":
            result = left & right
        elif mn == "orr":
            result = left | right
        elif mn == "eor":
            result = left ^ right
        elif mn == "bic":
            result = left & ~right
        else:
            result = (v[dst] & left) | (~v[dst] & right)
        return _wide(_lane(result, 0, 64)) if shape.startswith("8b") else result

    require((shape == "2d 2d 2d" and mn in ("add", "sub", "cmhi", "cmtst", "cmeq")) or
            (shape == "8b 8b 8b" and mn in ("add", "cmeq")) or
            (shape == "2d 2d imm" and mn == "cmeq"), "unsupported lane operation")
    width, lanes = (8, 8) if shape.startswith("8b") else (64, 2)

    def binary(x, y):
        if mn == "add":
            return x + y
        if mn == "sub":
            return x - y
        if mn == "cmhi":
            return _mask(z.UGT(x, y), width)
        if mn == "cmtst":
            return _mask((x & y) != 0, width)
        return _mask(x == y, width)

    return _wide(_pack(binary(_lane(left, j, width), _lane(right, j, width))
                       for j in range(lanes)))


def _decode(fragment):
    require(len(fragment) == 4*(280-72), "wrong vector fragment length")
    decoder = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    result = {}
    for pc, ins in enumerate(decoder.disasm(fragment, 72*4), 72):
        require(ins.address == 4*pc and ins.size == 4 and not ins.writeback and
                bool(ins.update_flags) == (pc in (95, 268, 276)), f"unsupported mode at {pc}")
        for n, operand in enumerate(ins.operands):
            require(operand.vector_index == (0 if (pc, n) == (274, 1) else -1), "bad lane index")
        require(ins.operands, f"unsupported operand-free instruction at {pc}")
        shape, args = zip(*(_operand(ins, op) for op in ins.operands))
        result[pc] = ins, " ".join(shape), args
    require(len(result) == 208, "incomplete ARM64 decoding")
    return result


class _Replay:
    def __init__(self, fragment):
        self.code = _decode(fragment)
        self.descriptors = {name: z.BitVec("desc_"+name, 64) for name in COLUMNS}
        self.pointers = {name: z.BitVec("data_"+name, 64) for name in COLUMNS}
        self.rows = {name: [z.BitVec(f"{name}_{row}", 8 if name in ("k", "f") else 64)
                            for row in range(8)] for name in COLUMNS}
        self.offsets = dict.fromkeys(COLUMNS, 0)
        self.reads = self.loaded_bytes = 0
        self.length = z.BitVec("length", 64)
        totals = [z.BitVec("total_"+name, 64) for name in arm.FIELDS]
        self.inputs = list(self.descriptors.values()), totals, self.length, z.BitVec("ledger", 64)
        self.i, self.iteration = z.BitVecs("i iteration", 64)
        self.j = self.i + 8*self.iteration
        self.group = z.And(z.ULE(self.length, 65535), z.ULE(self.i, 65535-256),
                           z.ULE(self.i+256, self.length))
        self.in_step = z.ULT(self.iteration, 32)

    def memory(self, pc, ins, shape, args, state):
        x, stack, v = state
        mem = args[-1]
        base = _name(ins, mem.base)
        if pc in STACK:
            op, disp = STACK[pc]
            pair = op in ("stp", "ldp")
            require(ins.mnemonic == op and shape == ("x x mem" if pair else "x mem")
                    and base == "sp" and not mem.index and mem.disp == disp,
                    f"stack access at {pc}")
            for index, reg in enumerate(args[:-1]):
                if op.startswith("st"):
                    stack[disp + 8*index] = x[reg]
                else:
                    x[reg] = stack[disp + 8*index]
            return
        address = x[base] + mem.disp
        if mem.index:
            address += x[_name(ins, mem.index)]
        if pc in TABLE:
            column = TABLE[pc]
            require(ins.mnemonic == "ldr" and shape == "x mem", f"descriptor load at {pc}")
            _prove(f"address of {column} descriptor", address == self.descriptors[column])
            x[args[0]] = self.pointers[column]
            return
        column = LOADS[pc]
        small = column in ("k", "f")
        require((ins.mnemonic, shape) == (("ldr", "d mem") if small else ("ldp", "q q mem")),
                f"vector load at {pc}")
        width, count = (1, 8) if small else (8, 2)
        for index, reg in enumerate(args[:-1]):
            offset = self.offsets[column]
            require(offset + count <= 8, f"excess {column} read")
            _prove(f"row address at {pc}.{index}",
                   address + index*width*count == self.pointers[column] + width*(self.j + offset))
            v[reg] = _wide(_pack(self.rows[column][offset:offset+count]))
            self.offsets[column] += count
            self.reads += 1
            self.loaded_bytes += count*width

    def run(self, start, stop, initial):
        x, stack, v = (q.copy() for q in initial)
        state = x, stack, v
        branch = None
        for pc in range(start, stop):
            ins, shape, args = self.code[pc]
            op = ins.mnemonic
            dst = args[0]
            # Memory base SP is allowed, writeback is forbidden at decode.
            # The slice neither consumes nor changes the platform register
            # or frame pointer, including through W aliases.
            require(dst not in ("sp", "x18", "x29") and not
                    (op == "ldp" and args[1] in ("x18", "x29")), f"ABI register at {pc}")
            if pc in STACK or pc in TABLE or pc in LOADS:
                require(shape.endswith("mem"), f"missing memory operand at {pc}")
                self.memory(pc, ins, shape, args, state)
            elif pc in (95, 268):
                require((op, shape) == ("cmp", "x x"), f"missing loop comparison at {pc}")
                carry = z.UGE(x[dst], x[args[1]])
            elif pc == 276:
                require((op, shape) == ("tst", "w imm"), "missing reduction test")
                zero = (_lane(x[dst], 0, 32) & args[1]) == 0
            elif pc in (96, 269, 277):
                expected, target = {96: ("b.hs", 271), 269: ("b.lo", 114), 277: ("b.ne", 368)}[pc]
                require((op, shape, dst) == (expected, "imm", 4*target), f"branch at {pc}")
                branch = z.Not(zero) if pc == 277 else carry if pc == 96 else z.Not(carry)
            elif (op, shape) == ("mov", "w imm"):
                x[dst] = _wide(_bv(args[1], 32), 64)
            elif (op, shape) == ("mov", "x x"):
                x[dst] = x[args[1]]
            elif op == "add" and shape in ("x x imm", "x x x"):
                x[dst] = x[args[1]] + (args[2] if shape.endswith("imm") else x[args[2]])
            elif (op, shape) == ("orr", "w w w"):
                x[dst] = _wide(_lane(x[args[1]] | x[args[2]], 0, 32), 64)
            elif (op, shape) in (("fmov", "w s"), ("umov", "w 1b")):
                x[dst] = _wide(_lane(v[args[1]], 0, 32 if op == "fmov" else 8), 64)
            elif shape.split()[0] in ("8b", "16b", "8h", "4s", "2d", "b", "h"):
                v[dst] = _neon(op, shape, args, v)
            else:
                raise ValueError(f"unsupported instruction at {pc}: {op} {shape}")
        return state, branch


def _reference(rows, acc):
    """Literal per-row transcription, independent of the instruction schedule."""
    payments, flags = [], []
    bad = [_lane(acc[24], j, 64) for j in range(2)]
    sums = {r: [_lane(acc[r], j, 64) for j in range(2)] for pair in SUMS.values() for r in pair}
    for r in range(8):
        k, s, c, w, n, ac, af, f = (rows[name][r] for name in COLUMNS)
        payments.append(_lane(acc[5], r, 8) + k)
        mask = z.If(k == 1, _bv(15, 8), _bv(7, 8))
        expected = z.If(k == 1, _bv(11, 8), _bv(4, 8))
        flags.append(_lane(acc[6], r, 8) | ((f & mask) ^ expected))

        j = r % 2
        p = _mask(z.UGT(n, 0))
        mismatch = (ac ^ n) | (af ^ c) | w
        bad[j] |= ((s - c) ^ w) | _mask(z.UGT(c, s)) | (p & mismatch) | (_wide(k, 64) + p)
        for name, value in (("total", n), ("pc", c & p), ("mc", c & ~p), ("mw", w)):
            low, carry = SUMS[name]
            sums[low][j] += value
            sums[carry][j] -= _mask(z.ULT(sums[low][j], value))
    return {5: _wide(_pack(payments)), 6: _wide(_pack(flags)), 24: _pack(bad),
            **{n: _pack(pair) for n, pair in sums.items()}}



def _state(label, actual, expected):
    for a0, e0, section in zip(actual, expected, ("x", "stack", "v"), strict=True):
        _prove(f"{label} {section}", _matches(a0, e0))


def _replay(fragment):
    m = _Replay(fragment)
    i, t = m.i, m.iteration
    inputs = m.inputs
    blank = {r: _bv(0, 128) for r in ACC}
    acc = {r: _wide(z.BitVec(f"acc{r}", 64 if r in (5, 6) else 128)) for r in ACC}

    # Only the live inputs are populated at each cut. Reading stale scratch
    # state fails immediately instead of treating it as zero.
    start = (*_initial(*inputs), {})
    first, _ = m.run(72, 83, start)
    _state("initial group", first, _group(inputs, _bv(0)))
    head, skipped = m.run(83, 114, _group(inputs, i))
    _prove("empty group bypass", z.Not(skipped), m.group)
    _state("first step", head, _inner(inputs, m.pointers, i, 0, blank))

    step, repeat = m.run(114, 270, _inner(inputs, m.pointers, i, t, acc))
    require(m.offsets == dict.fromkeys(COLUMNS, 8) and (m.reads, m.loaded_bytes) == (26, 400),
            "incomplete row reads")
    _prove("row range", z.And(z.ULE(i, m.j), z.ULT(m.j, m.j+8), z.ULE(m.j+8, i+256),
                              z.ULE(m.j+8, m.length)), m.group, m.in_step)
    _prove("step back edge", repeat == z.ULT(t, 31), m.group, m.in_step)
    _state("next step", step, _inner(inputs, m.pointers, i, t+1, {}))
    expected = _reference(m.rows, acc)
    for reg in ACC:
        _prove(f"accumulator v{reg}", step[2][reg] == expected[reg])

    # The induction result reaches t=32. Check the reductions for every
    # accumulator, including noncanonical tag bytes and both 64-bit bad lanes.
    done = _inner(inputs, m.pointers, i, 32, acc)
    reduced, fallback = m.run(270, 278, done)
    _prove("group rejection", fallback == z.Or(acc[6] != 0, acc[24] != 0))
    x, stack, v = _group(inputs, i)
    del x["x17"]
    x.update(x20=i+256, x26=i+256)
    stack[0x50] = x["x28"]
    _state("rejected group", reduced, (x, stack, v))
    ready, _ = m.run(278, 280, reduced)
    x["x9"] = sum(_wide(_lane(acc[5], n, 8), 64) for n in range(8))
    _state("accepted group", ready, (x, stack, v | {r: acc[r] for r in ACC if r not in (5, 6)}))
    return dict(words=len(m.code), inner_words=270-114, group_rows=256, step_rows=8,
                iterations=32, step_loads=len(LOADS), step_register_reads=m.reads,
                step_bytes=m.loaded_bytes, accumulators=len(ACC))


PATHS = "reconciliation/vector_paths"


def path_edits(suite, code, observe):
    """Submit independent solver outcomes, including which edits were reached."""
    from core_binding import encoded, run_checker
    rows = []
    for key, root, pc, changed in json.loads(run_checker(PATHS, ["edits", suite], [code])):
        reached, reason = observe(root, pc, changed.to_bytes(4, "little"))
        rows.append([key, reached, reason])
    checked = run_checker(PATHS, ["rejections", suite], [encoded(rows)])
    return {key: reason for key, _, reason in json.loads(checked)}


def controls(fragment):
    def replay(_, pc, word):
        pos = (pc-72)*4
        try:
            _replay(fragment[:pos] + word + fragment[pos+4:])
        except ValueError as exc:
            return True, str(exc)
        return True, None

    return path_edits("step", fragment, replay)


def path_cases(suite, observe):
    """Read native requests and supply Capstone, Z3 and file observations."""
    from core_binding import encoded, run_checker
    # The three timing suites request observations directly. The path
    # suites pass a reconstructed code fixture as the first argument.
    direct = suite in ("caller", "selector", "result")
    package = "reconciliation/vector_checks" if direct else PATHS
    raw = None
    if not direct and suite != "retained":
        inputs = [(Path(__file__).with_name("vector_paths") / "fixtures" / (suite + ".hex")).read_bytes()]
        if suite == "step":
            inputs.append(core_binding.read_regular(HEADER, 0x10000, "invalid vector source"))
        raw = run_checker(PATHS, ["fixture", suite], inputs)
    rows = []
    for request in json.loads(run_checker(package, ["requests", suite], [])):
        try:
            rows.append(observe(*request) if direct else observe(raw, *request))
        except ValueError as exc:
            rows.append(str(exc))
    return run_checker(package, ["check", suite], [encoded(rows)]).decode()


class StepObserver:
    def __call__(self, raw, action, *args):
        from unittest.mock import patch
        if action == "mutations":
            errors = controls(raw)
            return [len(errors), sum(reason.endswith(" sat") for reason in errors.values())]
        if action == "coverage":
            values = _replay(raw)
            return [values[k] for k in ("words", "inner_words", "group_rows", "step_rows",
                                         "iterations", "step_loads", "step_register_reads",
                                         "step_bytes", "accumulators")]
        if action == "short":
            return _replay(raw[:-args[0]])
        if action == "long":
            return _replay(raw + bytes(args[0]))
        if action == "word":
            return _replay(args[0].to_bytes(4, "little") + raw[4:])
        if action == "unknown":
            with patch.object(z, "SolverFor") as solver:
                solver.return_value.check.return_value = z.unknown
                return _replay(raw)
        if action in ("handoff", "slot", "register"):
            if action == "handoff":
                first, second, length, output = args
                self.inputs = ([_bv(first+i) for i in range(8)], [_bv(second+i) for i in range(12)],
                               _bv(length), _bv(output))
            regs, slots = _initial(*self.inputs)
            if action == "register":
                regs[f"x{args[0]}"] += 1
            if action == "slot":
                slots[args[0]] += 1
            verdict = z.simplify(entry72(regs, slots, *self.inputs))
            return True if z.is_true(verdict) else False if z.is_false(verdict) else None
        if action in ("source", "large", "driver"):
            with TemporaryDirectory() as tmp:
                file = Path(tmp) / "measure"
                file.write_bytes(bytes(args[1]) if action == "large" else raw)
                if action == "source":
                    with patch.dict(globals(), HEADER=file):
                        return audit(file, args[0])
                return audit(file, args[0])
        raise ValueError("unknown step request")


def audit(image: Path, kind: str, *, mutations=False):
    require(kind in BATCH_SHA, "unknown vector driver")
    header = core_binding.read_regular(HEADER, 0x10000, "invalid vector source")
    require(sha256(header).hexdigest() == SOURCE_SHA, "different vector source")
    data = core_binding.read_regular(image, 0x100000, "invalid vector image")
    with TemporaryDirectory(prefix="vector-step-") as tmp:
        p = Path(tmp) / "measure"
        p.write_bytes(data)
        raw = arm.linked(p)
        entry, _ = arm.Image(p).symbol(arm.SYMBOL)
    require(len(raw) == 422*4 and sha256(raw).hexdigest() == BATCH_SHA[kind], "wrong batch")
    fragment = raw[72*4:280*4]
    require(sha256(fragment).hexdigest() == STEP_SHA and
            sha256(raw[114*4:270*4]).hexdigest() == INNER_SHA, "wrong vector fragment")
    coverage = _replay(fragment)
    return dict(kind=kind, entry=entry, image_sha256=sha256(data).hexdigest(),
                source_sha256=SOURCE_SHA, batch_sha256=BATCH_SHA[kind],
                fragment_sha256=STEP_SHA, inner_sha256=INNER_SHA,
                **coverage, solver=z.get_version_string(), capstone=cs.__version__,
                rejected=controls(fragment) if mutations else {})


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        print(path_cases("step", StepObserver()))
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=BATCH_SHA, required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
