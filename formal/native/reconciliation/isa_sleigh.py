#!/usr/bin/env python3
"""Compare every selected A64 word to the external SLEIGH translation.

The two front ends share only initial architectural inputs and values
returned by successive data reads. Check the order, address and width
of each transfer before comparing all writes, flags and the next PC.
The model is little endian, sequential, without SVE or exceptions.
"""
import argparse
from collections import Counter
from copy import copy
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import struct

import pypcode
import z3 as z

if __package__:
    from . import isa_crosscheck as cross, isa_runtime, isa_sail, isa_crosscheck_paths, path_evidence
    from .isa_crosscheck_spec import check, const, width, Access, Difference
else:
    import isa_crosscheck as cross
    import isa_runtime
    import isa_sail
    import isa_crosscheck_paths
    import path_evidence
    from isa_crosscheck_spec import check, const, width, Access, Difference

LANGUAGE = "AARCH64:LE:64:v8A"
SLA = "4413de530fd253a480416a1e10a7b503dcc868fbfdff6a7a6f42035d306486df"
PSPEC = "45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9"
FLAGS = ("NG", "ZR", "CY", "OV")
SCRATCH = ("tmpNG", "tmpZR", "tmpCY", "tmpOV", "tmp_ldXn", "tmp_stXn", "TMPD1")


def initial(key):
    return z.BitVec("pre_" + key, width(key))


def boolean(b):
    return z.If(b, const(1, 8), const(0, 8))


def arithmetic(name, args, size):
    a = args[0]
    if name == "COPY":
        return a
    if name == "INT_ZEXT":
        return z.ZeroExt(size - a.size(), a)
    if name == "INT_NEGATE":
        return ~a
    if name == "BOOL_NEGATE":
        return boolean(a == 0)
    a, b = args
    if name in ("INT_LEFT", "INT_RIGHT"):
        check(z.is_bv_value(b), "variable shift")
        return a << b.as_long() if name == "INT_LEFT" else z.LShR(a, b.as_long())
    check(a.size() == b.size(), "different argument widths")
    if name == "INT_ADD":
        return a + b
    if name == "INT_SUB":
        return a - b
    if name == "INT_MULT":
        return a * b
    if name == "INT_AND":
        return a & b
    if name == "INT_OR":
        return a | b
    if name == "INT_SLESS":
        return boolean(a < b)
    if name == "INT_LESSEQUAL":
        return boolean(z.ULE(a, b))
    if name == "INT_CARRY":
        return boolean(z.ULT(a + b, a))
    if name in ("INT_SCARRY", "INT_SBORROW"):
        high = a.size()-1
        sign = lambda x: z.Extract(high, high, x)
        if name == "INT_SCARRY":
            return boolean(z.And(sign(a) == sign(b), sign(a+b) != sign(a)))
        return boolean(z.And(sign(a) != sign(b), sign(a-b) != sign(a)))
    if name == "INT_EQUAL":
        return boolean(a == b)
    if name == "INT_NOTEQUAL":
        return boolean(a != b)
    if name == "BOOL_OR":
        return boolean(z.Or(a != 0, b != 0))
    if name == "BOOL_AND":
        return boolean(z.And(a != 0, b != 0))
    if name == "BOOL_XOR":
        return boolean(z.Xor(a != 0, b != 0))
    raise ValueError("unmodeled p-code operation " + name)


def user_op(nodes, args):
    # SLEIGH leaves EXT as an uninterpreted userop. The pinned instruction
    # uses a byte offset in the concatenation of the two 16-byte vectors.
    check(nodes[0].getUserDefinedOpName() == "NEON_ext", "unknown userop")
    a, b, index, stride = args
    check(a.size() == b.size() == 128 and z.is_bv_value(index) and index.as_long() < 16
          and z.is_bv_value(stride) and stride.as_long() == 1, "unsupported EXT operands")
    low = 8 * index.as_long()
    return z.Extract(low+127, low, z.Concat(b, a))


class Model:
    def __init__(self):
        check(version("pypcode") == "4.1.0", "unexpected pypcode version")
        lang = pypcode.ArchLanguage.from_id(LANGUAGE)
        for path, digest in ((lang.slafile_path, SLA), (lang.pspec_path, PSPEC)):
            check(sha256(Path(path).read_bytes()).hexdigest() == digest, "different SLEIGH model")
        self.ctx = pypcode.Context(lang)
        self.bank = {}
        for key in ("pc", "sp", *FLAGS, *SCRATCH, *(f"x{i}" for i in range(31)),
                    *(f"q{i}" for i in range(32))):
            v = self.ctx.registers[key]
            count = v.size
            if key.startswith("q"):
                # The upper 128 bits of SLEIGH's Z registers are outside
                # AdvSIMD. Require every write there to be a zero clear.
                for j in range(16, 32):
                    self.bank[v.offset+j] = ("upper", j-16)
            for j in range(count):
                check(v.offset+j not in self.bank, "register address overlap")
                self.bank[v.offset+j] = (key, j)

    def translate(self, raw, pc):
        check(len(raw) == 4, "expected one word")
        ops = self.ctx.translate(raw, base_address=pc).ops
        check(1 < len(ops) < 200 and ops[0].opcode.name == "IMARK", "missing instruction")
        marker, = ops[0].inputs
        check((marker.space.name, marker.offset, marker.size) == ("ram", pc, 4), "wrong fetch")
        return ops[1:]


class State:
    arithmetic = staticmethod(arithmetic)
    user_op = staticmethod(user_op)

    def __init__(self, model, pc):
        self.bank = model.bank
        self.pc = const(pc+4)
        self.fetch = pc
        self.reg = {}
        self.local = {}
        self.trace = []
        self.condition = z.BoolVal(True)

    def fork(self, condition):
        branch = copy(self)
        branch.condition = z.And(self.condition, condition)
        branch.reg = self.reg.copy()
        branch.local = self.local.copy()
        branch.trace = self.trace.copy()
        return branch

    def locate(self, v):
        check(v.space.name == "register" and v.offset in self.bank, "unknown register")
        key, off = self.bank[v.offset]
        check(self.bank.get(v.offset+v.size-1) == (key, off+v.size-1), "register crossing")
        return key, off

    def read(self, v):
        space, bits = v.space.name, 8*v.size
        if space == "const":
            return const(v.offset, bits)
        if space == "unique":
            key, off = space, v.offset
        else:
            key, off = self.locate(v)
        if key == "unique" or key in SCRATCH:
            pieces = [self.local[key, off+j] for j in range(v.size)]
            if all(x is pieces[0][0] and i == j for j, (x, i) in enumerate(pieces)):
                return z.Extract(bits-1, 0, pieces[0][0])
            parts = [z.Extract(i*8+7, i*8, x) for x, i in reversed(pieces)]
            return z.Concat(*parts) if len(parts) > 1 else parts[0]
        check(key != "upper", "SVE read")
        if key in self.reg:
            value = self.reg[key]
        elif key in FLAGS:
            i = 3 - FLAGS.index(key)
            value = z.ZeroExt(7, z.Extract(i, i, initial("nzcv")))
        elif key == "pc":
            value = const(self.fetch)
        else:
            value = initial(key)
        return z.Extract(off*8+bits-1, off*8, value)

    def write(self, v, x):
        check(v.size * 8 == x.size(), "wrong output size")
        if v.space.name == "unique":
            key, off = "unique", v.offset
        else:
            key, off = self.locate(v)
        if key == "unique" or key in SCRATCH:
            for i in range(v.size):
                self.local[key, off+i] = (x, i)
        elif key == "upper":
            check(z.is_true(z.simplify(x == 0)), "SVE write")
        elif key in FLAGS:
            self.reg[key] = x
        else:
            start, end = off*8, (off+v.size)*8
            if start or end != width(key):
                old = self.reg[key] if key in self.reg else initial(key)
                if start:
                    x = z.Concat(x, z.Extract(start-1, 0, old))
                if end < old.size():
                    x = z.Concat(z.Extract(old.size()-1, end, old), x)
            self.reg[key] = x

    def execute(self, ops, pos=0):
        while pos < len(ops):
            op = ops[pos]
            nodes, out, name = op.inputs, op.output, op.opcode.name
            if name in ("LOAD", "STORE"):
                check(nodes[0].getSpaceFromConst().name == "ram", "unknown data space")
                address = self.read(nodes[1])
                if name == "LOAD":
                    value = z.BitVec("read" + str(len(self.trace)), 8*out.size)
                    self.write(out, value)
                else:
                    value = self.read(nodes[2])
                self.trace.append(Access(name == "STORE", address, value))
            elif name in ("CALL", "BRANCH", "CBRANCH", "RETURN", "CALLIND"):
                dest = nodes[0]
                if name in ("RETURN", "CALLIND"):
                    self.pc = self.read(dest)
                    break
                if name != "CBRANCH":
                    check(dest.space.name == "ram", "indirect branch")
                    self.pc = const(dest.offset)
                    break
                taken = self.read(nodes[1]) != 0
                branch = self.fork(taken)
                if dest.space.name == "ram":
                    branch.pc = const(dest.offset)
                    yield branch
                else:
                    check(dest.space.name == "const" and 0 < dest.offset <= len(ops)-pos,
                          "backward or escaping local branch")
                    yield from branch.execute(ops, pos+dest.offset)
                self.condition = z.And(self.condition, z.Not(taken))
            elif name == "CALLOTHER":
                self.write(out, self.user_op(nodes, [self.read(n) for n in nodes[1:]]))
            else:
                self.write(out, self.arithmetic(name, [self.read(n) for n in nodes], 8*out.size))
            pos += 1
        yield self

    def claims(self, effect):
        actual = {k: v for k, v in self.reg.items() if k not in FLAGS and k != "pc"}
        actual["pc"] = self.pc
        flags = initial("nzcv")
        for i, name in enumerate(FLAGS):
            expected = effect.changes.get("nzcv", flags)
            value = self.reg.get(name, z.ZeroExt(7, z.Extract(3-i, 3-i, flags)))
            yield value == z.ZeroExt(7, z.Extract(3-i, 3-i, expected))
        for name in sorted((set(actual) | set(effect.changes)) - {"nzcv"}):
            yield actual.get(name, initial(name)) == effect.changes.get(name, initial(name))
        if len(self.trace) != len(effect.memory):
            yield z.BoolVal(False)
            return
        for a, b in zip(self.trace, effect.memory, strict=True):
            if a.write != b.write or a.size != b.size:
                yield z.BoolVal(False)
                return
            yield a.address == b.address
            yield a.value == b.value


class Circuit(isa_crosscheck_paths.Circuit):
    """Additional bit operations used by SLEIGH flag and byte semantics."""
    def translate(self, expr, width):
        op = expr.decl().kind()
        if op == z.Z3_OP_REPEAT:
            return self.word(expr.arg(0)) * expr.params()[0]
        if op == z.Z3_OP_XOR:
            a, b = (self.word(x)[0] for x in expr.children())
            return (self.gate(a, b, True),)
        if op in (z.Z3_OP_SLT, z.Z3_OP_SGT):
            # Invert the high bit of each operand to bias signed order.
            a, b = (self.word(x) for x in expr.children())
            if op == z.Z3_OP_SGT:
                a, b = b, a
            flag = -1
            for j, (x, y) in enumerate(zip(a, b, strict=True)):
                higher = -y if j == len(a)-1 else y
                flag = self.mux(self.gate(x, y, True), higher, flag)
            return (flag,)
        if op == z.Z3_OP_BMUL:
            check(width == 8, "unexpected multiplication width")
            a, b = (self.word(x) for x in expr.children())
            result = [-1]*width
            for j, bit in enumerate(b):
                carry = -1
                for k in range(j, width):
                    x, y = result[k], self.gate(a[k-j], bit)
                    parity = self.gate(x, y, True)
                    result[k] = self.gate(parity, carry, True)
                    carry = self.mux(parity, carry, x)
            return tuple(result)
        return super().translate(expr, width)


def compare(model, raw, effect, pending=None, *, state=State):
    ops = model.translate(raw, effect.ins.address)
    states = list(state(model, effect.ins.address).execute(ops))
    conditions = [s.condition for s in states]
    # Every input must take exactly one local path.
    claims = [z.Or(*conditions)]
    for i, s in enumerate(states):
        claims.extend(z.Not(z.And(s.condition, c)) for c in conditions[:i])
        claims.append(z.Implies(s.condition, z.And(*s.claims(effect))))
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=60000)
    bad = z.Not(z.And(*claims))
    solver.add(bad)
    result = solver.check()
    if result == z.sat:
        raise Difference(f"different effects at {effect.ins.address:#x}")
    check(result == z.unsat, "undecided instruction")
    if pending is not None:
        pending.append(bad)
    return len(ops), len(states), sum(o.opcode.name == "CALLOTHER" for o in ops)


def selected(data):
    digest, bodies = cross.image_regions(data)
    code = {k: cross.decode(body, cross.BASE+cross.REGIONS[k][0]) for k,body in bodies.items()}
    code.update(isa_runtime.regions(data))
    return digest, code


def audit(image, sail, proof, cadical=None, mutations=False):
    data = cross.read_regular(image, 0x84000, "unknown image")
    digest, code = selected(data)
    masks = isa_sail.audit(sail, code)
    model = Model()
    changes = cross.control_words() if mutations else {}
    regions, rejected = {}, {}
    addresses = set()
    if cadical:
        proof.mkdir()
    check(proof.is_dir() and not proof.is_symlink(), "unexpected proof directory")
    receipts = {}
    for name, effects in code.items():
        totals = Counter()
        region = sha256()
        pending = []
        for i, effect in enumerate(effects):
            pc = effect.ins.address-cross.BASE
            check(pc not in addresses and pc % 4 == 0, "duplicate or unaligned instruction")
            addresses.add(pc)
            raw = data[pc:pc+4]
            check(raw == effect.ins.bytes, "instruction identity")
            region.update(raw)
            ops, branches, ext = compare(model, raw, effect, pending)
            if len(pending) == 32 or i+1 == len(effects):
                # OR retains every counterexample even when two
                # instructions name the same input registers.
                label = f"{name}-{i+1-len(pending)}-{i}"
                problem = Circuit().dimacs(z.Or(*pending))
                receipts[label] = path_evidence.certify(problem, proof/label, cadical, 600)
                pending.clear()
            totals.update(words=1, pcode=ops, local_paths=branches, ext=ext, unsat=1)
            if (name, i) in changes:
                old, new, _ = changes[name, i]
                check(struct.unpack("<I", raw)[0] == old, "stale control")
                try:
                    compare(model, struct.pack("<I", new), effect)
                except Difference:
                    rejected[f"{name}[{i}]"] = "different effects"
                else:
                    raise ValueError("unobserved instruction edit")
        regions[name] = dict(totals, sha256=region.hexdigest())
    check(len(addresses) == sum(r["words"] for r in regions.values()) == 1448 and
          sum(r["ext"] for r in regions.values()) == 16, "incomplete translation")
    path_evidence.inventory(proof, set(receipts))
    return dict(image_sha256=digest, batch_sha256=regions["batch"]["sha256"], regions=regions,
                pypcode=version("pypcode"), language=LANGUAGE, sla=SLA, pspec=PSPEC,
                sail=masks, stop_pc=isa_runtime.STOP, solver=z.get_version_string(), certificates=receipts,
                runtime_rejected=isa_runtime.controls(data) if mutations else {}, rejected=rejected)


class Reader:
    """Call SLEIGH and its circuit front end for the native checks."""

    def __init__(self):
        self.model = Model()
        self.gates = Circuit()

    def observe(self, command, *args):
        if command == "arithmetic":
            expr = arithmetic(args[0], [const(v, 8) for v in args[1:]], 8)
            return z.simplify(expr).as_long()
        if command == "bits":
            x, y = (const(v, 8) for v in args)
            return [self.gates.word(expr) for expr in (x < y, x > y, z.Xor(x == 1, y == 2),
                                                        x*y, z.RepeatBitVec(4, x))]
        if command == "effect":
            word, edit = args
            raw = struct.pack("<I", word)
            op, = cross.decode(raw, 0x1000)
            if edit:
                if edit[0] == "reverse":
                    op.memory.reverse()
                elif edit[0] == "xor":
                    op.changes[edit[1]] ^= 1 << edit[2]
                elif edit[0] == "replace":
                    op.changes[edit[1]] = const(edit[2])
                else:
                    raise ValueError("unknown instruction edit")
            compare(self.model, raw, op)
            return
        raise ValueError("unknown SLEIGH request")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--sail", type=Path, required=True, help="pinned Armv9.4-A instrs64.sail")
    parser.add_argument("--proof", type=Path, required=True, help="existing proofs or new output with --cadical")
    parser.add_argument("--cadical", type=Path, help="produce new certificates and check them")
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

