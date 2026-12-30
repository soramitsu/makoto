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
    from . import isa_crosscheck as cross, isa_runtime, adaptive_proof
    from .isa_crosscheck_spec import check, const, width, Access, Difference
else:
    import isa_crosscheck as cross
    import isa_runtime
    import adaptive_proof
    from isa_crosscheck_spec import check, const, width, Access, Difference

import core_binding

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


def dimacs(expr, profile="sleigh"):
    return adaptive_proof.circuit_query("expression", profile, [expr])


def words(expressions, profile="sleigh"):
    return json.loads(adaptive_proof.circuit_query("words", profile, expressions))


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
    masks = cross.compare_sail(sail, code)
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
                problem = dimacs(z.Or(*pending))
                receipts[label] = core_binding.certify(problem, proof/label, cadical, 600)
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
    core_binding.inventory(proof, set(receipts))
    return dict(image_sha256=digest, batch_sha256=regions["batch"]["sha256"], regions=regions,
                pypcode=version("pypcode"), language=LANGUAGE, sla=SLA, pspec=PSPEC,
                sail=masks, stop_pc=isa_runtime.STOP, solver=z.get_version_string(), certificates=receipts,
                runtime_rejected=isa_runtime.controls(data) if mutations else {}, rejected=rejected)


class Reader:
    """Call SLEIGH and its circuit front end for the native checks."""

    def __init__(self):
        self.model = Model()

    def observe(self, command, *args):
        if command == "arithmetic":
            expr = arithmetic(args[0], [const(v, 8) for v in args[1:]], 8)
            return z.simplify(expr).as_long()
        if command == "bits":
            x, y = (const(v, 8) for v in args)
            return words([x < y, x > y, z.Xor(x == 1, y == 2), x*y, z.RepeatBitVec(4, x)])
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


def _counter_edits(data, entry, ops, model):
    plan = isa_runtime.counter_plan()
    errors = {}
    for pc, mask in plan["edits"]:
        changed = bytearray(data)
        struct.pack_into("<I", changed, pc, struct.unpack_from("<I", data, pc)[0] ^ mask)
        try:
            isa_runtime.counter_continuation(entry, isa_runtime.counter_instructions(bytes(changed)))
        except ValueError as exc:
            errors[hex(pc)] = str(exc)
        else:
            errors[hex(pc)] = None
    try:
        compare(model, struct.pack("<I", plan["alternate"]), ops[0])
    except Difference:
        errors["sleigh"] = "different addend"
    return json.loads(core_binding.run_checker(isa_runtime.RELOCATION, ["controls"],
                                               [core_binding.encoded(errors)]))


def _instruction(op):
    ins = op.ins
    operands = ins.operands
    immediate = None
    if operands and operands[-1].type == isa_runtime.capstone.arm64_const.ARM64_OP_IMM:
        immediate = operands[-1].imm - cross.BASE
    falls_through = z.is_true(z.simplify(op.changes["pc"] == ins.address + 4))
    return [ins.address - cross.BASE, int.from_bytes(ins.bytes, "little"), ins.mnemonic,
            op.conditional, immediate, falls_through]


def _counter_effects(data, sail, proof, cadical, mutations):
    """Disassemble all sites and replay the counter proof in a fresh solver."""
    run, encoded = core_binding.run_checker, core_binding.encoded
    reader = isa_runtime.RELOCATION
    digest, regions = cross.image_regions(data)
    integrity = json.loads(run("reconciliation/image_fields", ["verify"], [data]))
    code = {k: cross.decode(raw, cross.BASE + cross.REGIONS[k][0]) for k, raw in regions.items()}
    prefix, entry = isa_runtime.handler_exit(data)
    handler = isa_runtime.handler_report(data, prefix, entry, mutations=mutations)
    ops = isa_runtime.counter_instructions(data)
    code.update(thunk=isa_runtime.thunk(data), handler=prefix, counter=ops)
    decoded = {k: [_instruction(op) for op in group] for k, group in code.items()}
    template = Path(__file__).with_name("relocation") / "RelocatedTable.lean.in"
    table = run(reader, ["table"], [data, encoded(decoded), template.read_bytes()])

    raw = core_binding.read_regular(sail, 3*1024*1024, "invalid Sail file")
    names = {**cross.spellings(), 525: "ldadd", 90: "blr"}
    fields = cross.sail_decode(raw, "counter", ops, names)
    masks = json.loads(run(reader, ["fields"], [encoded(fields)]))
    model = Model()
    pending = [isa_runtime.counter_continuation(entry, ops)]
    costs = [compare(model, bytes(op.ins.bytes), op, pending) for op in ops]
    cnf = dimacs(z.Or(*pending))
    receipt = core_binding.certify(cnf, proof, cadical, 600)
    layout = isa_runtime.address_checks(True, [])
    rejected = _counter_edits(data, entry, ops, model) if mutations else {}
    observations = dict(image_sha256=digest, verified_image=integrity["image_sha256"],
                        handler=handler, layout=layout, sail=sha256(raw).hexdigest(), sla=SLA,
                        first_masks=masks, pending=len(pending), costs=costs,
                        certificate=receipt, rejected=rejected)
    return table, json.loads(run(reader, ["report"], [data, encoded(observations)]))


def _counter_sources(data, table):
    here = Path(__file__).resolve().parent
    prints = isa_runtime.counter_plan()["prints"]
    module = core_binding.run_checker("reconciliation/projection", ["image-source"], [data])
    sources = {"LinkedMach": (here / "LinkedMach.lean").read_bytes(), "LinkedMachImage": module}
    for name in prints:
        if name not in sources:
            sources[name] = (table if name == "RelocatedTable" else
                             (here / (name + ".lean")).read_bytes())
    # Check the order, contents and two generated modules before Lean.
    inventory = [[name, type(raw) is bytes] for name, raw in sources.items()]
    pairs = []
    for name, raw in sources.items():
        if name in prints and name not in ("LinkedMachImage", "RelocatedTable"):
            pairs.extend((raw, (here/(name+".lean")).read_bytes()))
    core_binding.run_checker(isa_runtime.HANDLER, ["inventory"], [core_binding.encoded(inventory), *pairs])
    _, bodies = cross.image_regions(data)
    core_binding.run_checker("reconciliation/image_fields", ["source"], [
        sources["LinkedMachImage"], data, bodies["closure"], bodies["adapter"], bodies["batch"]])
    core_binding.run_checker(isa_runtime.HANDLER, ["table"], [data, sources["RelocatedTable"]])
    return sources


def audit_counter(image, sail, proof, output, lean_bin, cadical=None, mutations=False):
    if __package__:
        from . import arm
    else:
        import arm
    data = core_binding.read_regular(image, 0x84000, "unknown image")
    table, result = _counter_effects(data, sail, proof, cadical, mutations)
    output.mkdir()
    lean, modules = arm.prove_projection(_counter_sources(data, table), output, lean_bin,
                                         prints=isa_runtime.counter_plan()["prints"])
    return dict(result, lean=lean, modules=modules)


class CounterReader:
    """Exercise the real counter continuation and summary binding."""

    def __init__(self):
        if __package__:
            from . import qualify_collected
        else:
            import qualify_collected
        self.attach = qualify_collected.attach_relocated
        self.model = Model()

    def observe(self, command, *args):
        if command == "init":
            size, words, sp, x0, x3, x4, x9, x10 = args
            self.data = bytearray(size)
            for pc, word in words:
                struct.pack_into("<I", self.data, pc, word)
            self.ops = isa_runtime.counter_instructions(bytes(self.data))
            regs = dict(isa_runtime.mem.SAVED, sp=isa_runtime.STACK + sp, x0=isa_runtime.STACK + x0, x3=isa_runtime.const(x3),
                        x4=isa_runtime.const(x4), x9=isa_runtime.const(cross.BASE + x9), x10=isa_runtime.const(x10))
            self.entry = isa_runtime.mem.State(regs, {}, ())
            return len(self.ops)
        if command == "effects":
            for op in self.ops:
                compare(self.model, bytes(op.ins.bytes), op)
            return
        if command == "continuation":
            length, reverse = args
            ops = self.ops[:length]
            isa_runtime.counter_continuation(self.entry, ops[::-1] if reverse else ops)
            return
        if command == "controls":
            return _counter_edits(self.data, self.entry, self.ops, self.model)
        if command == "memory":
            return self.entry.memory.copy()
        if command == "register":
            self.entry.regs[args[0]] = isa_runtime.const(args[1])
            return
        if command == "instruction":
            struct.pack_into("<I", self.data, args[0], int(args[1], 16))
            return len(isa_runtime.counter_instructions(bytes(self.data)))
        if command == "addresses":
            return isa_runtime.address_checks(*args)["separated_pairs"]
        if command == "summary":
            return self.attach(*args[0])["relocated"]["reports"]
        raise ValueError("unknown counter request")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--sail", type=Path, required=True, help="pinned Armv9.4-A instrs64.sail")
    parser.add_argument("--proof", type=Path, required=True, help="existing proofs or new output with --cadical")
    parser.add_argument("--cadical", type=Path, help="produce new certificates and check them")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--relocated", action="store_true", help="check both exits of the shared counter")
    parser.add_argument("--output", type=Path, help="new directory for the relocation proof")
    parser.add_argument("--lean-bin", type=Path)
    options = vars(parser.parse_args())
    relocated = options.pop("relocated")
    if relocated:
        if not options["output"] or not options["lean_bin"]:
            parser.error("--relocated requires --output and --lean-bin")
        report = audit_counter(**options)
    else:
        if options.pop("output") or options.pop("lean_bin"):
            parser.error("--output and --lean-bin require --relocated")
        report = audit(**options)
    print(json.dumps(report, indent=2, sort_keys=relocated))
