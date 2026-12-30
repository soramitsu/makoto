"""Cross-check the grouped batch and scalar fallback, one A64 word at a time.

Compare an independent Capstone-based bit-vector interpretation against the
pinned SLEIGH model and against finite Unicorn executions. Rebuild every
counterexample formula from the linked words. Read the original evidence
only as data. This does not execute Sail semantics or model hardware faults.
"""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import capstone as cs
from capstone import arm64_const as a
import z3 as z

if __package__:
    from . import arm, isa_crosscheck_spec as spec, isa_sleigh as sl, vector_entry
else:
    import arm
    import isa_crosscheck_spec as spec
    import isa_sleigh as sl
    import vector_entry

check, const, lane, resize = spec.check, spec.const, spec.lane, spec.resize
import core_binding

cross = sl.cross


class Effects(spec.Effects):
    def condition(self):
        if self.ins.cc == a.ARM64_CC_LS:
            f = self.get("nzcv")
            return z.Or(spec.bit(f, 2), z.Not(spec.bit(f, 1)))
        return super().condition()

    def interpret(self, op, args):
        if not args:
            return super().interpret(op, args)
        if op == "tbz":
            self.conditional = True
            self.changes["pc"] = z.If(spec.bit(self.operand(args[0]), args[1].imm),
                                      self.changes["pc"], const(args[2].imm))
            return
        if op == "sbcs":
            check(self.ins.reg_name(args[0].reg) == "xzr", "unexpected SBCS destination")
            x, y = map(self.operand, args[1:])
            carry = spec.bit(self.get("nzcv"), 1)
            dec = z.If(carry, const(0), const(1))
            result = x-y-dec
            signed = z.SignExt(1, x) - z.SignExt(1, y) - z.ZeroExt(1, dec)
            self.flags(result, z.Or(z.UGT(x, y), z.And(carry, x == y)),
                       signed != z.SignExt(1, result))
            return
        if op in ("msub", "udiv", "orr") and not args[0].vas:
            x, y = map(self.operand, args[1:3])
            if op == "msub":
                value = self.operand(args[3])-x*y
            elif op == "udiv":
                value = z.If(y == 0, const(0), z.UDiv(x, y))
            else:
                value = x | y
        elif op in ("umaxv", "uaddlv"):
            count = 8 if args[1].vas == a.ARM64_VAS_8B else 16
            x = self.operand(args[1])
            values = [lane(x, i, 8) for i in range(count)]
            if op == "umaxv":
                value = values[0]
                for item in values[1:]:
                    value = z.If(z.UGT(item, value), item, value)
            else:
                value = sum(z.ZeroExt(8, v) for v in values)
            self.changes["q"+self.ins.reg_name(args[0].reg)[1:]] = resize(value, 128)
            return
        elif op == "fmov" and self.ins.reg_name(args[1].reg).startswith("s"):
            value = resize(self.get("q"+self.ins.reg_name(args[1].reg)[1:]), 32)
        elif op in ("mov", "umov") and args[1].vector_index >= 0:
            value = lane(self.operand(args[1]), args[1].vector_index, 8 if op == "umov" else 64)
        elif args[0].vas == a.ARM64_VAS_8B:
            if op == "movi":
                value = z.RepeatBitVec(8, const(args[1].imm, 8))
            else:
                x = resize(self.operand(args[1]), 64)
                if op == "mov":
                    value = x
                else:
                    y = resize(self.operand(args[2]), 64)
                    if op == "bsl":
                        mask = resize(self.read(args[0].reg), 64)
                        value = (mask & x) | (~mask & y)
                    elif op == "add":
                        value = spec.combine(8, lambda i: lane(x, i, 8)+lane(y, i, 8))
                    elif op == "cmeq":
                        value = spec.combine(8, lambda i: z.If(lane(x, i, 8) == lane(y, i, 8),
                                                               const(-1, 8), const(0, 8)))
                    else:
                        value = {"and": x & y, "orr": x | y, "eor": x ^ y}[op]
        elif op in ("orr", "eor", "bic"):
            x, y = map(self.operand, args[1:3])
            value = {"orr": x | y, "eor": x ^ y, "bic": x & ~y}[op]
        elif args[0].vas == a.ARM64_VAS_2D and op in (
                "cmtst", "cmhi", "cmeq", "sub", "uaddw", "uaddw2"):
            x = self.operand(args[1])
            y = self.operand(args[2], 128)

            def pair(i):
                left = lane(x, i, 64)
                if op in ("uaddw", "uaddw2"):
                    return left + z.ZeroExt(32, lane(y, i+2*int(op == "uaddw2"), 32))
                right = lane(y, i, 64)
                if op == "sub":
                    return left-right
                predicate = {"cmeq": left == right, "cmhi": z.UGT(left, right),
                             "cmtst": (left & right) != 0}[op]
                return z.If(predicate, const(-1), const(0))
            value = spec.combine(2, pair)
        else:
            return super().interpret(op, args)
        self.put(args[0].reg, value)


class Model(sl.Model):
    def __init__(self):
        super().__init__()
        # P-code names both halves of the scratch vectors in BIC/UADDW.
        # They are unique to each instruction, never architectural inputs.
        for n in (1, 2):
            reg = self.ctx.registers[f"TMPQ{n}"]
            for j in range(16):
                off = 16*(n-1)+j
                slot = ("TMPD1", off)
                check(self.bank.get(reg.offset+j, slot) == slot, "scratch alias")
                self.bank[reg.offset+j] = slot


class State(sl.State):
    @staticmethod
    def arithmetic(name, args, size):
        if name == "INT_DIV":
            return z.UDiv(*args)
        if name == "INT_XOR":
            return args[0] ^ args[1]
        if name == "INT_LESS":
            return sl.boolean(z.ULT(*args))
        return sl.arithmetic(name, args, size)

    @staticmethod
    def user_op(nodes, args):
        op = nodes[0].getUserDefinedOpName()
        if op == "NEON_ext":
            return sl.user_op(nodes, args)
        x, stride = args
        check(x.size() in (64, 128) and z.is_bv_value(stride) and stride.as_long() == 1,
              "unexpected byte reduction")
        if op == "NEON_uaddlv":
            check(x.size() == 64, "unexpected UADDLV")
            return sum(resize(lane(x, i, 8), 16) for i in range(8))
        check(op == "NEON_umaxv", "unexpected AdvSIMD helper")
        parts = [lane(x, j, 8) for j in range(x.size()//8)]
        greatest = parts[0]
        for item in parts[1:]:
            greatest = z.If(z.ULT(greatest, item), item, greatest)
        return greatest


class VSet(State):
    """Sail V_set clears every bit above the destination within the Q register."""
    def claims(self, effect):
        dest = "q"+effect.ins.reg_name(effect.ins.operands[0].reg)[1:]
        width = {"bsl": 64, "uaddlv": 16}[effect.ins.mnemonic]
        self.reg[dest] = resize(resize(self.reg[dest], width), 128)
        yield from super().claims(effect)


def regions(image, kind):
    data = core_binding.read_regular(image, 0x100000, "grouped image")
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"measure"
        path.write_bytes(data)
        linked = arm.Image(path)
        raw = arm.linked(path)
    base, _ = linked.symbol(arm.SYMBOL)
    target, scalar = linked.symbol("_mk_fn7")
    check((base, sha256(raw).hexdigest()) == vector_entry.PINS[kind]
          and arm.grouped_frame(linked, raw) == 1088, "different grouped code")
    return sha256(data).hexdigest(), dict(batch=(base, raw), scalar=(target, scalar))


def decode(bodies):
    decoder = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    regions = {}
    for name, (base, raw) in bodies.items():
        result = []
        for i, ins in enumerate(decoder.disasm(raw, base)):
            check(ins.address == base+4*i and ins.bytes == raw[4*i:4*i+4], "changed instruction")
            result.append(Effects(ins))
        check(4*len(result) == len(raw), "incomplete decode")
        regions[name] = result
    return regions


def sail_effects(regions, family, plan):
    """Adapt Capstone and Z3 values to the instruction_trials wire records."""
    import struct
    bank = tuple(cross.BANK)
    address_regs = [*bank[:31], "sp"]

    def register(name):
        return 255 if name is None else address_regs.index(name)

    meta = bytearray([family, len(regions)])
    for key, effects in regions.items():
        name = key.encode("ascii")
        meta.extend(bytes([len(name)]) + name + struct.pack("<I", len(effects)))
        for e in effects:
            op = e.ins.mnemonic.encode("ascii")
            check(len(e.ins.bytes) == 4, "wrong instruction width")
            meta.extend(struct.pack("<Q4s6B", e.ins.address, bytes(e.ins.bytes), e.conditional,
                                    register(e.base), register(e.index), set(e.inputs) == {"x9"},
                                    len(e.memory), len(op)) + op)
    data = memoryview(plan(meta))
    observations = bytearray()
    for effects in regions.values():
        for e in effects:
            for _ in range(16 if family == 1 else 1):
                n = 784 + (cross.PAGE if e.memory else 0)
                check(len(data) >= n, "short instruction plan")
                scalar = struct.unpack_from("<34Q", data)
                before = dict(zip(["pc", *address_regs, "nzcv"], scalar, strict=True))
                before.update((k, int.from_bytes(data[i:i+16], "little"))
                              for k, i in zip(bank[31:63], range(272, 784, 16), strict=True))
                subst = [(v, const(before[k], v.size())) for k, v in e.inputs.items()]

                def concrete(expr):
                    result = z.simplify(z.substitute(expr, *subst) if subst else expr)
                    check(z.is_bv_value(result), "unbound symbolic instruction input")
                    return result.as_long()

                for access in e.memory:
                    addr = concrete(access.address)
                    start = 784 + addr - cross.DATA
                    check(784 <= start < start + access.size <= n and
                          access.value.size() == 8*access.size, "invalid data address or width")
                    if access.write:
                        value = concrete(access.value)
                    else:
                        value = int.from_bytes(data[start:start+access.size], "little")
                        subst.append((access.value, const(value, access.value.size())))
                    observations.extend(struct.pack("<QBB", addr, access.size, access.write))
                    observations.extend(value.to_bytes(16, "little"))
                observations.append(len(e.changes))
                for key, expr in e.changes.items():
                    check(key in bank, "unknown register")
                    observations.append(bank.index(key))
                    observations.extend(concrete(expr).to_bytes(16, "little"))
                data = data[n:]
    check(not data, "trailing instruction plan")
    return observations


SPELLINGS = {
    **cross.spellings(), 9: "sbcs", 13: "sub", 45: "bic", 47: "orr mov", 55: "orr mov",
    69: "b.eq b.hi b.hs b.lo b.ne b.ls", 88: "bsl", 89: "eor", 130: "cmeq", 140: "cmtst",
    146: "cmhi", 665: "ldr", 691: "msub", 763: "uaddlv", 766: "uaddw uaddw2",
    782: "udiv", 844: "umaxv", 1010: "tbz", 1022: "mov umov",
}
BASE_SHA = "fd821c10dc096e4c4e5191f57aae5c73c6c90a686d7173509657b7f7dd379ee7"
VSET = {258: ("bsl", 25, 64), 260: ("bsl", 19, 64), 278: ("uaddlv", 5, 16)}


def operand_observations(request):
    """Expose Capstone detail and the interpreter's implicit LD1R increment."""
    arrangements = {getattr(a, f"ARM64_VAS_{count}{unit}"): (count, bits)
                    for unit, bits, sizes in (("B", 8, (1, 8, 16)), ("H", 16, (4, 8)),
                                              ("S", 32, (2, 4)), ("D", 64, (1, 2)))
                    for count in sizes}

    def observe(effect):
        ins = effect.ins

        def name(reg):
            key = ins.reg_name(reg)
            return {"lr": "x30", "fp": "x29"}.get(key, key)

        args = []
        for op in ins.operands:
            size, bits = arrangements[op.vas] if op.vas else (0, 0)
            if op.type == a.ARM64_OP_REG:
                value = name(op.reg)
            elif op.type == a.ARM64_OP_IMM:
                value = op.imm
            elif op.type == a.ARM64_OP_MEM:
                m = op.mem
                value = [name(m.base), name(m.index) if m.index else None, m.disp]
            else:
                raise ValueError("unknown Capstone operand")
            args.append([value, op.ext, op.shift.type, op.shift.value, size, bits, op.vector_index])
        increment = None
        if ins.mnemonic == "ld1r":
            base = name(ins.operands[1].mem.base)
            increment = z.simplify(effect.changes[base] - effect.inputs[base]).as_long()
        return [ins.address, int.from_bytes(ins.bytes, "little"), ins.mnemonic, args,
                ins.update_flags, ins.cc, ins.writeback, ins.post_index, increment]

    effects = decode({i: (pc, bytes.fromhex(raw)) for i, (pc, raw) in enumerate(request["regions"])})
    return dict(scope="vector", words=request["words"], spellings=SPELLINGS,
                lsl=a.ARM64_SFT_LSL,
                observations=[observe(effect) for ops in effects.values() for effect in ops])


def encodings(path, effects):
    source = core_binding.read_regular(path, 3*1024*1024, "invalid Sail file")
    base = core_binding.read_regular(path.with_name("v8_base.sail"), 8*1024*1024, "invalid base")
    check(sha256(source).hexdigest() == cross.SAIL_SHA256 and sha256(base).hexdigest() == BASE_SHA,
          "unexpected Arm model")
    counts, overlaps = Counter(), Counter()
    found = {}
    for name, ops in effects.items():
        decoded = cross.sail_decode(source, "vector", ops, SPELLINGS)
        for i, (effect, (matches, fields)) in enumerate(zip(ops, decoded, strict=True)):
            ids = tuple(matches)
            tag = ids[0]
            if tag == 205:
                cross.compare_ext(effect, fields)
            if tag in (88, 763):
                check(name == "batch" and fields["Q"] == 0, "unexpected destination width")
                if tag == 763:
                    check(fields["size"] == 0 and fields["U"] == 1, "wrong byte sum")
                found[i] = effect.ins.mnemonic, fields["Rd"], 64 if tag == 88 else 16
            counts[tag] += 1
            if len(ids) > 1:
                overlaps[str(ids)] += 1
    check(found == VSET and counts.total() == 1949 and counts[205] == 16, "incomplete Sail checks")
    return dict(commit=cross.SAIL_COMMIT, sha256=cross.SAIL_SHA256, base_sha256=BASE_SHA,
                masks=dict(counts), overlaps=dict(overlaps), v_set=found)


def compare(model, name, index, effect, pending):
    raw = bytes(effect.ins.bytes)
    state = State
    if name == "batch" and index in VSET:
        # The pinned p-code leaves high bits unchanged. Require this
        # discrepancy and isolate it to the untouched upper part of Qd.
        _, reg, width = VSET[index]
        key = f"q{reg}"
        original, = State(model, effect.ins.address).execute(model.translate(raw, effect.ins.address))
        check(set(original.reg) == {key} and not original.trace, "unexpected partial write")
        retained = z.Extract(127, width, original.reg[key]) == z.Extract(127, width, sl.initial(key))
        check(z.is_true(z.simplify(retained)), "different p-code upper bits")
        try:
            sl.compare(model, raw, effect, state=State)
        except spec.Difference:
            state = VSet
        else:
            raise ValueError("expected an incomplete upper write")
    return sl.compare(model, raw, effect, pending, state=state)


def certify(effects, proof, cadical):
    model = Model()
    if cadical:
        proof.mkdir()
    check(proof.is_dir() and not proof.is_symlink(), "invalid proof directory")
    results, certificates = {}, {}
    for name, ops in effects.items():
        stats, pending = Counter(), []
        for index, effect in enumerate(ops):
            n, k, helpers = compare(model, name, index, effect, pending)
            stats.update(words=1, pcode=n, local_paths=k, helpers=helpers)
            if len(pending) == 32 or index+1 == len(ops):
                label = f"{name}-{index+1-len(pending)}-{index}"
                problem = sl.dimacs(z.Or(*pending), "vector")
                certificates[label] = core_binding.certify(problem, proof/label, cadical, 600)
                pending.clear()
        results[name] = dict(stats)
    core_binding.inventory(proof, set(certificates))
    check(len(certificates) == 62 and results["batch"]["helpers"] == 3
          and results["scalar"]["helpers"] == 16, "incomplete instruction evidence")
    return dict(language=sl.LANGUAGE, sla=sl.SLA, pspec=sl.PSPEC, regions=results,
                certificates=certificates, explicit_v_set=VSET)


def emulate(bodies, effects):
    machine = cross.SingleStep({})
    for base, raw in bodies.values():
        machine.cpu.mem_write(base, raw)
    return {name: machine.region(name, ops) for name, ops in effects.items()}


def audit(image, kind, sail, proof, cadical=None):
    digest, bodies = regions(image, kind)
    effects = decode(bodies)
    source = encodings(sail, effects)
    result = certify(effects, proof, cadical)
    steps = emulate(bodies, effects)
    return dict(kind=kind, image_sha256=digest, sail=source, sleigh=result, emulation=steps,
                hashes={n: sha256(raw).hexdigest() for n, (_, raw) in bodies.items()},
                versions={k: version(k) for k in ("pypcode", "capstone", "z3-solver", "unicorn")})


def observe(model, command, *args):
    """Run the grouped native requests through the independent architecture tools."""
    if command == "sum":
        value = const(args[0])
        return z.simplify(sum(resize(lane(value, j, 8), 16) for j in range(8))).as_long()
    if command == "stride":
        from types import SimpleNamespace
        helper = SimpleNamespace(getUserDefinedOpName=lambda: "NEON_uaddlv")
        return State.user_op([helper], [const(-1), const(args[0])])
    if command == "vset":
        index, word, changed = args
        raw = word.to_bytes(4, "little")
        effect, = decode({"word": (0x1000 + 4*index, raw)})["word"]

        def different(data, state):
            try:
                sl.compare(model, data, effect, state=state)
            except spec.Difference:
                return True
            return False

        partial = different(raw, State)
        pending = []
        compare(model, "batch", index, effect, pending)
        return [partial, len(pending), different(changed.to_bytes(4, "little"), VSet)]
    if command == "product":
        outputs, = sl.words([const(args[0])*const(args[1])], "vector")
        return [set(outputs) <= {-1, 1}, sum(1 << j for j, bit in enumerate(outputs) if bit == 1)]
    if command == "divide":
        x, y = z.BitVecs("x y", 64)
        quotient, same, swapped = sl.words([z.UDiv(x, y), z.UDiv(z.Extract(63, 0, x), y),
                                             z.UDiv(y, x)], "vector")
        return [quotient == same, quotient == swapped]
    if command == "swap":
        if __package__:
            from . import vector_commit as commit
        else:
            import vector_commit as commit
        state = commit.State({}, 0)
        state.reg["x20"] = state.reg["x26"] = state.i+256
        state.group_layout(state.i, state.old, entering=True)
        left, right = args
        state.mem[left], state.mem[right] = state.mem[right], state.mem[left]
        return state.group_layout(state.i, state.old, entering=True)
    raise ValueError("unknown grouped instruction control")


def exercise():
    from core_binding import encoded
    package = "reconciliation/vector_trials"
    observations = []
    model = Model()
    for request in json.loads(arm.run_checker(package, ["requests"], [])):
        try:
            observations.append(observe(model, *request))
        except ValueError as error:
            observations.append(str(error))
    return arm.run_checker(package, ["check"], [encoded(observations)]).decode()


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--operand-observations"]:
        print(json.dumps(operand_observations(json.load(sys.stdin)), separators=(",", ":")))
        raise SystemExit
    if sys.argv[1:] == ["--controls"]:
        print(exercise())
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    for opt in ("image", "sail", "proof"):
        parser.add_argument("--"+opt, type=Path, required=True)
    parser.add_argument("--kind", choices=vector_entry.PINS, required=True)
    parser.add_argument("--cadical", type=Path, help="generate and check new RUP certificates")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
