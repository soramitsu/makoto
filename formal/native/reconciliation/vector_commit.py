"""Check the linked grouped merge, all seven overflow guards and the suffix ABI.

The input cut at 280 is the successful vector reduction. The cut at 368
admits any previously committed prefix, including an initial invalid group.
Short inputs join at 381. Words are zero-based from the linked batch symbol.
Trust Capstone, Z3 and this integer model of the selected A64 instructions.
Assume intact descriptors, nonwrapping column ranges, ordinary memory and a
separate 448-byte frame. The call check ends at entry to the scalar function.
"""
import argparse
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import capstone as cs
from capstone import arm64 as a
import z3 as z

if __package__:
    from . import arm, path_evidence, vector_step
else:
    import arm
    import path_evidence
    import vector_step

require = arm.require
N = 1 << 64
LIMIT = N*N
GUARDS = {283: "maintenance", 286: "payments", 305: "scheduled", 311: "collected",
          318: "waived", 331: "count", 355: "fees"}
WIDTHS = (1, 8, 8, 8, 8, 8, 8, 1)
# Live locations at the vector header and at the scalar exit. The maintenance
# count is in x28. Its spill at +0x50 becomes scratch after word 270.
LIVE = ("x28", "x11", "x23", 144, 136, 128, 120, 152, 104, 112, 96, 88)


def decode(raw, base):
    decoder = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    instructions = list(decoder.disasm(raw[280*4:412*4], base+280*4))
    require(len(instructions) == 132, "undecoded commit instruction")
    return dict(enumerate(instructions, 280))


def wide(values):
    m, sh, sl, ch, cl, wh, wl, p, qh, ql, ph, pl = values
    return dict(maintenance=m, scheduled=N*sh+sl, collected=N*ch+cl,
                waived=N*wh+wl, payments=p, count=N*qh+ql, fees=N*ph+pl)


def register(ins, reg):
    r = ins.reg_name(reg)
    return {"lr": "x30", "fp": "x29"}.get(r, r)


class State:
    def __init__(self, code, base):
        self.code, self.base = code, base
        self.facts, self.proved = [], []
        self.mem, self.reg = {}, {"xzr": z.IntVal(0)}
        self.i, self.size = z.Ints("i len")
        self.facts += [self.i >= 0, self.i <= self.size, self.size <= 65535]
        self.reg.update(x0=self.size, x22=self.i, x24=8*self.i, sp=self.word("stack"))
        self.facts.append(self.reg["sp"]+448 < N)
        self.old = [self.word("old_"+name) for name in arm.FIELDS]
        for slot, value in zip(LIVE, self.old, strict=True):
            (self.mem if isinstance(slot, int) else self.reg)[slot] = value
        self.data = [self.word("data_"+name) for name in arm.COLUMNS]
        self.descriptors = {}
        for j, (ptr, width) in enumerate(zip(self.data, WIDTHS, strict=True)):
            desc = self.word("desc_"+arm.COLUMNS[j])
            self.facts.append(ptr + width*self.size <= N)
            self.descriptors[desc] = ptr
            if j < 7:
                self.reg[f"x{j+1}"] = desc
            else:
                self.mem[64] = desc
        for r in ("x18", "x19", "x29"):
            self.reg[r] = self.word("preserve_"+r)
        self.original = dict(self.reg)
        self.flags = self.mem[64]
        self.carry = self.zero = None

    def word(self, name, limit=N):
        x = z.Int(name)
        self.facts.extend((x >= 0, x < limit))
        return x

    def prove(self, label, *claims):
        goal = z.simplify(z.And(*claims))
        if not z.is_true(goal):
            solver = z.SolverFor("QF_LIA")
            solver.set(timeout=60000)
            solver.add(*self.facts, z.Not(goal))
            verdict = solver.check()
            require(verdict == z.unsat, f"{label} failed ({verdict})")
        self.proved.append(label)

    def live(self):
        return [self.mem[s] if isinstance(s, int) else self.reg[s] for s in LIVE]

    def possible(self):
        solver = z.SolverFor("QF_LIA")
        solver.set(timeout=60000)
        solver.add(*self.facts)
        require(solver.check() == z.sat, "empty cut assumptions")

    def group_layout(self, index, values, *, entering):
        """Use the loop checker's own cut, instantiated on mathematical integers."""
        args = (list(self.descriptors), values, self.size, self.original["x19"])
        x, stack, constants = vector_step._group(args, index)
        require(set(constants) == set(range(5)), "different constant registers")
        # The step uses x17 only on entry. Its bound moves to x26 at 84.
        if entering:
            x["x20"] = x["x26"] = x.pop("x17")
        self.prove("reduction layout" if entering else "loop layout",
                   *(self.reg[k] == v for k, v in x.items()),
                   *(self.mem[k] == v for k, v in stack.items()))

    def preserved(self):
        return [self.reg[r] == self.original[r] for r in ("x18", "x19", "x29", "sp")]

    def header(self, index):
        return [*self.preserved(), self.mem[64] == self.flags, self.reg["x22"] == index,
                self.reg["x24"] == 8*index,
                *(self.reg[f"x{r}"] == self.original[f"x{r}"] for r in range(8))]

    def execute(self, index):
        ins = self.code[index]
        op, args = ins.mnemonic, ins.operands
        require(ins.address == self.base+index*4 and not ins.writeback and
                all(v.shift.type == 0 and v.ext == 0 for v in args), "unsupported operands")

        def name(arg):
            require(arg.type == a.ARM64_OP_REG, "expected register")
            return register(ins, arg.reg)

        def get(arg):
            if arg.type == a.ARM64_OP_IMM:
                return z.IntVal(arg.imm)
            r = name(arg)
            if r.startswith("d"):
                return self.reg["v"+r[1:]][0]
            if r.startswith("v"):
                require(arg.vector_index in (0, 1), "bad lane")
                return self.reg[r][arg.vector_index]
            return self.reg[r]

        def put(arg, value):
            r = name(arg)
            if r == "xzr":
                return
            if r.startswith("d"):
                require(r == "d5", "changed vector live state")
                self.reg["v"+r[1:]] = (value, z.IntVal(0))
            elif r.startswith("w"):
                self.prove(f"zero extension {index}", value >= 0, value < 1 << 32)
                self.reg["x"+r[1:]] = self.reg[r] = value
            else:
                require(r.startswith("x"), "unexpected destination")
                self.reg[r] = z.simplify(value)
                self.reg.pop("w"+r[1:], None)

        if op in ("ldr", "ldp", "str", "stp"):
            mem = args[-1].mem
            base = register(ins, mem.base)
            require(not mem.index and all(name(v).startswith("x") for v in args[:-1]),
                    "unexpected transfer")
            if base == "sp":
                for j, operand in enumerate(args[:-1]):
                    slot = mem.disp+8*j
                    require(0 <= slot < 288 and slot % 8 == 0, "outside private locals")
                    if op.startswith("st"):
                        self.mem[slot] = get(operand)
                    else:
                        put(operand, self.mem[slot])
            else:
                require(op == "ldr" and mem.disp == 0 and index >= 384, "unexpected external load")
                put(args[0], self.descriptors[self.reg[base]])
        elif op in ("mov", "fmov"):
            put(args[0], get(args[1]))
        elif op == "addp":
            value = sum(self.reg[name(args[1])])
            self.prove(f"pair reduction {index}", value < N)
            put(args[0], value)
        elif op in ("cinc", "cset"):
            require(ins.cc == a.ARM64_CC_HS, "wrong carry condition")
            value = z.If(self.carry, 1, 0) + (get(args[1]) if op == "cinc" else 0)
            put(args[0], z.If(value >= N, value-N, value))
        elif op == "lsl":
            require(args[2].imm == 3, "wrong scale")
            value = get(args[1])*8
            self.prove("scaled index", value < N)
            put(args[0], value)
        elif op in ("add", "adds", "adc", "adcs", "sub", "subs", "cmp", "sbcs"):
            x, y = map(get, args[-2:])
            if op.startswith("a"):
                value = x + y + (z.If(self.carry, 1, 0) if op.startswith("adc") else 0)
                carry = value >= N
                result = value - N*z.If(carry, 1, 0)
            else:
                value = x - y - (z.If(self.carry, 0, 1) if op == "sbcs" else 0)
                carry = value >= 0
                result = value + N*z.If(carry, 0, 1)
            if op.endswith("s") or op == "cmp":
                self.carry, self.zero = carry, result == 0
            if op != "cmp":
                put(args[0], result)
        else:
            raise ValueError(f"unexpected operation {index} {op}")

    def branch(self, index, target):
        ins = self.code[index]
        require(ins.operands[-1].imm == self.base + 4*target, "wrong branch target")
        if ins.mnemonic in ("tbnz", "tbz"):
            r, bit, _ = ins.operands
            require(bit.imm == 0, "unexpected test bit")
            return self.reg[register(ins, r.reg)] % 2 == int(ins.mnemonic == "tbnz")
        return {"b.hs": self.carry, "b.lo": z.Not(self.carry),
                "b.hi": z.And(self.carry, z.Not(self.zero)),
                "b.ls": z.Or(z.Not(self.carry), self.zero)}[ins.mnemonic]


    def merge(self):
        self.facts.append(self.i+256 <= self.size)
        self.reg["x20"] = self.reg["x26"] = self.i+256
        self.group_layout(self.i, self.old, entering=True)
        paid = self.reg["x9"] = self.word("paid", 257)
        require(vector_step.SUMS == {"total": (17, 18), "pc": (7, 16),
                                     "mc": (21, 23), "mw": (20, 22)}, "changed lane placement")
        delta = {}
        for name, lo, hi in (("count", 17, 18), ("fees", 7, 16),
                             ("collected", 21, 23), ("waived", 20, 22)):
            low = self.reg[f"v{lo}"] = [self.word(f"low_{lo}_{j}") for j in range(2)]
            high = self.reg[f"v{hi}"] = [self.word(f"high_{hi}_{j}", 128) for j in range(2)]
            delta[name] = N*sum(high) + sum(low)
        delta.update(maintenance=256-paid, payments=paid, scheduled=delta["collected"]+delta["waived"])
        expected = {k: v+delta[k] for k, v in wide(self.old).items()}
        self.possible()
        for index in range(280, 367):
            if index not in GUARDS:
                self.execute(index)
                continue
            name = GUARDS[index]
            overflow = expected[name] >= (N if index < 300 else LIMIT)
            self.prove(f"overflow {index} {name}", self.branch(index, 368) == overflow)
            self.prove(f"rollback {index}", *self.header(self.i),
                       *(x == y for x, y in zip(self.live(), self.old, strict=True)))
        # Check each field with just its own bound. This also admits any
        # order of valid additions inside the group.
        for k, v in wide(self.live()).items():
            limit = N if k in ("maintenance", "payments") else LIMIT
            self.prove(f"commit {k}", z.Implies(expected[k] < limit, v == expected[k]))
        self.prove("advance", *self.header(self.i+256), self.reg["x17"] == self.i+512,
                   self.branch(367, 83) == (self.i+512 <= self.size))
        self.group_layout(self.i+256, self.live(), entering=False)

    def suffix(self, short):
        if short:
            self.facts.extend((self.i == 0, self.size < 256))
            self.reg["x16"] = self.flags
            for j, x in enumerate(self.old):
                self.mem[176+8*j] = x
        for index in range(381 if short else 368, 383):
            self.execute(index)
        self.prove("prefix at exit", *self.preserved(), self.reg["x0"] == self.size,
                   self.reg["x22"] == self.i, self.branch(383, 414) == (self.i == self.size),
                   *(self.mem[176+8*j] == x for j, x in enumerate(self.old)))
        self.facts.append(self.i < self.size)
        self.possible()
        for index in range(384, 411):
            self.execute(index)
        self.prove("call frame", *self.preserved(), self.reg["x0"] == self.reg["sp"]+176,
                   self.reg["x1"] == self.reg["sp"]+160, self.reg["x22"] == self.i,
                   *(self.mem[176+8*j] == x for j, x in enumerate(self.old)))
        for j, width in enumerate(WIDTHS):
            if 1 <= j <= 3:
                ptr, size = self.reg[f"x{2*j}"], self.reg[f"x{2*j+1}"]
            else:
                pos = 160 if j == 0 else 16*(j-4)
                ptr, size = self.mem[pos], self.mem[pos+8]
            self.prove("suffix "+arm.COLUMNS[j], ptr == self.data[j]+width*self.i,
                       size == self.size-self.i, ptr+width*size <= N)


def check(code, base, target):
    require(code[411].mnemonic == "bl" and code[411].operands[0].imm == target,
            "wrong scalar target")
    group, tail, short = (State(code, base) for _ in range(3))
    group.merge()
    tail.suffix(False)
    short.suffix(True)
    return dict(merge=group.proved, suffix=tail.proved, short=short.proved)


# Change decoded words after authenticating the original region. Each edit
# must fail the intended arithmetic, control flow or descriptor obligation.
EDITS = {
    281: (1 << 5, "overflow 283"), 283: (1, "overflow 283"), 286: (1, "overflow 286"),
    290: (1 << 20, "overflow 305"), 304: (1 << 16, "overflow 305"),
    305: (1, "overflow 305"), 311: (1 << 24, "overflow 311"),
    312: (1 << 10, "rollback 318"), 318: (1 << 24, "overflow 318"),
    331: (1, "overflow 331"), 355: (1, "overflow 355"), 358: (1 << 10, "advance"),
    361: (1, "commit count"), 367: (1, "advance"),
    371: (1, "prefix at exit"), 383: (1, "prefix at exit"),
    403: (1 << 10, "call frame"), 406: (2 << 16, "suffix w"),
    411: (1, "wrong scalar target"),
}


def controls(raw, base, target):
    rejected = {}
    for index, (mask, label) in EDITS.items():
        altered = bytearray(raw)
        start = index*4
        word = int.from_bytes(raw[start:start+4], "little") ^ mask
        altered[start:start+4] = word.to_bytes(4, "little")
        code = decode(bytes(altered), base)
        try:
            if index < 368:
                State(code, base).merge()
            elif index < 411:
                State(code, base).suffix(False)
            else:
                check(code, base, target)
        except ValueError as e:
            require(str(e).startswith(label) and ("(sat)" in str(e) or index == 411),
                    f"unexpected rejection at {index}: {e}")
            rejected[str(index)] = str(e)
        else:
            raise ValueError(f"unobserved commit edit {index}")
    return rejected


def audit(image, kind, *, mutations=False):
    data = path_evidence.read_regular(image, 0x100000, "grouped image")
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "measure"
        p.write_bytes(data)
        linked = arm.Image(p)
        raw = arm.linked(p)
    base, _ = linked.symbol(arm.SYMBOL)
    target, scalar = linked.symbol("_mk_fn7")
    digest = sha256(raw).hexdigest()
    require(digest == vector_step.BATCH_SHA[kind] and arm.grouped_frame(linked, raw) == 1088,
            "wrong batch")
    code = decode(raw, base)
    result = check(code, base, target)
    return dict(kind=kind, entry=base, image_sha256=sha256(data).hexdigest(), batch_sha256=digest,
                scalar_sha256=sha256(scalar).hexdigest(), scalar_entry=target, words=132,
                guards=GUARDS, checks=result, solver=z.get_version_string(), capstone=version("capstone"),
                rejected=controls(raw, base, target) if mutations else {})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=vector_step.BATCH_SHA, required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
