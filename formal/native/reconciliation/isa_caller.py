"""Symbolic execution of the pinned closure and adapter with a batch contract.

Use only Capstone operands and the independent Z3 effects. Start with
undefined volatile registers and unreadable stack. Revisit every guard
with arbitrary lengths, then execute the measured caller using its full
16 ranges. Havoc the output of every checked batch, including both result
registers, to test all possible count and status decisions.
"""
import z3 as z

if __package__:
    from . import isa_memory as mem
else:
    import isa_memory as mem

STACK, SAVED, COLS = mem.STACK, mem.SAVED, mem.COLS
const, check, offset, evaluate = mem.const, mem.check, mem.offset, mem.evaluate
CLOSURE, ADAPTER, PANIC = 0x3080, 0x1098c, 0x45b78
CAPTURE, HEADER, OUTPUT = z.BitVecs("capture header output", 64)
TOTAL = 1000000
CHUNK = 65535


def successor(op, values):
    target = op.changes["pc"]
    if not op.conditional:
        return [(evaluate(target, values), z.BoolVal(True))]
    check(z.is_app_of(target, z.Z3_OP_ITE), "unknown branch")
    cond = evaluate(target.arg(0), values)
    return [(target.arg(1), cond), (target.arg(2), z.simplify(z.Not(cond)))]


def position(target, base):
    at = offset(target, const(base))
    check(at is not None and at % 4 == 0, "non-local continuation")
    return at // 4


class Caller(mem.Analysis):
    def __init__(self, closure, adapter):
        super().__init__(closure)
        self.adapter = adapter
        self.guard_words = set()
        self.calls = []
        self.failures = 0
        self.success = 0
        self.path_count = 0
        self.lengths = mem.LENGTHS

    def data(self, s, op, values, level, adapter):
        site = ("adapter" if adapter else "closure", self.pc)
        for access in op.memory:
            addr = evaluate(access.address, values)
            size = access.size
            at = offset(addr, STACK)
            if at is not None:
                high = 160 if adapter else 336
                check(level <= at and at+size <= high and at % size == 0,
                      f"out of frame {site}: {at}")
                if access.write:
                    s.write(at, evaluate(access.value, values))
                else:
                    values.append((access.value, s.read(at, size)))
                self.accesses.add((*site, "stack", at, size, access.write))
                continue
            if access.write:
                dest = offset(addr, OUTPUT)
                check(not adapter and dest is not None and size == 8 and 0 <= dest <= 88 and
                      dest % 8 == 0 and not (s.written & (1 << (dest//8))), "output escape or overlap")
                slot = (2, 1, 4, 3, 6, 5, 9, 8, 0, 7, 11, 10)[dest//8]
                self.prove(s, evaluate(access.value, values) == s.read(160+8*slot, 8),
                           "tuple permutation")
                s.written |= 1 << (dest//8)
                self.accesses.add((*site, "output", dest, size, True))
            elif not adapter and offset(addr, CAPTURE) == 0 and size == 8:
                values.append((access.value, HEADER))
                self.accesses.add((*site, "capture", 0, size, False))
            else:
                k = offset(addr, HEADER)
                check(adapter and k is not None and 0 <= k < 192 and size == 8 and k % 24 in (8,16),
                      "unexpected vector header read")
                values.append((access.value, (COLS if k % 24 == 8 else self.lengths)[k//24]))
                self.accesses.add((*site, "header", k, size, False))

    def instruction(self, s, pc, *, adapter):
        self.pc = pc
        code = self.adapter if adapter else self.code
        check(0 <= pc < len(code), "invalid caller PC")
        self.visited.add((adapter, pc))
        op = code[pc]
        check(op.inputs.keys() <= s.regs.keys(), f"dead caller register at {pc}")
        values = [(term, s.regs[key]) for key, term in op.inputs.items()]
        old = offset(s.regs["sp"], STACK)
        new = offset(evaluate(op.changes["sp"], values), STACK) if "sp" in op.changes else old
        low, high = (0,160) if adapter else (160,336)
        check(new is not None and low <= new <= high and new % 16 == 0, "misaligned caller SP")
        self.data(s, op, values, min(new, old), adapter)
        for key, expr in op.changes.items():
            if key != "pc":
                s.regs[key] = evaluate(expr, values)
        if new > old:
            for at in range(old, new):
                s.memory.pop(at, None)
        return successor(op, values)

    def guard(self):
        """Prove the early rejection conditions independently of the timed calls."""
        lo, hi = z.BitVecs("lo hi", 64)
        valid = z.And(z.ULE(lo, hi), z.ULE(hi-lo, CHUNK), z.ULE(hi, mem.N),
                      *(n == mem.N for n in self.lengths[1:]))
        regs = dict(SAVED, sp=STACK+160, x0=STACK+160, x1=HEADER, x2=lo, x3=hi)
        todo = [(0, mem.State(regs, {}, ()), set())]
        while todo:
            pc, s, history = todo.pop()
            check(pc not in history, "guard loop")
            if pc == 34:
                self.prove(s, z.And(valid, s.regs["x9"] == hi-lo), "range validation")
                check(mem.feasible(s), "inconsistent guard success")
                self.path_count += 1
                continue
            check(pc < 34 or pc in (75, 76), "unknown guard exit")
            self.guard_words.add(pc)
            edges = self.instruction(s, pc, adapter=True)
            check(not s.memory and not s.written, "guard wrote memory")
            for dst, condition in edges:
                if self.adapter[pc].ins.mnemonic == "ret":
                    self.prove(s, z.And(z.Not(valid), s.regs["x0"] == 0, s.regs["x1"] == 7,
                                        s.regs["sp"] == STACK+160, dst == SAVED["x30"],
                                        *(s.regs[k] == v for k,v in SAVED.items())), "guard refusal")
                    check(mem.feasible(s), "inconsistent guard refusal")
                    self.path_count += 1
                else:
                    todo.append((position(dst, ADAPTER), s.fork(condition), history | {pc}))

    def batch(self, s):
        """Check every precondition of the separately proved batch memory interface."""
        lo = CHUNK * len(self.calls)
        hi = min(TOTAL, lo+CHUNK)
        check(lo < hi, "extra batch")
        self.prove(s, z.And(s.regs["sp"] == STACK, s.regs["x0"] == STACK+160,
                            s.regs["x30"] == ADAPTER+72*4), "batch entry")
        for j, col in enumerate(COLS):
            at = 16+16*j
            ptr = s.regs[f"x{1+j}"] if j < 7 else s.read(0, 8)
            self.prove(s, z.And(ptr == STACK+at,
                                s.read(at, 8) == col+lo*mem.STRIDE[j],
                                s.read(at+8, 8) == hi-lo), "descriptor mismatch")
        for k in range(12):
            word = s.read(160+8*k, 8)
            if lo == 0:
                self.prove(s, word == 0, "nonzero opening ledger")
            else:
                self.prove(s, word == self.last[k], "lost ledger between calls")
        self.calls.append([lo, hi])
        # Valid lengths always publish all words, preserve the stack and
        # return via LR. Everything else is an arbitrary adversarial result.
        self.last = [mem.fresh() for _ in range(12)]
        for k, word in enumerate(self.last):
            s.write(160+8*k, word)
        for k in range(18):
            s.regs.pop(f"x{k}", None)
        for k in range(32):
            if not 8 <= k < 16:
                s.regs.pop(f"q{k}", None)
            else:
                s.regs[f"q{k}"] = z.Concat(mem.fresh(), z.Extract(63,0,s.regs[f"q{k}"]))
        s.regs.pop("nzcv", None)
        self.pair = (mem.fresh(), mem.fresh())
        s.regs["x0"], s.regs["x1"] = self.pair

    def invoke(self, s, site):
        entry = s.regs.copy()
        pc, seen, reached = 0, set(), False
        while True:
            check(pc not in seen, "unexpected adapter loop")
            seen.add(pc)
            edges = self.instruction(s, pc, adapter=True)
            feasible = [dst for dst, taken in edges if z.is_true(taken)]
            check(len(feasible) == 1 and all(z.is_true(c) or z.is_false(c) for _,c in edges),
                  "undetermined valid adapter branch")
            dst = feasible[0]
            if self.adapter[pc].ins.mnemonic == "bl":
                check(not reached and position(dst, mem.BATCH) == 0, "wrong batch edge")
                self.batch(s)
                reached = True
                pc = position(s.regs["x30"], ADAPTER)
            elif self.adapter[pc].ins.mnemonic == "ret":
                check(reached and position(dst, CLOSURE) == site+1, "wrong return PC")
                self.prove(s, z.And(s.regs["sp"] == entry["sp"],
                                    *(s.regs[f"x{i}"] == entry[f"x{i}"] for i in range(18,31)),
                                    s.regs["x0"] == self.pair[0], s.regs["x1"] == self.pair[1]),
                           "adapter result")
                return
            else:
                pc = position(dst, ADAPTER)

    def panic(self, s, dst):
        count, status = self.pair
        lo, hi = self.calls[-1]
        check(not s.written and position(dst, PANIC) == 0, "assertion target or leaked result")
        self.prove(s, z.And(s.regs["x0"] == STACK+256, s.regs["x1"] == STACK+272,
                            s.regs["sp"] == STACK+160, s.regs["x30"] == CLOSURE+281*4,
                            s.read(256,8) == count, s.read(264,1) == z.Extract(7,0,status),
                            s.read(272,8) == hi-lo, s.read(280,1) == 0,
                            z.Or(count != hi-lo, z.Extract(7,0,status) != 0),
                            *(s.read(160+8*k,8) == w for k,w in enumerate(self.last))),
                   "assertion arguments or stale ledger")
        check(mem.feasible(s), "inconsistent assertion edge")
        self.failures += 1

    def run(self):
        self.guard()
        self.lengths = [const(TOTAL)]*8
        regs = dict(SAVED, sp=STACK+336, x0=CAPTURE, x8=OUTPUT)
        todo = [(0, mem.State(regs, {}, ()), set())]
        while todo:
            pc, s, path = todo.pop()
            check(pc not in path, "closure cycle")
            edges = self.instruction(s, pc, adapter=False)
            op = self.code[pc].ins.mnemonic
            if op == "bl":
                dst = edges[0][0]
                if pc == 280:
                    self.panic(s, dst)
                    continue
                check(position(dst, ADAPTER) == 0, "wrong adapter call")
                if self.calls:
                    self.check_pair(s)
                self.invoke(s, pc)
                # Completed tests do not constrain the next arbitrary pair.
                s.facts = ()
                todo.append((pc+1, s, path | {pc}))
            elif op == "ret":
                self.check_pair(s)
                check(s.written == 0xfff and len(self.calls) == 16, "incomplete success")
                self.prove(s, z.And(edges[0][0] == SAVED["x30"], s.regs["sp"] == STACK+336,
                                    *(z.Extract(63,0,s.regs[k]) == z.Extract(63,0,v)
                                      for k,v in SAVED.items())), "closure return")
                self.success += 1
            else:
                for target, fact in reversed(edges):
                    dest = position(target, CLOSURE)
                    # Explore each failure arm before advancing to the next
                    # call. This keeps self.pair bound to exactly this site.
                    check(len(edges) == 1 or (edges[0][0].as_long() == CLOSURE+4*278
                          and edges[1][0].as_long() == CLOSURE+4*(pc+1)), "unexpected closure edge")
                    todo.append((dest, s.fork(fact) if len(edges) > 1 else s, path | {pc}))
        check(len(self.visited) == 358 and self.success == 1 and self.failures == 32,
              "missing caller instructions or branch outcomes")
        return dict(words=len(self.visited), calls=self.calls, success=self.success, failure_edges=self.failures,
                    guard_paths=self.path_count, obligations=self.obligations,
                    unsat=self.queries, accesses=sorted(self.accesses))

    def check_pair(self, s):
        lo, hi = self.calls[-1]
        self.prove(s, z.And(self.pair[0] == hi-lo, z.Extract(7,0,self.pair[1]) == 0),
                   "accepted bad result")
        check(mem.feasible(s), "inconsistent success edge")

