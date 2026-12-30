"""Compare each batch operation in adaptive_cpu to isa_crosscheck_spec.

The projection here is local. Addresses are independent 64-bit bases plus
object offsets. The proof in adaptive_proof.py checks initialized cells,
bounds, cut invariants, the selector and the full symbolic paths separately.
This check does not assume those paths' arithmetic or branch conditions.
"""
from collections import Counter
from copy import copy
import json
import struct
import sys
from types import SimpleNamespace

import z3 as z

if __package__:
    from . import adaptive_cpu as cpu, adaptive_proof as proof
    from .isa_crosscheck_spec import Access, Difference, bit, check, const, resize
else:
    import adaptive_cpu as cpu
    import adaptive_proof as proof
    from isa_crosscheck_spec import Access, Difference, bit, check, const, resize


def shape(state):
    def bank(values):
        return tuple(sorted((r, x if isinstance(x, cpu.Address) else x.size())
                            for r, x in values.items()))

    return (state.sp, state.index is None, *(bank(bank_) for bank_ in
                                             (state.x, state.v, state.stack, state.out)))


def contexts(words):
    """Walk every edge, stopping at RET or an inductive cut as in proof.paths."""
    frame, heads = proof.LAYOUTS[len(words)]
    for root in (0, *heads):
        initial = (proof.invariant(root, proof.D, proof.I) if root else
                   cpu.CPU(proof.LENS, proof.S, proof.ROW, None, frame))
        pending = [(root, initial, set())]
        while pending:
            pc, state, visited = pending.pop()
            while True:
                check(0 <= pc < len(words) and pc not in visited, "unexpected control flow")
                visited.add(pc)
                if pc == 749:
                    proof.selector(state)
                yield pc, state
                jump = state.step(pc, words[pc])
                if jump is None:
                    pc += 1
                elif jump[0] is True:
                    pc = jump[1]
                else:
                    if jump[1] not in heads:
                        pending.append((jump[1], state.fork(), visited.copy()))
                    pc += 1
                if pc == -1 or pc in heads:
                    break


def variable(key, bits=64):
    return z.BitVec("local_" + str(key), bits)


def physical(v):
    if isinstance(v, cpu.Address):
        return variable(f"base_{v.obj}_{v.index}") + v.offset
    return v


class Step(cpu.CPU):
    """Forget operand values, retaining the object and register types only.

    Track every transfer at the slot interface. The three special reads
    bypassing slots (selector bytes, replicate and indexed column loads)
    are recovered from the read set and typed row value.
    """
    def __init__(self, before):
        def fresh(values, prefix, size):
            return {r: v if isinstance(v, cpu.Address) else variable(f"{prefix}{r}", size)
                    for r, v in values.items()}

        lengths = [variable(f"len{i}") for i in range(8)]
        opening = [variable(f"opening{i}") for i in range(12)]
        row = [variable(f"row{i}", 8 if i in (0, 7) else 64) for i in range(8)]
        # The three cut invariants place the row cursor in X8.
        super().__init__(lengths, opening, row, None if before.index is None else variable("x8"),
                         before.frame)
        self.stack = fresh(before.stack, "stack", 64)
        self.out = fresh(before.out, "out", 64)
        self.x = fresh(before.x, "x", 64)
        self.v = fresh(before.v, "q", 128)
        self.sp = before.sp
        self.flags = variable("nzcv", 4)
        self.zero = bit(self.flags, 2)
        self.carry = bit(self.flags, 1)
        self.events = []
        self.stores = {"out": {}, "stack": {}}

    def slot(self, addr, offset, value=None):
        result = super().slot(addr, offset, value)
        start = physical(addr) + offset
        if addr == cpu.SP:
            start += self.sp
        if value is not None:
            bank = "stack" if addr == cpu.SP else "out"
            pos = (self.sp if addr == cpu.SP else 0) + offset
            self.stores[bank][pos] = value
        self.events.append(Access(value is not None, start, physical(result)))
        return result

    def register(self, key):
        if key == "sp":
            return physical(cpu.SP) + self.sp
        if key == "nzcv":
            return self.flags
        index = int(key[1:])
        if key.startswith("q"):
            return resize(self.v[index], 128)
        return physical(self.x[index])

    def memory_state(self, prior):
        """Every live slot must contain its last store or its original value."""
        for bank in ("stack", "out"):
            after = getattr(self, bank)
            old = getattr(prior, bank)
            expected = {k: v for k, v in old.items() if bank != "stack" or k >= self.sp}
            expected.update(self.stores[bank])
            check(expected.keys() == after.keys(), "unexpected live memory cells")
            for k, value in expected.items():
                if after[k] is not value:
                    yield physical(after[k]) == physical(value)

    def accesses(self):
        """Return the typed access trace and the indexed-read safety claims."""
        if self.reads:
            check(not self.events and len(self.reads) in (1, 16), "unexpected vector read")
            lo = min(self.reads)
            end = lo + len(self.reads)
            check(self.reads == set(range(lo, end)) and len(self.safety) == 1,
                  "noncontiguous selector read")
            data = self.kinds[lo] if end == lo+1 else z.Concat(*reversed(self.kinds[lo:end]))
            address = physical(cpu.Address("data", 0)) + lo
            return [Access(False, address, data)], [self.safety[0] == z.UGE(self.lengths[0], end)]
        if self.safety:
            check(not self.events and len(self.safety) == 2 and self.index is not None,
                  "unknown memory read")
            items = [(j, term) for j, term in enumerate(self.row)
                     if any(z.eq(v, resize(term, 64)) for v in self.x.values() if z.is_bv(v))]
            check(len(items) == 1, "expected exactly one row read")
            col, data = items[0]
            address = physical(cpu.Address("data", col)) + self.index * (data.size()//8)
            return [Access(False, address, data)], [
                self.safety[0], self.safety[1] == z.ULT(self.index, self.lengths[col])]
        return self.events, []


def equivalent(before, pc, word, effect):
    """Prove equality by refuting a differing register, flag, edge or memory transfer."""
    machine = Step(before)
    prior = machine.fork()
    jump = machine.step(pc, word)
    actual, claims = machine.accesses()
    claims.extend(machine.memory_state(prior))
    substitutions = [(term, prior.register(key)) for key, term in effect.inputs.items()]

    def lift(expr):
        return z.substitute(expr, *substitutions)

    for event in effect.memory:
        # CPU.slot represents Q spills as two little-endian 64-bit cells.
        parts = []
        n = 0
        while n < event.size:
            check(actual, "missing typed memory event")
            piece, actual = actual[0], actual[1:]
            check(event.write == piece.write and n + piece.size <= event.size,
                  "unexpected typed access direction or width")
            claims.append(lift(event.address) + n == piece.address)
            parts.append(piece.value)
            n += piece.size
        joined = parts[0] if len(parts) == 1 else z.Concat(*reversed(parts))
        if event.write:
            claims.append(lift(event.value) == joined)
        else:
            substitutions.append((event.value, joined))
    check(not actual, "extra typed memory event")

    # Check all potentially changed physical cells, including any extra
    # destination in either interpreter. D writes zero upper Q bits.
    keys = set(effect.changes) | {"sp", "nzcv"}
    for prefix, bank, old in (("x", machine.x, prior.x), ("q", machine.v, prior.v)):
        check(old.keys() <= bank.keys(), "register disappeared")
        keys.update(prefix + str(k) for k, v in bank.items() if k not in old or v is not old[k])
    next_pc = const(effect.ins.address + 4)
    if jump is not None:
        test, target = jump
        if target == -1:
            next_pc = prior.register("x30")
        else:
            dest = const(effect.ins.address + 4*(target - pc))
            next_pc = z.If(test, dest, next_pc)
    for key in sorted(keys):
        expected = lift(effect.changes[key]) if key in effect.changes else prior.register(key)
        if key == "pc":
            claims.append(expected == next_pc)
        elif key == "nzcv":
            # The batch proof projects only the carry and zero flags.
            claims.extend([bit(expected, 2) == machine.zero, bit(expected, 1) == machine.carry])
        else:
            claims.append(expected == machine.register(key))

    solver = z.SolverFor("QF_BV")
    solver.set(timeout=10000)
    solver.add(z.Not(z.And(*claims)))
    result = solver.check()
    check(result != z.unknown, f"batch[{pc}]: unresolved symbolic comparison")
    if result == z.sat:
        raise Difference(f"batch[{pc}]: symbolic effects differ")
    return len(claims)


def audit(raw, effects):
    words = struct.unpack("<989I", raw)
    check(len(words) == len(effects), "incomplete independent batch")
    seen = set()
    visits = comparisons = 0
    by_pc = Counter()
    for pc, before in contexts(words):
        visits += 1
        key = pc, shape(before)
        if key in seen:
            continue
        seen.add(key)
        comparisons += equivalent(before, pc, words[pc], effects[pc])
        by_pc[pc] += 1
    check(set(by_pc) == set(range(len(words))), "unreached instruction")
    return dict(words=len(by_pc), visits=visits, unsat=len(seen), claims=comparisons,
                distinct_contexts=dict(sorted(Counter(by_pc.values()).items())))


# The independent symbolic evaluator supplies expressions and memory
# observations. Makoto determines the paths, selector pairs and receipts.
FRAME, HEADS = proof.LAYOUTS[989]
STACK = physical(cpu.SP)
LEDGER = physical(cpu.LEDGER)
COLUMNS = [physical(cpu.Address("data", i)) for i in range(8)]
DESCRIPTORS = [physical(cpu.Address("desc", i)) for i in range(8)]


def delta(address, base):
    diff = z.simplify(address - base)
    return diff.as_signed_long() if z.is_bv_value(diff) else None


class PathState:
    def __init__(self, root):
        init = (proof.invariant(root, proof.D, proof.I) if root else
                cpu.CPU(proof.LENS, proof.S, proof.ROW, None, FRAME))
        self.reg = {"sp": STACK + init.sp}
        self.reg.update({f"x{k}": physical(v) for k, v in init.x.items()})
        self.reg.update({f"q{k}": resize(v, 128) for k, v in init.v.items()})
        self.stack = {k: physical(v) for k, v in init.stack.items()}
        self.out = {}
        self.path = []
        self.safety = []
        self.reads = set()
        self.kinds = init.kinds
        self.lengths = init.lengths

    def fork(self, predicate):
        child = copy(self)
        for key in ("reg", "stack", "out", "safety", "reads"):
            setattr(child, key, getattr(self, key).copy())
        child.path = self.path + [predicate]
        return child

    def transfer(self, address, n, value, level):
        at = delta(address, STACK)
        if at is not None:
            check(n in (8, 16) and at % n == 0 and level <= at and
                  at + n <= (8 if value is None else 0), "stack bounds")
            if value is not None:
                for j in range(0, n, 8):
                    self.stack[at+j] = z.Extract(8*j+63, 8*j, value)
            elif n == 16:
                return z.Concat(self.stack[at+8], self.stack[at])
            else:
                return self.stack[at]
            return
        at = delta(address, LEDGER)
        if at is not None:
            check(n == 8 and at % 8 == 0 and 0 <= at < 96, "ledger bounds")
            if value is not None:
                check(at == len(self.out)*8, "out of order publication")
                self.out[at] = value
                return
            return self.out.get(at, proof.S[at//8])
        check(value is None, "non-private write")
        for i, desc in enumerate(DESCRIPTORS):
            at = delta(address, desc)
            if at is not None:
                check(n == 8 and at in (0, 8), "descriptor bounds")
                return self.lengths[i] if at else COLUMNS[i]
        at = delta(address, COLUMNS[0])
        if at is not None:
            check(0 <= at and at + n <= 257, "SIMD bounds")
            self.safety.append(z.UGE(self.lengths[0], at+n))
            self.reads.update(range(at, at+n))
            return self.kinds[at] if n == 1 else z.Concat(*reversed(self.kinds[at:at+n]))
        for i, base in enumerate(COLUMNS):
            size = 1 if i in (0, 7) else 8
            if delta(address, base + (proof.I << (3 if size == 8 else 0))) == 0:
                check(n == size, "wrong column width")
                self.safety.append(z.ULT(proof.I, self.lengths[i]))
                return proof.ROW[i]
        raise ValueError("unaccounted read address")

    def step(self, op):
        bindings = [(v, self.reg[k]) for k, v in op.inputs.items()]

        def lift(term):
            return z.substitute(term, *bindings) if bindings else term

        old = delta(self.reg["sp"], STACK)
        new = delta(lift(op.changes["sp"]), STACK) if "sp" in op.changes else old
        check(new is not None and -FRAME <= new <= 0 and new % 16 == 0, "frame bounds")
        for access in op.memory:
            word = self.transfer(lift(access.address), access.size,
                                 lift(access.value) if access.write else None, min(old, new))
            if not access.write:
                bindings.append((access.value, word))
        self.reg.update({k: lift(v) for k, v in op.changes.items() if k != "pc"})
        if old < new:
            self.stack = {k: v for k, v in self.stack.items() if k >= new}
        return lift(op.changes["pc"])

    def project(self, end):
        # The source proof distinguishes pointer tags from integers. Check
        # each tag numerically against its own arbitrary base before retyping.
        state = SimpleNamespace(frame=FRAME, heads=HEADS, sp=delta(self.reg["sp"], STACK),
                                path=self.path, out=self.out, stack=self.stack.copy(),
                                x={int(k[1:]): v for k, v in self.reg.items() if k.startswith("x")},
                                v={int(k[1:]): v for k, v in self.reg.items() if k.startswith("q")})
        expected = (proof.invariant(end, proof.D, proof.I) if end != -1 else
                    SimpleNamespace(x={}, stack={0: cpu.Address("desc", 7)}))
        for actual, wanted in ((state.x, expected.x), (state.stack, expected.stack)):
            for key, tag in wanted.items():
                if isinstance(tag, cpu.Address):
                    check(delta(actual[key], physical(tag)) == 0, "different pointer at cut")
                    actual[key] = tag
        return state


def selector(expr, kinds):
    # Reassociate full 64-bit additions only. Require exactly one term
    # for every adjacent pair, and prove its width and value independently.
    def split(term):
        check(term.size() == 64, "partial selector sum")
        if z.is_app_of(term, z.Z3_OP_BADD):
            for child in term.children():
                yield from split(child)
        else:
            yield term

    positions = {byte.get_id(): i for i, byte in enumerate(kinds)}
    check(len(positions) == len(kinds) == 257, "missing selector term")
    terms = list(split(z.simplify(expr, flat=False)))
    variables = [[positions.get(v.get_id(), 257) for v in z.z3util.get_vars(term)]
                 for term in terms]
    order = schedule_query("pairs", variables)
    equal = [term == z.If(kinds[i] == kinds[i+1], const(0), const(1))
             for term, i in zip(terms, order, strict=True)]
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=10000)
    solver.add(z.Not(z.And(*equal)))
    check(solver.check() == z.unsat, "wrong selector contribution")


def schedule_query(mode, *values):
    from core_binding import encoded, run_checker

    return json.loads(run_checker("reconciliation/path_schedule", [mode], map(encoded, values)))


def path_bits(expr):
    return json.loads(proof.circuit_query("words", "paths", [expr]))[0]


def dimacs(formula):
    return proof.circuit_query("expression", "paths", [formula])


def certify(formula, directory, cadical, timeout):
    return proof.core_binding.certify(dimacs(formula), directory, cadical, timeout)


def destinations(op, target, entry):
    if op.ins.mnemonic == "ret":
        return []
    if op.conditional:
        check(z.is_app_of(target, z.Z3_OP_ITE), "branch predicate")
    choices = target.children()[1:] if op.conditional else (target,)
    offsets = [delta(dest, const(entry)) for dest in choices]
    check(None not in offsets, "unknown destination")
    return offsets


def replay_paths(ops, entry, directory, cadical, timeout):
    if cadical:
        directory.mkdir()
    check(directory.is_dir() and not directory.is_symlink(), "invalid proof directory")
    edges = [destinations(op, op.changes["pc"], entry) for op in ops]
    pending, receipts = [], []
    for root, end, label, steps in schedule_query("plan", edges):
        run = pending.pop() if pending else PathState(root)
        for pc in steps:
            if pc == 749:
                check(run.reads == set(range(257)), "selector inputs")
                selector(run.reg["x8"], run.kinds)
                run.reg["x8"] = proof.SAMPLE
            op = ops[pc]
            target = run.step(op)
            # Check the actual effects against the graph used for scheduling.
            check(destinations(op, target, entry) == edges[pc], "changed destination")
            if op.ins.mnemonic == "ret":
                run.safety.append(target == z.BitVec("saved_x30", 64))
            elif op.conditional:
                cond = target.arg(0)
                pending.append(run.fork(cond))
                run = run.fork(z.Not(cond))
        state = run.project(end)
        assumptions = list(run.path)
        if root:
            assumptions.append(z.ULT(proof.I, proof.N))
        claims = [*run.safety, *proof.obligations(root, end, state)]
        formula = z.And(*assumptions, z.Not(z.And(*claims)))
        print(f"Checking {label}", file=sys.stderr, flush=True)
        receipts.append([label, *certify(formula, directory / label, cadical, timeout)])
    check(not pending, "incomplete coverage")
    result = schedule_query("report", edges, receipts)
    proof.core_binding.inventory(directory, set(result["certificates"]))
    return result
