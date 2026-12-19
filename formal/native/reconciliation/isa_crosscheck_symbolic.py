"""Compare each batch operation in adaptive_cpu to isa_crosscheck_spec.

The projection here is local. Addresses are independent 64-bit bases plus
object offsets. The proof in adaptive_proof.py checks initialized cells,
bounds, cut invariants, the selector and the full symbolic paths separately.
This check does not assume those paths' arithmetic or branch conditions.
"""
from collections import Counter
import struct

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
