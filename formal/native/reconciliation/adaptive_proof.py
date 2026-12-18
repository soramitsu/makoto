"""Prove the entry and the three inductive cuts of the linked guarded ARM64 batch.

Read-only. The finite symbolic paths are discharged over fixed-size words.
The row and publication equations follow Spec.lean and DeltaLedger.lean.
The caller must also check the source, the linked identity and the ABI.
"""
from hashlib import sha256
import struct
import z3 as z

if __package__:
    from .adaptive_circuit import check_sum
    from .adaptive_cpu import CPU, SAVED, SIMD, Address, bv, extend, low, require
else:
    from adaptive_circuit import check_sum
    from adaptive_cpu import CPU, SAVED, SIMD, Address, bv, extend, low, require


def variables(prefix, names):
    return [z.BitVec(prefix + field, 64) for field in names.split()]


FIELDS = "m sh sl ch cl wh wl p qh ql ph pl"
S = variables("opening_", FIELDS)
D = variables("live_", FIELDS)
ROW = [z.BitVec("k", 8), *variables("row_", "s c w n ac af"), z.BitVec("flags", 8)]
LENS = variables("length_", "kind s c w n ac af f")
N = LENS[0]
I = z.BitVec("index", 64)
SAMPLE = z.BitVec("changes", 64)
ZERO = bv(0)
VALID = z.And(z.ULE(N, 65535), *[n == N for n in LENS[1:]])
ROOM = z.And(*[z.ULE(S[j], bv(-1) - N) for j in (0, 7, 8, 10)],
             *[z.ULE(S[j], 2**64 - 131073) for j in (1, 3, 5)])
MIXED = z.And(z.UGE(N, 1024), z.UGE(SAMPLE, 96))


def wide(t, j):
    return z.Concat(t[j], t[j+1])


def store(t, j, x):
    t[j:j+2] = [z.Extract(127, 64, x), low(x, 64)]


def row_step(t, checked):
    """One independent row decision with 65- and 129-bit full sums."""
    k, s, c, w, count, ac, af, f = ROW
    conserves = extend(c, 65) + extend(w, 65) == extend(s, 65)
    maintenance = z.And(f & 7 == 4, count == 0)
    payment = z.And(f & 15 == 11, w == 0, count != 0, ac == count, af == c)
    amounts = {1: s, 3: c, 5: w, 8: count, 10: c}
    sums = {j: extend(wide(t, j), 129) + extend(v, 129) for j, v in amounts.items()}

    def status(counter, fields):
        if not checked:
            return ZERO
        ok = z.And(*[z.ULT(sums[j], 2**128) for j in fields])
        return z.If(t[counter] == -1, bv(4), z.If(ok, ZERO, bv(5)))

    code = z.If(z.Not(conserves), bv(1),
                z.If(k == 0, z.If(maintenance, status(0, (1, 3, 5)), bv(2)),
                     z.If(k == 1, z.If(payment, status(7, (8, 10)), bv(3)), bv(6))))
    next_t = list(t)
    if checked:
        next_t[0] = z.If(k == 0, t[0] + 1, t[0])
    next_t[7] = z.If(k == 0, t[7], t[7] + 1)
    for j in amounts:
        if checked or j != 1:
            active = k == 0 if j <= 5 else k != 0
            store(next_t, j, z.If(active, low(sums[j], 128), wide(t, j)))
    return code, next_t


def plus(a, b):
    """Addition of two limb pairs, as in DeltaLedger.merge."""
    v = extend(a[1], 65) + extend(b[1], 65)
    return a[0] + b[0] + extend(z.Extract(64, 64, v)), low(v, 64)


def publish(d, i):
    out = list(d)
    out[0] = d[0] + (i - (d[7] - S[7]))
    out[1:3] = plus(d[1:3], plus(d[3:5], d[5:7]))
    for j in (3, 5):
        out[j:j+2] = plus(S[j:j+2], d[j:j+2])
    return out


LAYOUTS = {1001: (560, (90, 767, 822)), 1008: (544, (85, 768, 819)),
           989: (544, (84, 761, 805))}


def payment_first(head, d):
    regs = {13: Address("data", 0), 20: Address("data", 1), 21: Address("data", 2),
            22: Address("data", 3), 23: Address("data", 4), 24: Address("data", 5),
            5: Address("data", 6), 7: Address("data", 7),
            9: d[8], 10: d[9], 14: d[10], 12: d[11]}
    slots = {0x168: Address("data", 0)}
    if head == 84:
        regs.update({30: d[0], 3: d[1], 27: d[2], 6: d[5], 2: d[6], 15: d[7]})
        slots.update({0x170: d[3], 0x178: d[4]})
    else:
        regs.update({15: S[7], 28: d[7], 27: d[3], 30: d[4], 25: d[5], 26: d[6]})
        slots.update({0x140: d[2], 0x148: d[1], 0x150: d[0], 0x158: S[5],
                      0x160: S[6], 0x170: S[3], 0x178: S[4]})
    return regs, slots


def valid_first(head, d):
    regs = {20: Address("data", 1), 21: Address("data", 2), 22: Address("data", 3),
            5: Address("data", 4), 23: Address("data", 5), 24: Address("data", 6),
            7: Address("data", 7), 9: d[8], 10: d[9], 14: d[10], 12: d[11]}
    slots = {0x168: d[2], 0x178: Address("data", 0)}
    if head == 85:
        regs.update({30: d[0], 27: d[1], 13: d[4], 6: d[5], 2: d[6], 15: d[7]})
        slots[0x170] = d[3]
    else:
        regs.update({6: Address("data", 0), 15: S[7], 28: d[7], 27: d[3],
                     30: d[4], 25: d[5], 26: d[6]})
        slots.update({0x140: d[1], 0x148: d[0], 0x150: S[4], 0x158: S[5],
                      0x160: S[6], 0x170: S[3]})
    return regs, slots


def invariant(head, d, i):
    """Minimal live registers and stack. Dead locations start unreadable."""
    frame, = [frame for frame, heads in LAYOUTS.values() if head in heads]
    cpu = CPU([N]*8, S, ROW, i, frame)
    cpu.sp = cpu.floor = -frame
    for start, regs, bank in ((-160, reversed(SIMD), cpu.v), (-96, [28, 27, 26, 25, 24, 23, 22, 21,
                                                        20, 19, 29, 30], cpu.x)):
        for offset, reg in enumerate(regs):
            cpu.stack[start + offset*8] = bank[reg]
    cpu.v.clear()
    cpu.x = {0: cpu.x[0], 8: i, 19: N}
    if frame == 544:
        layout = payment_first if head in LAYOUTS[989][1] else valid_first
        regs, slots = layout(head, d)
        cpu.x.update(regs)
        cpu.stack.update({cpu.sp + offset: value for offset, value in slots.items()})
        return cpu
    for col, reg in enumerate((24, 20, 21, 22, 5)):
        cpu.x[reg] = Address("data", col)
    slots = {0x178: Address("data", 5), 0x170: Address("data", 6),
             0x188: Address("data", 7), 0x180: d[0]}
    cpu.x.update({23: d[2], 9: d[8], 10: d[9]})
    if head == 90:
        cpu.x.update({1: bv(3), 15: d[1], 30: d[3], 28: d[4], 6: d[5],
                      2: d[6], 12: d[7], 14: d[11]})
        slots[0x160] = d[10]
    else:
        cpu.x.update({1: bv(2 if head == 767 else 1), 15: S[7], 30: d[7],
                      27: d[3], 28: d[4], 25: d[5], 26: d[6], 14: d[10], 12: d[11]})
        slots[0x138] = d[1]
        if head == 767:
            cpu.x[13] = slots.pop(0x188)
        for j in range(4):
            slots[0x140 + 8*j] = S[3+j]
    cpu.stack.update({cpu.sp + offset: value for offset, value in slots.items()})
    return cpu


def same(x, y):
    if isinstance(x, Address) or isinstance(y, Address):
        return isinstance(x, Address) and isinstance(y, Address) and x == y
    return x == y


def at_head(cpu, head, t, i):
    expected = invariant(head, t, i)
    require(cpu.sp == expected.sp and not cpu.out, "published or released before loop cut")
    return [same(actual[j], value) for actual, wanted in
            [(cpu.x, expected.x), (cpu.stack, expected.stack)] for j, value in wanted.items()]


def returned(cpu, t, i, code):
    require(cpu.sp == 0 and cpu.stack == {0: Address("desc", 7)}, "caller stack changed")
    require(not cpu.out or set(cpu.out) == set(range(0, 96, 8)), "incomplete publication")
    saved = CPU(LENS, S, ROW, None, cpu.frame)
    props = [same(cpu.x[r], saved.x[r]) for r in SAVED]
    props += [low(cpu.v[r], 64) == saved.v[r] for r in SIMD]
    props += [same(cpu.x[0], i), low(cpu.x[1], 8) == low(code, 8)]
    props += [cpu.out.get(8*j, S[j]) == v for j, v in enumerate(t)]
    return props


def selector(cpu):
    """Require every adjacent comparison once before abstracting the result."""
    require(cpu.reads == set(range(257)), "sample read set")
    check_sum(cpu.read(8), cpu.kinds)
    # Generalize to an arbitrary count. The scalar proof must work for all
    # counts, even those that the actual input cannot produce.
    cpu.write(8, SAMPLE)


def paths(words, start, visited):
    frame, heads = LAYOUTS[len(words)]
    entry = CPU(LENS, S, ROW, None, frame) if start == 0 else invariant(start, D, I)
    entry.heads = heads
    pending = [(start, entry, set())]
    while pending:
        pc, cpu, trace = pending.pop()
        while True:
            require(0 <= pc < len(words) and pc not in trace, f"unexpected cycle or target {pc}")
            trace.add(pc)
            visited.add(pc)
            if pc == (749 if len(words) == 989 else 756):
                selector(cpu)
            try:
                jump = cpu.step(pc, words[pc])
            except (KeyError, TypeError, ValueError, AttributeError, z.Z3Exception) as exc:
                raise ValueError(f"word {pc} ({words[pc]:08x}): {exc}") from exc
            if jump is None:
                pc += 1
            else:
                test, target = jump
                if test is True:
                    pc = target
                else:
                    yes = cpu.fork()
                    yes.path.append(test)
                    if target in heads:
                        yield target, yes
                    else:
                        pending.append((target, yes, trace.copy()))
                    cpu.path.append(z.Not(test))
                    pc += 1
            if pc == -1 or pc in heads:
                yield pc, cpu
                break


def obligations(start, end, cpu):
    slow, regular, mixed = cpu.heads
    if not start:
        if end == -1:
            return [z.Or(z.Not(VALID), N == 0), *returned(cpu, S, ZERO, z.If(VALID, ZERO, bv(7)))]
        initial = S if end == slow else [*S[:3], *([ZERO]*4), *S[7:]]
        choose = {slow: z.Not(ROOM), regular: z.And(ROOM, z.Not(MIXED)), mixed: z.And(ROOM, MIXED)}
        return [VALID, N != 0, choose[end], *at_head(cpu, end, initial, ZERO)]
    checked = start == slow
    code, advanced = row_step(D, checked)
    if end != -1:
        require(start == end, "changed loop")
        return [code == 0, I + 1 != N, *at_head(cpu, end, advanced, I + 1)]
    accepted = low(cpu.x[1], 8) == 0
    last = z.If(accepted, N, I)
    result = [z.If(accepted, x, y) for x, y in zip(advanced, D)]
    out = result if checked else publish(result, last)
    return [z.Implies(accepted, I + 1 == N), *returned(cpu, out, last, code)]


class Counterexample(ValueError):
    """A satisfiable violation of a local equation, distinct from a resource limit."""


def check_path(label, cpu, claims, start, mixed, *, timeout_ms=60000):
    assumptions = [*cpu.path]
    if start:
        assumptions.append(z.ULT(I, N))
    bad = z.And(*assumptions, z.Not(z.And(*claims)))
    cases = [bad]
    if start == mixed:
        # Normalize the two inactive additions before bit-blasting the carries.
        # Include the complement, so the split assumes no validity condition.
        k, _, _, w, n, *_ = ROW
        cases = [
            z.substitute(bad, (k, bv(0, 8)), (n, ZERO)),
            z.substitute(bad, (k, bv(1, 8)), (w, ZERO)),
            z.And(bad, z.Not(z.Or(z.And(k == 0, n == 0), z.And(k == 1, w == 0)))),
        ]
    for case in cases:
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=timeout_ms)
        solver.add(case)
        verdict = solver.check()
        if verdict == z.sat:
            raise Counterexample(f"unproved {label}: {str(solver.model())[:500]}")
        if verdict != z.unsat:
            raise RuntimeError(f"inconclusive {label}: {solver.reason_unknown()}")
    return len(cases)


def prove(words, starts=None, *, log=None, timeout_ms=60000):
    require(type(timeout_ms) is int and 0 < timeout_ms < 2**31, "invalid solver timeout")
    frame, heads = LAYOUTS[len(words)]
    if starts is None:
        starts = (0, *heads)
    visited = set()
    reports = {}
    queries = 0
    for start in starts:
        ends = {}
        for number, (end, cpu) in enumerate(paths(words, start, visited)):
            label = f"{start}:{number} -> {end}"
            if log:
                log(label)
            require(cpu.floor >= -frame, "stack bound")
            claims = [*cpu.safety, *obligations(start, end, cpu)]
            queries += check_path(label, cpu, claims, start, heads[2], timeout_ms=timeout_ms)
            ends[str(end)] = ends.get(str(end), 0) + 1
        reports[str(start)] = ends
    if tuple(starts) == (0, *heads):
        require(visited == set(range(len(words))), "unreached instructions")
    return {"frame_bytes": frame, "instructions": len(visited), "paths": reports,
            "unsat": queries}


def verify_body(raw, **kwargs):
    count, remainder = divmod(len(raw), 4)
    require(not remainder and count in LAYOUTS, "unexpected batch size")
    report = prove(struct.unpack(f"<{count}I", raw), **kwargs)
    return dict(report, sha256=sha256(raw).hexdigest(), solver=z.get_version_string())


def controls(raw, *, timeout_ms=60000):
    """Alter the words after extraction. A hash failure cannot pass these tests."""
    words = struct.unpack(f"<{len(raw)//4}I", raw)
    _, (slow, regular, mixed) = LAYOUTS[len(words)]
    new = len(words) == 1008
    payment = len(words) == 989
    edits = [
        ("shape", 0, 8, 1),
        ("capacity", 0, 58 if new else 59, 1 << 10),
        ("sample threshold", 0, 756, 1 << 10),
        ("maintenance flags", slow, 99 if new else 104, 1 << 16),
        ("counter overflow", slow, 103 if new else 109, 1),
        ("high carry", slow, 111, 1 << 29),
        ("waiver as credit", regular, 799 if new else 783, (16 ^ 4 if new else 11 ^ 17) << 5),
        ("fee carry", mixed, 860 if new else 864, 1 << 12),
        ("cursor", mixed, 865 if new else 869, 1 << 10),
        ("publication carry", regular, 879, 0x11000000),
        ("refusal carry", regular, 920 if new else 973, 0x11000000),
        ("invalid kind", mixed, 934 if new else 916, 1 << 5),
        ("published limb", regular, 991 if new else 984, 1 << 10),
        ("SIMD restore", 0, 1002 if new else 995, 1 << 15),
    ]
    if payment:
        residual = words[842] == 0xcb0d008b  # SUB X11, X4, X13
        edits = [
            ("shape", 0, 8, 1),
            ("capacity", 0, 58, 1 << 10),
            ("sample threshold", 0, 749, 1 << 10),
            ("maintenance flags", slow, 95, 1 << 10),
            ("counter overflow", slow, 100, 1 << 10),
            ("high carry", slow, 108, 1 << 29),
            ("waiver as credit", regular, 777, (1 ^ 16) << 5),
            ("fee carry", mixed, 841 if residual else 842, 1 << 12),
            ("cursor", mixed, 847, 1 << 10),
            ("publication carry", regular, 861, 0x11000000),
            ("refusal carry", regular, 918, 0x11000000),
            ("invalid kind", mixed, 904, 1 << 5),
            ("published limb", regular, 974, 1 << 10),
            ("SIMD restore", 0, 983, 1 << 15),
        ]
        if residual:
            edits.append(("add paid to maintenance", mixed, 842, 1 << 30))
    rejected = {}
    for label, head, pc, mask in edits:
        mutant = list(words)
        mutant[pc] ^= mask
        try:
            prove(mutant, starts=[head], timeout_ms=timeout_ms)
        except Counterexample:
            rejected[label] = pc
            continue
        raise ValueError("accepted changed instruction: " + label)
    structural = {}
    for label, head, pc, mask, reason in [
        ("vector pair", 0, 174 if payment else 181 if new else 180, 1 << 16, "different vector count"),
        ("stack depth", 0, 34, 1 << 10, "stack pointer out of range"),
        ("return register", 0, len(words) - 1, 32, "unsupported instruction"),
        ("branch before entry", 0, len(words) - 1,
         words[-1] ^ (0x14000000 | (-len(words) & 0x3ffffff)), "branch before function"),
        ("output offset", regular, 974 if payment else 991 if new else 984, 1 << 15, "incomplete publication"),
    ]:
        mutant = list(words)
        mutant[pc] ^= mask
        try:
            prove(mutant, starts=[head], timeout_ms=timeout_ms)
        except ValueError as e:
            require(reason in str(e), f"unexpected failure for {label}: {e}")
            structural[label] = pc
            continue
        raise ValueError("accepted malformed instruction: " + label)
    return {"counterexamples": rejected, "structural": structural}
