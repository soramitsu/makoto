"""Finite one-instruction tests against a supplied Arm Sail machine.

Use the effect objects of the linked grouped-code checks. Each trial sets
every register and reloads the instruction and the data it can access. Test
the complete returned register file, PC, NZCV, code and data bytes. A final
memory snapshot can detect changed bytes, but cannot observe read ordering,
redundant stores or atomicity. Trials need not be reachable program states.
"""
from collections import Counter
from hashlib import sha256

import z3 as z

if __package__:
    from . import isa_crosscheck as cross, vector_isa
else:
    import isa_crosscheck as cross
    import vector_isa

check, const = cross.check, cross.const
BANK = tuple(cross.BANK)
DATA, PAGE = cross.DATA, cross.PAGE
LIMIT = 1 << 40


def _prepare(effect, index, trial):
    """Generate a concrete input and evaluate its independently lifted effect."""
    original, random_page = trial
    pc, op = effect.ins.address, effect.ins.mnemonic
    before = dict(original, pc=pc)
    if op == "ret":
        before["x30"] = cross.BASE+0x2000+4*index
    elif op == "blr":
        # The sole indirect call in the grouped trace is BLR X9.
        check(set(effect.inputs) == {"x9"}, "unexpected indirect target")
        before["x9"] = cross.BASE+0x3000+4*index
    if effect.base:
        before[effect.base] = DATA + 0x600
        if effect.index:
            before[effect.index] = (index*17) % 256

    page = bytearray(random_page) if effect.memory else None
    if op == "ldadd":
        # X9 is both the address register and the returned old value.
        # Exercise carry through every byte, including wraparound.
        before["x9"] = DATA+0x600
        if index == 0 or index >= 8:
            before["x10"] = 1
            page[0x600:0x608] = b"\xff"*8

    subst = [(v, const(before[k], v.size())) for k, v in effect.inputs.items()]

    def concrete(expr):
        result = z.simplify(z.substitute(expr, *subst) if subst else expr)
        check(z.is_bv_value(result), "unbound symbolic instruction input")
        return result.as_long()

    expected = bytearray(page) if page is not None else None
    loaded, stored = set(), set()
    for access in effect.memory:
        addr = concrete(access.address)
        start, end = addr-DATA, addr-DATA+access.size
        check(0 <= start < end <= PAGE and access.value.size() == 8*access.size,
              "invalid data address or width")
        if access.write:
            raw = concrete(access.value).to_bytes(access.size, "little")
            for j, b in enumerate(raw, start):
                check(j not in stored, "overlapping stores")
                stored.add(j)
                # Make every byte of a pure store observable. Keep the
                # original data untouched for a read-modify-write.
                if j not in loaded and page[j] == b:
                    page[j] ^= 255
            expected[start:end] = raw
        else:
            check(not stored, "unexpected read after store")
            loaded.update(range(start, end))
            word = int.from_bytes(page[start:end], "little")
            subst.append((access.value, const(word, access.value.size())))

    after = dict(before)
    after.update({k: concrete(expr) for k, expr in effect.changes.items()})
    check(set(before) == set(after) == cross.BANK.keys(), "unknown register")
    check(0 < pc < LIMIT-4 and 0 < after["pc"] < LIMIT and pc % 4 == after["pc"] % 4 == 0 and
          (pc+4 <= DATA or DATA+PAGE <= pc), "invalid instruction address")
    before.pop("pc")
    before["nzcv"] <<= 28
    after["nzcv"] <<= 28
    raw = bytes(effect.ins.bytes)
    check(len(raw) == 4, "wrong instruction width")
    memory, reads, answer = [(pc, raw)], [(pc, 4)], [raw]
    if page is not None:
        memory.append((DATA, bytes(page)))
        reads.append((DATA, PAGE))
        answer.append(bytes(expected))
    return before, after, memory, reads, answer, len(loaded), len(stored)


def _step(machine, effect, index, trial, label):
    pc = effect.ins.address
    before, after, memory, reads, answer, loads, stores = _prepare(effect, index, trial)
    where = f"{label} {effect.ins.mnemonic} at {pc:#x}, trial {index}"
    steps, final, snapshots = machine.run(pc, 0, 1, before, memory, reads)
    check(type(steps) is int and steps == 1, f"{where}: did not execute one instruction")
    check(final.keys() == after.keys(), f"{where}: incomplete register file")
    for key in BANK:
        got, expected = final[key], after[key]
        if type(got) is not int or got != expected:
            raise cross.Difference(f"{where}: {key} got {got!r}, expected {expected:#x}")
    check(len(snapshots) == len(answer), f"{where}: missing memory snapshot")
    for (base, n), actual, expected in zip(reads, snapshots, answer, strict=True):
        check(len(actual) == n, f"{where}: truncated memory snapshot")
        if actual != expected:
            first = next(j for j in range(n) if actual[j] != expected[j])
            raise cross.Difference(f"{where}: byte {base+first:#x} got {actual[first]:#x}, "
                                   f"expected {expected[first]:#x}")
    return final["pc"], loads, stores


def _run(machine, regions, extended):
    trials = list(cross.trials(cross.SEED))
    check(len(trials) == 16 and 0 < DATA < DATA+PAGE <= LIMIT, "unexpected trial set")
    results = {}
    addresses = set()
    for name, effects in regions.items():
        counts, digest = Counter(), sha256()
        for offset, effect in enumerate(effects):
            pc = effect.ins.address
            check(pc not in addresses, "duplicate instruction address")
            addresses.add(pc)
            digest.update(effect.ins.bytes)
            # The second half has independent random values in each lane.
            # One such trial per word avoids an all-zero default test.
            choices = range(16) if extended else (8+offset % 8,)
            edges = set()
            for i in choices:
                dst, loads, stores = _step(machine, effect, i, trials[i], f"{name}[{offset}]")
                edges.add(dst)
                counts.update(steps=1, read_bytes=loads, written_bytes=stores)
            if effect.conditional and extended:
                check(len(edges) == 2, f"{name}[{offset}]: missed conditional edge")
            counts.update(words=1, conditional_branches=int(effect.conditional),
                          both_outcomes=int(effect.conditional and len(edges) == 2),
                          memory_instructions=int(bool(effect.memory)))
        results[name] = dict(counts, sha256=digest.hexdigest())
    return dict(seed=cross.SEED, trials=16 if extended else 1, words=len(addresses),
                steps=sum(v["steps"] for v in results.values()),
                registers_per_step=len(BANK), regions=results)


def audit(machine, bodies, *, extended=False):
    """Use the batch and scalar body pairs returned by vector_isa.regions."""
    effects = vector_isa.decode(bodies)
    check({name: len(ops) for name, ops in effects.items()} == dict(batch=422, scalar=1527),
          "incomplete grouped code")
    return _run(machine, effects, extended)


def audit_caller(machine, data: bytes, *, extended=False):
    """Use the full grouped chain image to retain each relocated address."""
    if __package__:
        from . import vector_caller as caller, vector_caller_isa as linked
    else:
        import vector_caller as caller
        import vector_caller_isa as linked

    caller._canonical(data)
    return _run(machine, linked.decode(data), extended)

