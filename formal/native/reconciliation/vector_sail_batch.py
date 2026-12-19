"""Finite grouped ARM64 executions through the maintainer's Sail bridge.

The caller supplies the two linked byte strings from vector_isa.regions.
Every run reinstalls code, the entire private frame and its caller argument,
all descriptors, all input columns and the opening ledger. Compare final
bytes and ABI values against vector_execution.reference. Red zones detect
changes visible at return, not transient stores or out-of-range reads.
"""
from collections import Counter
from hashlib import sha256
import struct

if __package__:
    from . import vector_execution as execution
else:
    import vector_execution as execution

check = execution.check
MASK = execution.MASK
SP, BOTTOM, END = execution.SP, execution.BOTTOM, execution.END
LEDGER, DESCS = execution.LEDGER, execution.DESCS
BUDGET = 50_000
GUARD = bytes(range(0xa0, 0xc0))
REQUIRED = {
    "empty": (0, 0), "group": (256, 0), "suffix": (257, 0),
    "overflow-after-group": (257, 5), "mixed-after-group": (294, 1),
    **{f"error-{status}": (0, status) for status in range(1, 8)},
}


def cases(extended):
    """Use the original corpus, trimming seven first-row failures for speed.

    Extended mode retains the complete original trials as well.
    """
    early = set()
    for i, (rows, opening, mismatch) in enumerate(execution.cases()):
        n = len(rows)
        label = {0: "empty", 256: "group", 257: "suffix"}.get(n)
        if mismatch != -1:
            label = None
            if mismatch == 7 and n == 255:
                yield "error-7", rows[:1], opening, mismatch
        elif n in (769, 1280):
            index, code, _ = execution.reference(rows, opening, [n]*8)
            if index == 0 and 1 <= code <= 6 and code not in early:
                early.add(code)
                yield f"error-{code}", rows[:1], opening, mismatch
            if n == 769 and index == 257 and code == 5 and opening[1]:
                label = "overflow-after-group"
            if n == 1280 and index == 294 and code == 1:
                # One accepted group, then exactly 1024 rows in the suffix.
                # The failed second group has enough transitions to choose
                # the mixed scalar loop, which must publish 38 more rows.
                kinds = [r[0] for r in rows[256:513]]
                check(sum(a != b for a, b in zip(kinds, kinds[1:])) >= 96, "missing mixed sample")
                label = "mixed-after-group"
        if label or extended:
            yield label or f"corpus-{i}", rows, opening, mismatch
        if not extended and label == "mixed-after-group":
            return


def execute(machine, bodies, label, rows, opening, mismatch, limit):
    n = len(rows)
    lengths = [n+int(mismatch == j) for j in range(8)]
    accepted, status, ledger = execution.reference(rows, opening, lengths)
    if label in REQUIRED:
        check((accepted, status) == REQUIRED[label], f"stale Sail fixture {label}")
    memory, expected = [], []

    def install(name, address, data, result=None):
        memory.append((address, data))
        expected.append((name, address, data if result is None else result))

    for name, (address, body) in bodies.items():
        install(name, address, body)
    caller = struct.pack("<Q", DESCS+112) + GUARD
    memory.append((BOTTOM-len(GUARD), GUARD + b"\xa5"*(SP-BOTTOM) + caller))
    expected.extend((("stack floor", BOTTOM-len(GUARD), GUARD), ("caller", SP, caller)))
    install("ledger", LEDGER-len(GUARD), GUARD + execution.serialize(opening) + GUARD,
            GUARD + ledger + GUARD)

    descriptors = []
    for j in range(8):
        size = 1 if j in (0, 7) else 8
        address = execution.Machine.end(j) - size*n
        column = [row[j] for row in rows]
        payload = bytes(column) if size == 1 else struct.pack(f"<{n}Q", *column)
        install(f"column {j}", address-len(GUARD), GUARD + payload + GUARD)
        descriptors.append(struct.pack("<QQ", address, lengths[j]))
    install("descriptors", DESCS-len(GUARD), GUARD + b"".join(descriptors) + GUARD)

    saved = {f"x{j}": MASK-j*173 for j in range(18, 30)}
    saved.update(sp=SP, x30=END)
    saved.update({f"q{j}": ((0x1234567800000000+j) << 64) | (MASK-j*317) for j in range(8, 16)})
    regs = dict(saved, x0=LEDGER, nzcv=0xa0000000)
    regs.update({f"x{j+1}": DESCS+16*j for j in range(7)})
    reads = [(at, len(data)) for _, at, data in expected]
    steps, final, returned = machine.run(bodies["batch"][0], END, limit, regs, memory, reads)
    check(final.keys() == execution.REG.keys(), f"{label} incomplete register file")
    check(all(type(v) is int and 0 <= v <= (execution.WIDE if k.startswith("q") else MASK)
              for k, v in final.items()) and final["nzcv"] & ~0xf0000000 == 0,
          f"{label} malformed register value")
    check(type(steps) is int and 0 < steps <= limit and final["pc"] == END,
          f"{label} missed return or step bound")
    check((final["x0"], final["x1"]) == (accepted, status), f"{label} count or status")
    for key, initial in saved.items():
        # The callee preserves only the low 64 bits of v8..v15.
        check((final[key] & MASK) == (initial & MASK), f"{label} changed {key}")
    check(len(returned) == len(expected), f"{label} missing memory results")
    for (name, _, wanted), got in zip(expected, returned, strict=True):
        check(len(got) == len(wanted), f"{label} truncated {name} bytes")
        if got != wanted:
            pos = next(i for i, value in enumerate(got) if value != wanted[i])
            raise ValueError(f"{label} different {name} byte {pos} got {got[pos]:#x}, "
                             f"expected {wanted[pos]:#x}")
    return dict(name=label, rows=n, accepted=accepted, status=status, steps=steps,
                ledger_sha256=sha256(ledger).hexdigest())


def audit(machine, bodies, *, extended=False):
    """Check a bounded subset by default, or the complete original corpus too."""
    check(set(bodies) == {"batch", "scalar"}, "missing grouped code")
    for name, size in (("batch", 422), ("scalar", 1527)):
        addr, body = bodies[name]
        check(addr % 4 == 0 and len(body) == 4*size, f"unexpected {name} extent")
    trials, total = [], 0
    for label, rows, opening, mismatch in cases(extended):
        limit = 10000 + 300*len(rows)
        if not extended:
            limit = min(limit, BUDGET-total)
        check(limit > 0, "Sail instruction budget exhausted")
        trial = execute(machine, bodies, label, rows, opening, mismatch, limit)
        trials.append(trial)
        total += trial["steps"]
    names = {r["name"] for r in trials}
    check(REQUIRED.keys() <= names and len(names) == len(trials), "missing or duplicate Sail trial")
    statuses = Counter(r["status"] for r in trials)
    check(set(statuses) == set(range(8)), "missing Sail result code")
    return dict(cases=len(trials), extended=extended, steps=total, frame=SP-BOTTOM,
                statuses=dict(statuses), trials=trials,
                hashes={key: sha256(body).hexdigest() for key, (_, body) in bodies.items()})
