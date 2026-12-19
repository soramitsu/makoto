#!/usr/bin/env python3
"""Optional concrete cross-check of six linked Darwin ARM64 batches.

Run from the repository root in a Python 3.12 virtual environment.

    python -m pip install unicorn==2.1.4
    python -OB formal/native/reconciliation/adaptive_emulator.py --evidence target/services-02 --mutations

Only the pinned record_batch bytes run inside Unicorn. The integer oracle
uses no symbolic decoder, Core interpreter or solver. These finite examples
exercise the ABI and execution paths independently of the proof checker.
They cannot establish equivalence for every input or measure performance.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import struct

import unicorn as uc
from unicorn import arm64_const as regs

if __package__:
    from .arm import linked, require
else:
    from arm import linked, require


# Relative chain directory, SHA-256 of the extracted instructions, frame size.
BUILDS = {
    "adaptive": ("niuepay-range-checks/faster-chain",
                 "11f2ab8bf5d8b3e06aee609b7ccefc01f9f9307f8c274ab1b715f56f5a94c8bc", 560),
    "valid-first": ("niuepay-valid-first/first/chain",
                    "c5933ac35ad5e54bf46adfb3937af27d4b5ddf22109d44f1760ce740cedd1644", 544),
    "payment-first": ("niuepay-payment-first/chain",
                      "7ad0eb7915a529374aa2e46547edee2d56fe479d8a5eeaac6c41d181a68e15ef", 544),
    "collected": ("niuepay-collected/chain",
                  "d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180", 544),
    "leading": ("niuepay-leading/chain",
                "9baf39932e17a3bc5dd23e142d7857de4ec81f5c544c26f7792f59b8c6a367e1", 544),
    "residual": ("niuepay-residual/chain",
                 "6ed1ba9ee33c19c0bc461e68286f27493caf2a75333586ff72831f9a99062c59", 544),
}
MAX = 2**64 - 1
ZERO = (0,)*12
SEED = 1925721
PC, RETURN, SP, LEDGER, DESCRIPTORS = 0x10000, 0x14000, 0x24000, 0x28000, 0x30000
COLUMNS = [0x100000 * j for j in range(1, 9)]
X = [getattr(regs, f"UC_ARM64_REG_X{i}") for i in range(31)]
Q = [getattr(regs, f"UC_ARM64_REG_Q{i}") for i in range(32)]


def oracle(opening, rows, lengths):
    """Spec.lean step with unbounded integer sums and atomic row updates."""
    if max(lengths) > 65535 or len(set(lengths)) != 1:
        return tuple(opening), 0, 7
    require(lengths[0] == len(rows), "wrong oracle input")
    totals = list(opening)
    for i, (kind, scheduled, credit, waived, count, assessed, fee, flags) in enumerate(rows):
        if scheduled != credit + waived:
            return tuple(totals), i, 1
        if kind == 0:
            if flags & 7 != 4 or count:
                return tuple(totals), i, 2
            counter, amounts = 0, {1: scheduled, 3: credit, 5: waived}
        elif kind == 1:
            if flags & 15 != 11 or waived or not count or assessed != count or fee != credit:
                return tuple(totals), i, 3
            counter, amounts = 7, {8: count, 10: credit}
        else:
            return tuple(totals), i, 6
        if totals[counter] == MAX:
            return tuple(totals), i, 4
        sums = {j: (totals[j] << 64) + totals[j+1] + n for j, n in amounts.items()}
        if max(sums.values()) >= 2**128:
            return tuple(totals), i, 5
        totals[counter] += 1
        for j, n in sums.items():
            totals[j:j+2] = divmod(n, 2**64)
    return tuple(totals), len(rows), 0


def pack(values):
    return struct.pack(f"<{len(values)}Q", *values)


class Batch:
    def __init__(self, raw, frame):
        self.rng = Random(SEED)
        self.cpu = cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
        cpu.mem_map(PC, 4096, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
        cpu.mem_write(PC, raw)
        cpu.mem_map(SP-4096, 4096, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        cpu.mem_map(SP, 4096, uc.UC_PROT_READ)
        cpu.mem_map(LEDGER, 4096, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        cpu.mem_map(DESCRIPTORS, 4096, uc.UC_PROT_READ)
        cpu.mem_write(SP, pack([DESCRIPTORS + 7*16]))
        for top in COLUMNS:
            cpu.mem_map(top - 65536*8, 65536*8, uc.UC_PROT_READ)

        writes = self.writes = []

        def check_store(machine, access, address, size, value, data):
            require(SP-frame <= address <= SP-size or LEDGER <= address <= LEDGER+96-size,
                    f"write outside frame or ledger at {address:#x}")

            if LEDGER <= address:
                writes.extend(range(address, address + size))

        cpu.hook_add(uc.UC_HOOK_MEM_WRITE, check_store)

    def check(self, opening, rows, lengths=None, *, resume=False, trace=False):
        cpu = self.cpu
        if lengths is None:
            lengths = [len(rows)]*8
        expected, count, code = oracle(opening, rows, lengths)
        if resume:
            require(cpu.mem_read(LEDGER, 96) == pack(opening), "lost previous ledger")
        else:
            cpu.mem_write(LEDGER, pack(opening))
        self.writes.clear()
        for j, length in enumerate(lengths):
            # The first byte past the column is unmapped, even for empty inputs.
            base = COLUMNS[j] - length*(1 if j in (0, 7) else 8)
            cpu.mem_write(DESCRIPTORS + j*16, pack([base, length]))
            if rows and length:
                column = [row[j] for row in rows]
                cpu.mem_write(base, bytes(column) if j in (0, 7) else pack(column))

        x = [LEDGER, *(DESCRIPTORS + 16*j for j in range(7)),
             *(self.rng.getrandbits(64) for _ in range(22)), RETURN]
        q = [self.rng.getrandbits(128) for _ in Q]
        for reg, value in zip(X + Q, x + q, strict=True):
            cpu.reg_write(reg, value)
        cpu.reg_write(regs.UC_ARM64_REG_SP, SP)
        cpu.emu_start(PC, RETURN, count=5000 + 100*len(rows))
        read = cpu.reg_read
        require(read(regs.UC_ARM64_REG_PC) == RETURN, "did not return within instruction bound")
        require(read(regs.UC_ARM64_REG_SP) == SP, "stack pointer changed")
        for j in range(18, 31):
            require(read(X[j]) == x[j], f"x{j} changed")
        for j in range(8, 16):
            require(read(Q[j]) & MAX == q[j] & MAX, f"d{j} changed")
        require(read(X[0]) == count, "wrong cursor")
        require(read(X[1]) & 255 == code, "wrong status")
        require(cpu.mem_read(LEDGER, 96) == pack(expected), "wrong totals")
        if trace:
            expected_writes = [] if code == 7 else list(range(LEDGER, LEDGER + 96))
            require(self.writes == expected_writes, "wrong ledger write trace")
        return code


def chains(batch):
    """Retain the previous machine's ledger bytes across four separate chains."""
    pay = (1, 10, 10, 0, 1, 1, 10, 11)
    fee = (0, 30, 20, 10, 0, 0, 0, 4)
    mismatch = (*pay[:6], 11, 11)
    mixed = [pay, fee] * 512
    # Exactly enough counter space for the first two calls. The final
    # 514 payments then enter the checked path and stop at index 512.
    counter = [*ZERO[:7], MAX - 1025, *ZERO[8:]]
    carry = [*ZERO[:10], MAX, MAX - 20]
    results = []
    for opening, chunks, stop in [
        (ZERO, [[], [fee], mixed, [pay], []], 0),
        (ZERO, [mixed, [pay, fee], [fee, mismatch, pay]], 3),
        (counter, [[pay], mixed, [pay] * 514], 4),
        (carry, [[pay], [fee, pay, pay]], 5),
    ]:
        totals, accepted = opening, 0
        for j, part in enumerate(chunks):
            code = batch.check(totals, part, resume=j > 0, trace=True)
            accepted += batch.cpu.reg_read(X[0])
            # The oracle runs independently. No oracle bytes are written
            # into the ledger between calls, including empty batches.
            totals = oracle(totals, part, [len(part)] * 8)[0]
            if code:
                break
        rows = [row for part in chunks for row in part]
        require(code == stop and (totals, accepted, code) == oracle(opening, rows, [len(rows)] * 8),
                "chain differs from unchunked rows")
        results.append({"accepted": accepted, "status": code})
    return results


def cases():
    rng = Random(SEED)

    def pick():
        return rng.choice((0, 1, MAX, MAX-1, rng.getrandbits(64)))

    def good(kind):
        c = pick()
        if kind:
            n = pick() or 1
            return (1, c, c, 0, n, n, c, 11 | (rng.randrange(16) << 4))
        w = rng.choice((0, MAX-c, rng.randint(0, MAX-c)))
        return (0, c+w, c, w, 0, pick(), pick(), 4 | (rng.randrange(32) << 3))

    yield ZERO, []
    yield ZERO, [], [65536]*8
    for j in range(8):
        lengths = [1]*8
        lengths[j] = 0
        yield ZERO, [good(0)], lengths
    for j in range(500):
        opening = [pick() if j % 2 else rng.getrandbits(64) for _ in range(12)]
        rows = [good(rng.randrange(2)) for _ in range(rng.randint(1, 6))]
        if j % 3:
            index, field = rng.randrange(len(rows)), rng.randrange(8)
            row = list(rows[index])
            row[field] = rng.randrange(256) if field in (0, 7) else pick()
            rows[index] = tuple(row)
        yield opening, rows

    # Exercise both selector thresholds and both sides of the capacity guard.
    invalid = [(0, 0, 1, MAX, 0, 0, 0, 4), (0, 0, 0, 0, 1, 0, 0, 4),
               (1, 0, 0, 0, 0, 0, 0, 11), (2, 0, 0, 0, 0, 0, 0, 0)]
    opening = [MAX-65535 if j in (0, 7, 8, 10) else MAX-131072 if j in (1, 3, 5)
               else MAX for j in range(12)]
    for length in (1023, 1024, 1025, 65535):
        for changes in (0, 95, 96, 256):
            rows = [good(min(j, changes) % 2) for j in range(length)]
            yield opening, rows
            if length == 1024:
                for index in (0, 256, 1023):
                    for bad in invalid:
                        edited = rows.copy()
                        edited[index] = bad
                        yield opening, edited
                        yield [opening[0], opening[1]+1, *opening[2:]], edited


def controls(raw, frame, *, trace=False):
    """Change extracted words after the identity check. Require a specific failure."""
    rejected = []
    payment = (ZERO, [(1, 2, 2, 0, 7, 7, 2, 11)])
    malformed = (ZERO, [], [65536]*8)
    edits = [
        (3, 0x528000e1, 0x52800001, malformed, "wrong status"),  # MOV W1, #0
        (-15, 0xa904b80a, 0xa904b81f, payment, "wrong totals"),  # STP XZR, X14, [X0, #72]
        (-2, 0xaa0803e0, 0xd2800000, payment, "wrong cursor"),  # MOV X0, #0
        (-2, 0xaa0803e0, 0xd2800013, payment, "x19 changed"),  # MOV X19, #0
        (-2, 0xaa0803e0, 0xf9003008, payment,  # STR X8, [X0, #96]
         f"write outside frame or ledger at {LEDGER+96:#x}"),
    ]
    if trace:
        # STR XZR,[X0] in place of MOV X9,X1 writes back the existing zero
        # on this early refusal. Only a write trace detects the change.
        edits.append((0, 0xaa0103e9, 0xf900001f, malformed, "wrong ledger write trace"))
    for pc, original, changed, inputs, reason in edits:
        Batch(raw, frame).check(*inputs, trace=trace)
        edited = bytearray(raw)
        require(struct.unpack_from("<I", edited, pc*4)[0] == original, "unexpected control site")
        struct.pack_into("<I", edited, pc*4, changed)
        try:
            Batch(bytes(edited), frame).check(*inputs, trace=trace)
        except ValueError as exc:
            require(str(exc) == reason, f"unexpected control failure: {exc}")
            rejected.append(reason)
            continue
        raise ValueError("accepted changed instruction for " + reason)
    return rejected


def audit(root, mutations):
    reports = {}
    for name, (directory, digest, frame) in BUILDS.items():
        raw = linked(root / directory / "measure")
        require(sha256(raw).hexdigest() == digest, f"different {name} instructions")
        batch = Batch(raw, frame)
        trace = name in ("residual", "leading", "collected")
        statuses = Counter()
        for number, inputs in enumerate(cases()):
            try:
                statuses[batch.check(*inputs, trace=trace)] += 1
            except (ValueError, uc.UcError) as exc:
                raise ValueError(f"{name} case {number}: {exc}") from exc
        require(set(statuses) == set(range(8)), "missing return code")
        reports[name] = {"cases": statuses.total(), "statuses": statuses, "body": digest}
        if trace:
            reports[name]["chains"] = chains(batch)
        if mutations:
            reports[name]["rejected"] = controls(raw, frame, trace=trace)
    return {"unicorn": uc.__version__, "seed": SEED, "builds": reports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(audit(args.evidence, args.mutations), indent=2, sort_keys=True))
