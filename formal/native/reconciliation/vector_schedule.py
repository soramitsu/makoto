#!/usr/bin/env python3
"""Predict the linked retail PC sequence from the seeded input and success cuts.

No execution engine or saved trace is consulted. Offsets count bytes from
the relocated Mach-O base. Include the PC before each instruction and stop
before the next segment's first instruction. The checked branch sites are
relative to the measured functions, using zero-based instruction numbers.

Trust the exact binary identity, text mapping, source of the fixture and
the success/return contracts of the grouped and scalar checks. This check
reconstructs control flow; it does not repeat the ARM data-flow proofs.
"""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
import json
from pathlib import Path
from struct import pack, unpack_from
import sys

if __package__:
    from .path_evidence import check, read_regular
else:
    from path_evidence import check, read_regular

# Two builds of the chain. The executable regions have the same addresses.
IMAGES = (
    "a53af1f7dcca9294ccf170d4cde4f04846d297b90104b02cc95ebbcde16d3a4f",
    "217c1092f895f54c8d8ff79fd05fb857100483fa3fef1d2b1d623051bcd3a0e7",
)
BASE, RETURN = 0x100174000, 0x340000000
THUNK, CLOSURE, ADAPTER = 0x3628, 0x3080, 0x1098c
BATCH, SCALAR = 0x449d0, 0x4527c
RESUME = ADAPTER+72*4
ROWS, WIDTH, GROUP, LANES = 1_000_000, 65535, 256, 8
SEED, MASK = 0x0123456789abcdef, 2**64-1
EXPECTED = (199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050)
COLUMNS = (
    "d6e6df7677ed29477168bc6800ac8a4e9540cfea50fead564d0691ff18437c41",
    "8710b003a3630234923d74b49b283ff073034dce33ea6890503a8dc65db213d8",
    "b3956c62e0fbe507641a787c9b29ec1fe6672e0ac87b717df0e9f2ea6351bf1e",
    "35d45c80b14975e21b3877598c5d6d2e296560af5d35324a0e64564e3f996e5a",
    "4b4cff7540284eff29c4913366edda39a8d980958806aede17263e5aa97c3f3e",
    "4b4cff7540284eff29c4913366edda39a8d980958806aede17263e5aa97c3f3e",
    "e4cf3f571f9676d161055b5102e61d33b09ade25d76a96fb52417a7f0f8a56ff",
    "a5b2829dabdcbe8098118de6e7d84d8e2594b95ee731ade840b0737f54c1c065",
)


def columns_for_seed():
    """Generate only the eight Rust input columns, in canonical byte order."""
    state = SEED

    def draw():
        nonlocal state
        state ^= state >> 12
        state ^= (state << 25) & MASK
        state ^= state >> 27
        return state*0x2545f4914f6cdd1d & MASK

    kinds, flags = bytearray(), bytearray()
    amounts = [array("Q") for _ in range(5)]
    s, c, w, count, fees = amounts
    for _ in range(ROWS):
        payment = draw() % 5 != 0
        if payment:
            n = draw() % 3 + 1
            due = paid = n*10 if draw() % 3 else 0
        else:
            n = 0
            due = (100, 200, 300, 500, 1000)[draw() % 5]
            paid = due if draw() % 10 else draw() % due
        kinds.append(payment)
        flags.append(11 if payment else 4)
        s.append(due)
        c.append(paid)
        w.append(due-paid)
        count.append(n)
        fees.append(paid if payment else 0)
    if sys.byteorder != "little":
        for words in amounts:
            words.byteswap()
    counts = count.tobytes()
    return (bytes(kinds), s.tobytes(), c.tobytes(), w.tobytes(), counts,
            counts, fees.tobytes(), bytes(flags))


def ledger(totals):
    m, s, c, w, p, n, f = totals
    return pack("<12Q", m, 0, s, 0, c, 0, w, p, 0, n, 0, f).hex()


def prefixes(columns, ranges):
    """Check all validity predicates and bound every partial ledger.

    The seven counters only grow and each row contributes at most 1000 to
    any one. Thus all group guards pass and high words remain zero. The
    counters have enough room for each scalar tail, which is below the
    1024-row sampling threshold. No second fallback path is possible.
    """
    check(len(columns) == 8 and all(type(col) is bytes for col in columns) and
          tuple(sha256(col).hexdigest() for col in columns) == COLUMNS, "different retail input")
    check(sys.byteorder == "little", "little-endian validation host required")
    k, s, c, w, n, ac, af, flags = (memoryview(col).cast(fmt)
                                    for col, fmt in zip(columns, "BQQQQQQB", strict=True))
    check(all(len(col) == ROWS for col in (k, s, c, w, n, ac, af, flags)), "wrong column length")
    m = due = collected = waived = p = count = fees = 0
    result = [ledger([0]*7)]
    for lo, hi in ranges:
        for i in range(lo, hi):
            if s[i] != c[i]+w[i] or s[i] > 1000:
                raise ValueError("invalid retail amount")
            if k[i] == 1:
                if flags[i] != 11 or not 1 <= n[i] <= 3 or w[i] or ac[i] != n[i] or af[i] != c[i]:
                    raise ValueError("invalid retail payment")
                p += 1
                count += n[i]
                fees += c[i]
            else:
                if k[i] or n[i] or flags[i] != 4:
                    raise ValueError("invalid retail maintenance")
                m += 1
                due += s[i]
                collected += c[i]
                waived += w[i]
        totals = m, due, collected, waived, p, count, fees
        check(m+p == hi and max(totals) <= hi*1000 < MASK-WIDTH, "insufficient headroom")
        result.append(ledger(totals))
    check(totals == EXPECTED, "different retail totals")
    return result


def relative(pc, dest, bits):
    delta = (dest-pc)//4
    check(4*delta == dest-pc and -(1 << (bits-1)) <= delta < (1 << (bits-1)), "branch range")
    return delta % (1 << bits)


def branches(data):
    """Check every branch in the success regions, including untaken targets."""
    # A64 condition codes EQ, NE, HS, LO, HI and LS.
    eq, ne, hs, lo, hi, ls = 0, 1, 2, 3, 8, 9
    expected = {}

    def guard(fn, site, target, cond):
        pc = fn+4*site
        opcode = 0x54000000 | cond if cond < 16 else cond
        width = 14 if opcode >> 24 == 0x37 else 19
        expected[pc] = opcode | (relative(pc, fn+4*target, width) << 5)

    def jump(fn, site, dest, *, call=False):
        pc = fn+4*site
        expected[pc] = (0x94000000 if call else 0x14000000) | relative(pc, dest, 26)

    for fn, i in ((THUNK, 9), (CLOSURE, 277), (ADAPTER, 76), (BATCH, 62), (SCALAR, 1522)):
        expected[fn+4*i] = 0xd65f03c0  # RET X30
    jump(THUNK, 6, CLOSURE, call=True)
    # Every call on the unrolled path checks both the accepted count and
    # status. All failure edges go to the private assertion handler.
    calls = (19, 33, 47, 62, 77, 93, 109, 124, 139, 155, 171, 187, 203, 219, 235, 251)
    for i, j in enumerate(calls):
        jump(CLOSURE, j, ADAPTER, call=True)
        first = j+(6 if i < 2 else 7)
        guard(CLOSURE, first, 278, ne)
        guard(CLOSURE, first+2, 278, ne)
    guard(ADAPTER, 1, 5, hs)
    guard(ADAPTER, 9, 75, 0xb500000a)  # CBNZ X10
    guard(ADAPTER, 12, 75, hi)
    for i in range(15, 34, 3):
        guard(ADAPTER, i, 2, ne)
    jump(ADAPTER, 71, BATCH, call=True)

    guard(BATCH, 15, 49, 0xb5000008)  # CBNZ X8
    for i in (18, 21, 24, 27, 30, 33, 37):
        guard(BATCH, i, 49, ne)
    guard(BATCH, 46, 63, hs)
    guard(BATCH, 96, 271, hs)
    guard(BATCH, 269, 114, lo)
    for i, cond in ((277, ne), (283, hs), (286, hs), (305, lo), (311, 0x37000011),
                    (318, 0x37000011), (331, lo), (355, lo)):
        guard(BATCH, i, 368, cond)
    guard(BATCH, 367, 83, ls)
    guard(BATCH, 383, 414, ls)
    jump(BATCH, 411, SCALAR, call=True)
    jump(BATCH, 413, BATCH+415*4)
    jump(BATCH, 421, BATCH+51*4)

    guard(SCALAR, 28, 69, ne)
    for i in (51, 53, 55, 57, 59, 61, 63):
        guard(SCALAR, i, 72, hs if i in (53, 55, 57) else hi)
    guard(SCALAR, 66, 348, hs)
    jump(SCALAR, 68, SCALAR+929*4)
    for i in (935, 937, 939, 941, 943, 946):
        guard(SCALAR, i, 1059, hi)
    for i, dst, cond in ((949, 1239, 0xb4000016), (955, 1012, 0x3700000f),
                         (1011, 1243, eq), (1024, 1038, eq), (1025, 1381, 0x35000008),
                         (1032, 1393, ne), (1039, 1429, ne), (1050, 1438, ne)):
        guard(SCALAR, i, dst, cond)
    for i in (1037, 1058):
        jump(SCALAR, i, SCALAR+1009*4)
    jump(SCALAR, 1272, SCALAR+1507*4)

    covered = set()
    regions = ((THUNK, [(0, 10)]), (CLOSURE, [(0, 278)]),
               (ADAPTER, [(0, 2), (5, 77)]),
               (BATCH, [(0, 47), (51, 414), (415, 422)]),
               (SCALAR, [(0, 69), (929, 956), (1009, 1059), (1243, 1273), (1507, 1523)]))
    for fn, intervals in regions:
        for first, end in intervals:
            for pc in range(fn+4*first, fn+4*end, 4):
                word, = unpack_from("<I", data, pc)
                # Major encoding group 101x covers branch, exception and
                # system instructions. None may be silently skipped here.
                if word & 0x1c000000 == 0x14000000 or pc in expected:
                    check(expected.get(pc) == word, f"wrong control word at {pc:#x}")
                    covered.add(pc)
    check(covered == expected.keys(), "control layout incomplete")
    return calls, len(covered)


def pcs(fn, first, stop):
    return pack(f"<{stop-first}I", *range(fn+first*4, fn+stop*4, 4))


def batch_trace(n, kinds):
    """Return the packed PC offsets of one valid batch including _mk_fn7."""
    groups, length = divmod(n, GROUP)
    check(1 <= groups and n <= WIDTH and 0 < length == len(kinds), "unexpected group layout")
    check(all(k in (0, 1) for k in kinds), "unknown kind")
    intro = pcs(BATCH, 0, 47)+pcs(BATCH, 63, 83)
    group = (pcs(BATCH, 83, 114) + pcs(BATCH, 114, 270)*(GROUP//LANES)
             + pcs(BATCH, 270, 368))
    call = pcs(BATCH, 368, 412)+pcs(SCALAR, 0, 69)+pcs(SCALAR, 929, 956)
    head = pcs(SCALAR, 1012, 1025)
    row = (head+pcs(SCALAR, 1025, 1038), head+pcs(SCALAR, 1038, 1059))
    advance = pcs(SCALAR, 1009, 1012)
    scalar = b"".join(row[k]+advance for k in kinds)
    publish = (pcs(SCALAR, 1243, 1273)+pcs(SCALAR, 1507, 1523)+pcs(BATCH, 412, 414)
               + pcs(BATCH, 415, 422)+pcs(BATCH, 51, 63))
    return b"".join((intro, group*groups, call, scalar, publish))


def audit(data, *, columns=None, observe=None):
    check(type(data) is bytes and len(data) >= SCALAR+1527*4, "truncated chain")
    digest = sha256(data).hexdigest()
    check(digest in IMAGES, "different measured chain")
    calls, control_sites = branches(data)
    ranges = [(i, min(ROWS, i+WIDTH)) for i in range(0, ROWS, WIDTH)]
    check(len(calls) == len(ranges) == 16, "wrong partition")
    if columns is None:
        columns = columns_for_seed()
    ledgers = prefixes(columns, ranges)
    rows = []
    entire = sha256()

    def emit(name, trace, stop, **extra):
        start = BASE+unpack_from("<I", trace)[0]
        check(start == (rows[-1]["stop"] if rows else BASE+THUNK), "broken trace seam")
        if observe is not None:
            observe(len(rows), trace)
        entire.update(trace)
        rows.append(dict(name=name, start=start, stop=stop, steps=len(trace)//4,
                         sha256=sha256(trace).hexdigest(), **extra))

    phase = pcs(THUNK, 0, 7)
    pos = 0
    for i, ((lo, hi), call) in enumerate(zip(ranges, calls, strict=True)):
        phase += pcs(CLOSURE, pos, call+1)+pcs(ADAPTER, 0, 2)+pcs(ADAPTER, 5, 72)
        emit("caller", phase, BASE+BATCH)
        size = hi-lo
        groups, tail = divmod(size, GROUP)
        ks = columns[0][hi-tail:hi]
        emit("batch", batch_trace(size, ks), BASE+RESUME, lo=lo, hi=hi,
             groups=groups, suffix=tail, suffix_payments=sum(ks))
        phase, pos = pcs(ADAPTER, 72, 77), call+1
    emit("caller", phase+pcs(CLOSURE, pos, 278)+pcs(THUNK, 7, 10), RETURN)
    return dict(image_sha256=digest, base=BASE, seed=hex(SEED), rows=ROWS,
                control_sites=control_sites, columns=list(COLUMNS), prefixes=ledgers,
                steps=sum(r["steps"] for r in rows), sha256=entire.hexdigest(), segments=rows)


# The compressed execution check is separate from audit(), which predicts
# the full trace from the seeded rows without reading any observations.
TRACE = "e45c62c5aa623a6dc734502082919ff19d0f523e3aa8950922a346ef53d03288"
TRACE_STEPS = 20_069_979
TRACE_PRINTS = {
    "RetailTrace": ("RetailTrace", "length covered durations total offsets segment listed pcs image"),
    "RetailTraceData": ("RetailTraceData", ""),
    "RetailFetch": ("RetailFetch", "inventory bounds timing words count lossless controls cut pcs image visits restricted"),
}


def trace_inputs(image, segments):
    """Validate every recorded offset and project the five linked pages to Lean."""
    check(type(image) is bytes and sha256(image).hexdigest() in IMAGES, "wrong retail image")
    calls, _ = branches(image)
    check(len(calls) == 16, "wrong number of retail calls")
    records = [read_regular(segments/str(i)/"pc.bin", 8_000_000, f"bad PC recording {i}")
               for i in range(33)]
    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(here.parent))
    try:
        from core_binding import run_checker
    finally:
        sys.path.pop(0)
    raw = run_checker("reconciliation/retail_trace", ["source"], [image, bytes(calls), *records])
    meta, source = raw.split(b"\n", 1)
    inventory = json.loads(meta)
    sizes = [len(record)//4 for record in records]
    full = sha256()
    for record in records:
        full.update(record)
    check(sum(sizes) == TRACE_STEPS and full.hexdigest() == TRACE, "wrong retail trace")
    pages = {hex(addr): sha256(image[addr-BASE:addr-BASE+4096]).hexdigest()
             for addr in inventory["pages"]}
    check(len(pages) == 5, "wrong retail page inventory")
    report = dict(image_sha256=sha256(image).hexdigest(), pc_sha256=full.hexdigest(),
                  steps=sum(sizes), durations=sizes, segments_sha256=[sha256(r).hexdigest() for r in records],
                  ranges=inventory["ranges"], pages_sha256=pages, data_sha256=sha256(source).hexdigest())
    sources = {name: source if name == "RetailTraceData" else (here/(name+".lean")).read_bytes()
               for name in TRACE_PRINTS}
    return sources, report


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    args = parser.parse_args()
    image = read_regular(args.image, 1 << 20, "invalid chain image")
    print(json.dumps(audit(image), indent=2, sort_keys=True))
