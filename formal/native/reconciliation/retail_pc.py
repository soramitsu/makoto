"""Compress the observed retail PC offsets and load the linked code pages.

Proposals use the pinned path's regular vector loops. The irregular scalar
iterations come from observed branch destinations. Regenerate every packed
offset before accepting a proposal. Lean independently proves the address
coverage, segment durations, page bytes and the connection to fetches.
Reading an archive alone cannot establish that the machine ran.
"""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

if __package__:
    from . import vector_schedule as schedule
else:
    import vector_schedule as schedule

check, read = schedule.check, schedule.read_regular
BASE, PAGE = schedule.BASE, 4096
HERE = Path(__file__).resolve().parent
TRACE = "e45c62c5aa623a6dc734502082919ff19d0f523e3aa8950922a346ef53d03288"
STEPS = 20_069_979
PRINTS = {
    "RetailTrace": ("RetailTrace", "length covered durations total offsets segment listed pcs image"),
    "RetailTraceData": ("RetailTraceData", ""),
    "RetailFetch": ("RetailFetch", "inventory bounds timing words count lossless controls cut pcs image visits restricted"),
}


def span(fn, lo, hi):
    return ("span", fn+4*lo, hi-lo)


def join(*pieces):
    if len(pieces) == 1:
        return pieces[0]
    mid = len(pieces)//2
    return ("pair", join(*pieces[:mid]), join(*pieces[mid:]))


def expand(piece):
    """Exact little-endian wire format of pc.bin, relative to BASE."""
    tag, *args = piece
    if tag == "span":
        start, count = args
        return pack(f"<{count}I", *range(start, start+count*4, 4))
    if tag == "pair":
        return expand(args[0])+expand(args[1])
    if tag == "times":
        return expand(args[1])*args[0]
    check(tag == "choices", "bad trace piece")
    count, bits, a, b = args
    patterns = (expand(a), expand(b))
    return b"".join(patterns[(bits >> i) & 1] for i in range(count))


def batch(raw, size):
    fn, scalar = schedule.BATCH, schedule.SCALAR
    groups, n = divmod(size, schedule.GROUP)
    head = join(span(fn, 0, 47), span(fn, 63, 83))
    loop = join(span(fn, 83, 114), ("times", 32, span(fn, 114, 270)), span(fn, 270, 368))
    call = join(span(fn, 368, 412), span(scalar, 0, 69), span(scalar, 929, 956))
    before = join(head, ("times", groups, loop), call)
    advance = span(scalar, 1009, 1012)
    charge = join(span(scalar, 1012, 1038), advance)
    payment = join(span(scalar, 1012, 1025), span(scalar, 1038, 1059), advance)
    cursor, bits = len(expand(before)), 0
    # The first 13 instructions of each scalar receipt are shared.
    destinations = (scalar+4*1025, scalar+4*1038)
    lengths = (len(expand(charge)), len(expand(payment)))
    for i in range(n):
        check(cursor+14*4 <= len(raw), "missing scalar PC")
        target, = unpack_from("<I", raw, cursor+13*4)
        check(target in destinations, "unexpected scalar PC")
        kind = destinations.index(target)
        bits |= kind << i
        cursor += lengths[kind]
    after = join(span(scalar, 1243, 1273), span(scalar, 1507, 1523),
                 span(fn, 412, 414), span(fn, 415, 422), span(fn, 51, 63))
    return join(before, ("choices", n, bits, charge, payment), after)


def encode(piece, pcs):
    """Convert to absolute addresses, collecting the exact span inventory."""
    tag, *args = piece
    if tag == "span":
        offset, count = args
        pcs.update(range(offset, offset+4*count, 4))
        return f"(.span {hex(BASE+offset)} {count})"
    terms = (hex(a) if type(a) is int else encode(a, pcs) for a in args)
    return f"(.{tag} {' '.join(terms)})"


def data_source(image, pieces):
    pcs = set()
    statements = [encode(piece, pcs) for piece in pieces]
    check(len(pcs) == 971 and all(p % 4 == 0 and p+4 <= len(image) for p in pcs),
          "invalid span inventory")
    ranges = []
    for p in sorted(pcs):
        if ranges and ranges[-1][0]+4*ranges[-1][1] == BASE+p:
            ranges[-1][1] += 1
        else:
            ranges.append([BASE+p, 1])
    pages = {}
    check(BASE % PAGE == 0, "unaligned image base")
    for index in sorted({p//PAGE for p in pcs}):
        page = image[PAGE*index:PAGE*(index+1)]
        check(len(page) == PAGE, "incomplete code page")
        pages[BASE//PAGE+index] = page
    lines = ["import RetailTrace", "", "namespace NiuePay.RetailTraceData",
             "open RetailTrace", "set_option autoImplicit false", "",
             "def pages : Pages := fun p =>"]
    lines.extend(f"  if p = {hex(i)} then some {hex(int.from_bytes(data, 'little'))} else"
                 for i, data in pages.items())
    lines += ["  none", "", "def ranges : Ranges :=",
              "  ["+",\n   ".join(f"({hex(a)}, {n})" for a, n in ranges)+"]",
              "", "def pieces : List Piece :=", "  ["+",\n   ".join(statements)+"]",
              "", "end NiuePay.RetailTraceData"]
    return ("\n".join(lines)+"\n").encode(), pages, ranges


def proof_inputs(image, segments):
    """Use the full linked image and the directory containing 0/pc.bin through 32/pc.bin."""
    check(type(image) is bytes and sha256(image).hexdigest() in schedule.IMAGES,
          "wrong retail image")
    calls, _ = schedule.branches(image)
    check(len(calls) == 16, "wrong number of retail calls")
    pieces, hashes, sizes = [], [], []
    full = sha256()

    def record(build):
        i = len(pieces)
        raw = read(segments/str(i)/"pc.bin", 8_000_000, f"bad PC recording {i}")
        piece = build(raw)
        check(expand(piece) == raw, f"PC expansion mismatch at segment {i}")
        pieces.append(piece)
        hashes.append(sha256(raw).hexdigest())
        sizes.append(len(raw)//4)
        full.update(raw)

    thunk, closure, adapter = schedule.THUNK, schedule.CLOSURE, schedule.ADAPTER
    opening, start = span(thunk, 0, 7), 0
    for i, end in enumerate(calls):
        caller = join(opening, span(closure, start, end+1), span(adapter, 0, 2), span(adapter, 5, 72))
        record(lambda _, caller=caller: caller)
        size = min(schedule.WIDTH, schedule.ROWS-i*schedule.WIDTH)
        record(lambda raw, size=size: batch(raw, size))
        opening, start = span(adapter, 72, 77), end+1
    record(lambda _: join(opening, span(closure, start, 278), span(thunk, 7, 10)))
    check(sum(sizes) == STEPS and full.hexdigest() == TRACE, "wrong retail trace")
    source, pages, ranges = data_source(image, pieces)
    check(len(pages) == 5, "wrong retail page inventory")
    report = dict(image_sha256=sha256(image).hexdigest(), pc_sha256=full.hexdigest(),
                  steps=sum(sizes), durations=sizes, segments_sha256=hashes, ranges=ranges,
                  pages_sha256={hex(i*PAGE): sha256(data).hexdigest() for i, data in pages.items()},
                  data_sha256=sha256(source).hexdigest())
    sources = {name: source if name == "RetailTraceData" else (HERE/(name+".lean")).read_bytes()
               for name in PRINTS}
    return sources, report
