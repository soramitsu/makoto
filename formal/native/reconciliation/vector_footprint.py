"""Compare the replayed Sail byte footprint with a separate Unicorn run.

PC comparisons use the independent branch schedule. For data accesses we
compare per-object byte counts and the read/write mask of every byte.
Neither comparison states a timing or concurrent memory property.
"""
from collections import Counter
from hashlib import sha256
from struct import unpack_from

if __package__:
    from . import vector_segments as seg
else:
    import vector_segments as seg

check, ce, uc = seg.check, seg.ce, seg.uc
OBJECTS = ("stack", "result", "capture", "header", "image",
           "kind", "scheduled", "collected", "waived", "payments",
           "assessed_count", "assessed_fee", "flags")
MASKS = (None, bytes(i | 1 for i in range(256)), bytes(i | 2 for i in range(256)))


class Observer:
    def __init__(self):
        self.records = []

    def begin(self, i, spans):
        check(i == len(self.records), "wrong segment order")
        self.bounds = [(p, p+len(b)) for p, b in spans]
        self.counts = [[0, 0] for _ in spans]
        self.maps = [bytearray(len(b)) for _, b in spans]
        self.index = i
        self.fault = None

    def access(self, cpu, kind, address, size, value, user):
        # The eight independent columns end at successive 16 MiB boundaries.
        if address < seg.STACK:
            j = 5 + (address - (ce.TOPS[0] - (1 << 24))) // (1 << 24)
        elif address < ce.CAPTURE:
            j = 0
        elif address < ce.HEADER:
            j = 2
        elif address < ce.RESULT-ce.PAGE:
            j = 3
        else:
            j = 1
        write = kind == uc.UC_MEM_WRITE
        if not (0 <= j < len(self.maps) and self.bounds[j][0] <= address and
                address+size <= self.bounds[j][1] and size > 0 and
                (not write or j == 0 or (j == 1 and self.index == 32))):
            self.fault = (kind, address, size)
            cpu.emu_stop()
            return
        self.counts[j][write] += size
        lo = address-self.bounds[j][0]
        region = self.maps[j]
        if j >= 5:
            region[lo:lo+size] = b"\x01"*size
        else:
            region[lo:lo+size] = region[lo:lo+size].translate(MASKS[1+write])

    def end(self):
        check(self.fault is None, f"out-of-frame Unicorn access {self.fault}")
        self.records.append((self.counts, [bytes(b) for b in self.maps]))


def contract(i, expected, kinds):
    """Predict permitted data bytes from the ABI, group width and receipt kinds.

    A complete group reads both assessment fields for every row. Only
    payment rows of a scalar suffix consult those fields. All other input
    column bytes must be read once. Neither engine supplies this rule.
    """
    counts, masks = expected
    check(0 <= i <= 32 and len(counts) == len(masks) == (13 if i % 2 else 5),
          "wrong footprint shape")
    stack, result, capture, header = masks[:4]
    bottom = 0 if i % 2 else 1088
    top = 1344 if i % 2 else 1456
    check(len(stack) == ce.PAGE and not any(stack[:bottom]) and not any(stack[top:]),
          "access outside active stack")
    check(result == (b"\x02" if i == 32 else b"\0")*96 and
          tuple(counts[1]) == (0, 96 if i == 32 else 0), "wrong result access")
    check(capture == (b"\x01" if i == 0 else b"\0")*8 and
          tuple(counts[2]) == (8 if i == 0 else 0, 0), "wrong capture access")
    entry = i % 2 == 0 and i < 32
    check(header == ((bytes(8)+b"\x01"*16)*8 if entry else bytes(192)) and
          tuple(counts[3]) == (128 if entry else 0, 0), "wrong descriptor access")
    if not i % 2:
        return
    lo, hi = ce.RANGES[i//2]
    n = hi-lo
    tail = kinds[hi-n%256:hi]
    check(len(tail) == n%256 and all(k in (0, 1) for k in tail), "wrong receipt suffix")
    assessed = b"\x01"*((n-len(tail))*8) + b"".join(bytes([k])*8 for k in tail)
    for j, stride in enumerate(ce.STRIDE, start=5):
        desired = assessed if j in (10, 11) else b"\x01"*(stride*n)
        check(masks[j] == desired and tuple(counts[j]) == (desired.count(1), 0),
              f"wrong {OBJECTS[j]} read set")


def transfers(i, image, pc_bytes):
    """Count the model's single memory operations for the pinned success path.

    The configured identity map reads one eight-byte descriptor for each
    fetch and each MemSingle. The encodings below are only the ones reached
    on this path. The base alignment assumptions come from the ABI and
    descriptor checks. These counts are not hardware cache events.
    """
    check(len(pc_bytes) % 4 == 0, "incomplete PC offset")
    fetch = bytearray(len(image))
    walks = len(pc_bytes)//4
    data = [0, 0]
    for offset, visits in Counter(memoryview(pc_bytes).cast("I")).items():
        check(offset % 4 == 0 and offset+4 <= len(image), "wrong instruction offset")
        fetch[offset:offset+4] = bytes([1])*4
        word, = unpack_from("<I", image, offset)
        if word & 0x0a000000 != 0x08000000:
            continue
        op = word >> 22
        base = (word >> 5) & 31
        cost = visits
        if op in (0x2a4, 0x2a5):  # STP, LDP X
            check(base in (0, 19, 27, 29, 31), "unaccounted pair base")
            # All bases are 16-byte aligned. With LSE2 an aligned pair
            # fits one 16-byte quantity. An odd imm7 crosses the boundary.
            width = 16
            cost *= 1+((word >> 15) & 1)
        elif op in (0x1b3, 0x1b4, 0x1b5, 0x1b6, 0x2b4, 0x2b5):
            # AdvSIMD transfers a Q as two eight-byte halves.
            width = 32 if op >= 0x200 else 16
            cost *= width//8
        elif op == 0x3f1:  # D loads from the kind and flags columns
            check(i % 2 and visits % 2 == 0, "unexpected vector byte loads")
            width = 8
            # Each group covers 32 successive eight-byte loads in each
            # column. Unless eight-byte aligned, half straddle a 16-byte
            # boundary and the pinned model reads those byte by byte.
            if ce.RANGES[i//2][0] % 8:
                cost += 7*(visits//2)
        elif op in (0xe0, 0xe1):
            width = 1
        else:
            check(op in (0x3e0, 0x3e1, 0x3e4, 0x3e5), "unexpected memory operation")
            width = 8
        data[1-(op & 1)] += width*visits
        walks += cost
    return bytes(fetch), data, 8*walks


def compare(raw, expected, pc_bytes, *, index, image):
    counts, masks = expected
    check(len(counts) == len(masks) in (5, 13) and len(raw) == 224+sum(map(len, masks)),
          "memory footprint length")
    fields = unpack_from("<28Q", raw)
    fetched, data, translations = transfers(index, image, pc_bytes)
    check(not any(fields[2*len(counts):26]) and fields[26:] == (translations, 0),
          "translation or unused spans")
    check(data == [sum(c) for c in zip(*counts, strict=True)], "wrong memory transfer volume")
    pos, objects = 224, {}
    for j, (count, want) in enumerate(zip(counts, masks, strict=True)):
        name = OBJECTS[j]
        actual = raw[pos:pos+len(want)]
        pos += len(want)
        reads, writes = count
        if name == "image":
            check(not (reads or writes or any(want)), "unexpected image data")
            want = fetched
            reads = len(pc_bytes)
        check((reads, writes) == fields[j*2:j*2+2], f"wrong {name} byte count")
        check(actual == want, f"wrong {name} byte footprint")
        objects[name] = dict(reads=reads, writes=writes, read_extent=want.count(1)+want.count(3),
                             written_extent=want.count(2)+want.count(3),
                             sha256=sha256(want).hexdigest())
    return dict(objects=objects, page_table_reads=fields[26],
                sha256=sha256(raw).hexdigest())
