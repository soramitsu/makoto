"""Run complete linked grouped batches in a private AArch64 emulator.

Load the two functions only, with fresh ABI values and guard pages after
each input. Exercise the real BL/RET and all seven error codes. Compare
all output bytes with a direct, arbitrary-precision scalar specification.
The trials are deterministic tests. The symbolic checks are separate.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import struct
from pathlib import Path

import unicorn as uc

if __package__:
    from . import vector_isa as isa
else:
    import vector_isa as isa

check = isa.check
REG = isa.cross.BANK
MASK = 2**64-1
WIDE = 2**128-1
PAGE = 4096
BOTTOM = 0x200000000
SP = BOTTOM+1088
LEDGER = BOTTOM+3*PAGE-96
DESCS = BOTTOM+5*PAGE-128
END = BOTTOM+6*PAGE
EMPTY = (0,)*7


def serialize(t):
    words = []
    for i, x in enumerate(t):
        if i not in (0, 4):
            words.append(x >> 64)
        words.append(x & MASK)
    return struct.pack("<12Q", *words)


def reference(rows, start, lengths):
    if len(rows) > 65535 or any(n != len(rows) for n in lengths):
        return 0, 7, serialize(start)
    t = start
    for i, (k, s, c, w, n, ac, af, f) in enumerate(rows):
        if c+w != s:
            return i, 1, serialize(t)
        if k == 0:
            if n or f & 7 != 4:
                return i, 2, serialize(t)
            delta = (1, s, c, w, 0, 0, 0)
        elif k == 1:
            if not n or w or ac != n or af != c or f & 15 != 11:
                return i, 3, serialize(t)
            delta = (0, 0, 0, 0, 1, n, c)
        else:
            return i, 6, serialize(t)
        new = tuple(x+y for x, y in zip(t, delta, strict=True))
        if max(new[0], new[4]) > MASK:
            return i, 4, serialize(t)
        if max(new) > WIDE:
            return i, 5, serialize(t)
        t = new
    return len(rows), 0, serialize(t)


class Machine:
    def __init__(self, bodies):
        cpu = self.cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
        self.base = bodies["batch"][0]
        cpu.mem_map(isa.cross.BASE, 0x50000, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
        for address, body in bodies.values():
            cpu.mem_write(address, body)
        for address in (BOTTOM, LEDGER+96-PAGE):
            cpu.mem_map(address, PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        cpu.mem_map(DESCS+128-PAGE, PAGE, uc.UC_PROT_READ)
        for i in range(8):
            cpu.mem_map(self.end(i)-0x80000, 0x80000, uc.UC_PROT_READ)
        self.before = {f"x{i}": MASK-i*173 for i in range(18, 30)}
        self.before.update({f"q{i}": MASK-i*317 for i in range(8, 16)})
        self.before["sp"] = SP

    @staticmethod
    def end(i):
        return 0x300000000 + 0x100000*i

    def run(self, rows, start=EMPTY, mismatch=-1):
        cpu = self.cpu
        count = len(rows)
        lengths = [count+int(i == mismatch) for i in range(8)]
        initial = bytes([0xa5])*PAGE
        cpu.mem_write(BOTTOM, initial)
        cpu.mem_write(SP, struct.pack("<Q", DESCS+112))
        cpu.mem_write(LEDGER+96-PAGE, initial[:-96]+serialize(start))
        for i in range(8):
            size = 1 if i in (0, 7) else 8
            ptr = self.end(i)-count*size
            if count:
                column = [r[i] for r in rows]
                cpu.mem_write(ptr, bytes(column) if size == 1 else struct.pack(f"<{count}Q", *column))
            cpu.mem_write(DESCS+16*i, struct.pack("<QQ", ptr, lengths[i]))
        args = {f"x{i+1}": DESCS+16*i for i in range(7)}
        initial_regs = dict(self.before, x0=LEDGER, x30=END, **args)
        cpu.reg_write_batch([(REG[k], v) for k, v in initial_regs.items()])
        cpu.emu_start(self.base, END, count=10000+300*count)
        check(cpu.reg_read(REG["pc"]) == END, "did not reach caller")
        for name, value in self.before.items():
            check(cpu.reg_read(REG[name]) & MASK == value, "changed "+name)
        check(cpu.mem_read(SP, PAGE-1088) == struct.pack("<Q", DESCS+112)+initial[1096:],
              "overwrote caller")
        check(cpu.mem_read(LEDGER+96-PAGE, PAGE-96) == initial[:-96], "early ledger write")
        actual = (cpu.reg_read(REG["x0"]), cpu.reg_read(REG["x1"]), bytes(cpu.mem_read(LEDGER, 96)))
        expected = reference(rows, start, lengths)
        check(actual == expected, f"different published result at length {count}, expected "
              f"{expected[:2]}, observed {actual[:2]}")
        return expected[1]


def cases():
    maint = (0, MASK, MASK-1, 1, 0, MASK, MASK, 252)
    pay = (1, MASK, MASK, 0, MASK, MASK, MASK, 251)
    base = [maint, pay, pay, maint, pay, maint, maint, pay]
    rows = base*160
    for n in (0, 1, 7, 8, 255, 256, 257, 511, 512, 513, 767, 768, 769, 1024, 1279):
        yield rows[:n], EMPTY, -1
    for n in (255, 256, 513):
        for j in range(8):
            yield rows[:n], EMPTY, j
    bad = [(255, 0, 1, 0, 0, 0, 0, 0), (*maint[:-1], 0), (*pay[:-1], 0),
           (1, 1, 1, 0, 0, 0, 1, 11), (1, 1, 1, 0, 1, 2, 1, 11),
           (1, 1, 1, 0, 1, 1, 2, 11), (2, 0, 0, 0, 1, 1, 0, 11)]
    for i in (*range(8), 255, 256, 257, *range(504, 512), 512, 767, 768):
        for invalid in bad:
            case = rows[:769]
            case[i] = invalid
            yield case, EMPTY, -1
    # Each lane can make an otherwise admissible group overflow. The
    # starting values give exactly i accepted rows before the failing row.
    for field, delta in enumerate((1, MASK, MASK-1, 1, 1, MASK, MASK)):
        for i in (0, 7, 255, 256, 257, 511, 512):
            start = list(EMPTY)
            start[field] = (MASK if field in (0, 4) else WIDE)-i*delta
            yield [maint if field < 4 else pay]*769, tuple(start), -1
    for invalid in (bad[0], bad[-1]):
        # Force the long selector and scalar publication after a valid group.
        case = rows[:]
        case[294] = invalid
        yield case, EMPTY, -1
    yield base*8192, EMPTY, -1
    yield (base*8192)[:-1], EMPTY, -1


def audit(image, kind):
    digest, bodies = isa.regions(image, kind)
    machine = Machine(bodies)
    results = Counter()
    for rows, start, mismatch in cases():
        results[machine.run(rows, start, mismatch)] += 1
    check(set(results) == set(range(8)), "missing status")
    return dict(kind=kind, image_sha256=digest, unicorn=uc.__version__, cases=results.total(),
                statuses=dict(results), frame=SP-BOTTOM,
                hashes={name: sha256(raw).hexdigest() for name, (_, raw) in bodies.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=isa.vector_entry.PINS, required=True)
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

