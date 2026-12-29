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


CHECKER = "reconciliation/vector_trials"
ROW = struct.Struct("<B6QB")


def reference(rows, start, lengths):
    """Marshal the observed rows to the independent native scalar model."""
    check(len(start) == 7 and len(lengths) == 8, "invalid grouped reference inputs")
    header = b"".join(v.to_bytes(16, "little") for v in start) + struct.pack("<8Q", *lengths)
    # The length check precedes row decoding and applies above 65,535.
    body = b"".join(ROW.pack(*row) for row in rows[:65536])
    wire = isa.arm.run_checker(CHECKER, ["reference"], [header + body])
    return struct.unpack("<II96s", wire)


def serialize(totals):
    return reference([], totals, [0]*8)[2]


def recorded(mode):
    """Read the native corpus in its original trial order."""
    wire = isa.arm.run_checker(CHECKER, [mode], [])
    pos = 0
    while pos < len(wire):
        end = wire.index(b"\n", pos)
        label = wire[pos:end].decode("ascii")
        pos = end + 1
        count, mismatch = struct.unpack_from("<II", wire, pos)
        check(count <= 65536 and mismatch <= 8, "invalid grouped trial shape")
        pos += 8
        opening = tuple(int.from_bytes(wire[j:j+16], "little") for j in range(pos, pos+112, 16))
        pos += 112
        end = pos + ROW.size*count
        rows = list(ROW.iter_unpack(wire[pos:end]))
        answer = struct.unpack_from("<II96s", wire, end)
        pos = end + 104
        yield label, rows, opening, -1 if mismatch == 8 else mismatch, answer


def cases():
    for _, rows, opening, mismatch, _ in recorded("corpus"):
        yield rows, opening, mismatch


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
