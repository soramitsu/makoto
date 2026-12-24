"""Extract untrusted candidate boundaries. No recorded delta is read by Lean.

One verified block consumes at most 256 rows. It receives all eight
column slices from the pinned boot image, even fields the code skips.
"""
from hashlib import sha256
import struct

BOOT = "eeeacff2fd1bbebe83e5f15a0f6f00f34b95dbe00135defb48bd09dc9ad45dec"
STREAM = "365bb50d3349777e42fa3f2c55e4c2510e9e90604680e1ef13b5c2563db6fd27"
BASE = 0x30ffff000
FIRST = 5416+537352
GROUPS = 8
CALLERS = (96, 88, 88, 89, 89, 90, 90, 89, 89, 90, 90, 90, 90, 90, 90, 90)
LOAD = struct.Struct("<Q").unpack_from
DELTA = struct.Struct("<BQ").iter_unpack
BYTE = struct.Struct("<QB").iter_unpack


def require(ok, message):
    if not ok:
        raise ValueError(message)


def nat(raw):
    return int.from_bytes(raw, "little")


def literal(xs):
    return "⟨"+",".join(map(hex, xs))+"⟩"


def window(boot, start, n):
    p = FIRST
    out = [start, n]
    for i in range(8):
        width = 1 if i in (0, 7) else 8
        out.append(nat(boot[p+width*start:p+width*(start+n)]))
        p += 1000000*width
    return literal(out)


class Proposals:
    def __init__(self, boot, stream):
        require(len(boot) == 50542768 and sha256(boot).hexdigest() == BOOT, "wrong boot request")
        require(len(stream) == 1303714456 and sha256(stream).hexdigest() == STREAM, "wrong step capture")
        self.pc, = LOAD(boot)
        self.regs = list(struct.unpack_from("<97Q", boot, 40))
        self.stack = bytearray(boot[1024:5120])
        self.output = bytearray(boot[5120:5216])
        self.offset = 0
        self.count = 0
        self.stream = stream

    def take(self, steps):
        raw, pos = self.stream, self.offset
        stack, output, regs = self.stack, self.output, self.regs
        for _ in range(steps):
            before = pos
            tags, n, store, changes = raw[pos+12:pos+16]
            pos += 16+tags
            end = pos+9*n
            if store:
                for addr, value in BYTE(raw[pos:end]):
                    if BASE <= addr < BASE+4096:
                        stack[addr-BASE] = value
                    else:
                        require(0x330000fa0 <= addr < 0x330001000, "bad publication address")
                        output[addr-0x330000fa0] = value
            pos = end+9*changes
            for k, value in DELTA(raw[end:pos]):
                regs[k] = value
        self.pc, = LOAD(raw, before)
        self.offset = pos
        self.count += steps

    def frame(self):
        r = self.regs
        require(r[32] & ~(15 << 28) == 0, "unexpected flags")
        bank = r[:32]+[r[32] >> 28]+[r[i]+(r[i+1] << 64) for i in range(33, 97, 2)]
        return f"⟨{self.pc:#x},{literal(bank)},{nat(self.stack):#x},true⟩"

    def snapshot(self):
        return struct.pack("<98Q", self.pc, *self.regs)+self.stack+self.output


def generate(boot, stream, checkpoint):
    tape = Proposals(boot, stream)
    total, groups = 0, 0
    for call in range(16):
        prefix = f"Call{call:02d}"
        tape.take(CALLERS[call])
        require(tape.snapshot() == checkpoint(2*call), "wrong caller boundary")
        initial = tape.frame()
        tape.take(67)
        count, tail = divmod(min(65535, 1000000-total), 256)
        first = tape.frame()
        for part in range(0, count, GROUPS):
            name = f"{prefix}Page{part//GROUPS:02d}"
            lines = [f"def state0 : Frame := {tape.frame()}"]
            for i in range(min(GROUPS, count-part)):
                tape.take(5121)
                lines.extend([f"def data{i} : Window := {window(boot, total, 256)}",
                              f"def state{i+1} : Frame := {tape.frame()}",
                              f"theorem check{i} : Computed (batch data{i}) state{i} state{i+1} := by",
                              "  apply compute", "  decide +kernel", f"#print axioms check{i}"])
                total += 256
                groups += 1
            yield name, module(name, lines)
        before = tape.frame()
        bits = sum(boot[FIRST+total+i] << i for i in range(tail))
        tape.take(140+29*tail+8*bits.bit_count()+67)
        require(tape.snapshot() == checkpoint(2*call+1), "wrong return boundary")
        name = prefix+"Edges"
        lines = [f"def entry : Frame := {initial}", f"def start : Frame := {first}",
                 f"def last : Frame := {before}", f"def done : Frame := {tape.frame()}",
                 f"def data : Window := {window(boot, total, tail)}", f"def bits : Nat := {bits:#x}",
                 "theorem prologue : Computed (setup (reader data)) entry start := by",
                 "  apply compute", "  decide +kernel",
                 "theorem epilogue : Computed (suffix data bits) last done := by",
                 "  apply compute", "  decide +kernel", "#print axioms prologue", "#print axioms epilogue"]
        yield name, module(name, lines)
        total += tail
    tape.take(34)
    require(tape.snapshot() == checkpoint(32) and tape.count == 20069979
            and tape.offset == len(stream) and total == 1000000 and groups == 3891, "incomplete capture")


def module(name, lines):
    return f"""import TrajectoryBatch
namespace NiuePay.Trajectory.{name}
set_option maxRecDepth 250000
set_option maxHeartbeats 200000000
"""+"\n".join(lines)+f"\nend NiuePay.Trajectory.{name}\n"
