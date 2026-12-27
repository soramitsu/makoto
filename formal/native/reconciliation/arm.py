"""Lift one linked AArch64 record_batch into two finite Lean decision trees.

The two cut points are the entry and the first indexed load. A path either
returns with the ABI restored or re-establishes every live location at that
load. Memory is modelled by separate, aligned objects, not numerical addresses.
Lean checks these candidate expressions by interpreting the actual words.
"""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import json
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import Image, require
from core_binding import run_checker

SYMBOL = "_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"
HEAD = 61
NAMES = "kind scheduled collected waived count assessedCount assessedFee flags".split()
FIELDS = "m sh sl ch cl wh wl p qh ql ph pl".split()
COLUMNS = "k s c w n ac af f".split()
DATA = (9, 2, 3, 4, 5, 6, 7, 24)
LIVE = (19, 21, 16, 11, 15, "spill0", 13, 12, 17, 8, "spill8", 10)
SAVE = (28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 29, 30)
SAVED = {16 + 8*j: ("saved", r) for j, r in enumerate(SAVE)}
INITIAL = {8*j: "t." + name for j, name in enumerate(FIELDS)}


def linked(path):
    image = Image(path)
    address, raw = image.symbol(SYMBOL)
    require(address % 4 == 0 and image.function(address) == (SYMBOL, raw),
            "ambiguous record_batch entry")
    require(not any(address - 8 < p < address + len(raw) for p in image.patches),
            "runtime patches in batch instructions")
    return raw


def frame_bytes(path):
    raw = linked(path)
    if sha256(raw).hexdigest() in {
            "22376febd1da629fd9247640c5f3591c03f9e3c8e35d24a6d197c6f4cef23814",
            "f64bd79044fdaa23181b7fc7f4b5566fda343d8e1c47e4facb594387354c872d"}:
        return grouped_frame(Image(path), raw)
    return batch_frame(raw)


def grouped_frame(image, raw):
    """Count both live frames at the grouped backend's scalar fallback."""
    entry, code = image.symbol(SYMBOL)
    target, scalar = image.symbol("_mk_fn7")
    require(code == raw and image.function(target) == ("_mk_fn7", scalar)
            and not any(target-8 < p < target+len(scalar) for p in image.patches)
            and sha256(scalar).hexdigest() ==
            "ad500d25456fffa9659fc96a605158d282706fb24eef6b3bed05a72f7aa52809",
            "different grouped fallback")
    words = struct.unpack("<422I", raw)
    tail = struct.unpack("<1527I", scalar)
    require(words[0] == 0xd10003ff + 1024*448 and words[61] == 0x910003ff + 1024*448
            and words[411] >> 26 == 37 and entry + 4*(411 + signed(words[411] & 0x3ffffff, 26)) == target
            and tail[0] == 0x6db63bef and tail[10] == 0xd10003ff + 1024*480
            and tail[1511] == 0x910003ff + 1024*480 and tail[1521] == 0x6cca3bef,
            "unexpected grouped stack frame or call")
    return 448 + 160 + 480


def batch_frame(raw):
    # The adaptive kernels have a frameless early exit. On the longer
    # path a pre-indexed STP saves 160 bytes before the local allocation.
    # Only these exact images supply split stack bounds for the timing
    # caller. The adaptive kernels have a separate instruction checker.
    split = {
        "d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180": (989, 24, 976, 384),
        "c14b21ecaa8efea63cb66b492cf792366a5e9041b2ac6889e5c48d3dbeab4760": (989, 24, 976, 384),
        "9baf39932e17a3bc5dd23e142d7857de4ec81f5c544c26f7792f59b8c6a367e1": (989, 24, 976, 384),
        "6ed1ba9ee33c19c0bc461e68286f27493caf2a75333586ff72831f9a99062c59": (989, 24, 976, 384),
        "7ad0eb7915a529374aa2e46547edee2d56fe479d8a5eeaac6c41d181a68e15ef": (989, 24, 976, 384),
        "b2d62bfa628084d23e615bc08874a09f99018aab9abc3c8a5853b52ab8f99426": (1083, 6, 1068, 512),
        "11f2ab8bf5d8b3e06aee609b7ccefc01f9f9307f8c274ab1b715f56f5a94c8bc": (1001, 24, 988, 400),
        "c5933ac35ad5e54bf46adfb3937af27d4b5ddf22109d44f1760ce740cedd1644": (1008, 24, 995, 384),
    }.get(sha256(raw).hexdigest())
    if split is not None:
        count, save, release, local = split
        words = struct.unpack(f"<{count}I", raw)
        require(words[save] == 0x6db63bef and words[release + 10] == 0x6cca3bef
                and words[save + 10] == 0xd10003ff + 1024*local
                and words[release] == 0x910003ff + 1024*local,
                "unexpected split batch frame")
        return 160 + local
    n = {182: 112, 179: 128, 187: 112, 290: 112, 280: 128, 299: 128}.get(len(raw) // 4)
    # This pin supplies the caller's stack requirement only. The delta
    # loop has its own register layout outside the instruction proofs.
    if len(raw) == 354 * 4 and sha256(raw).hexdigest() == (
            "61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2"):
        n = 144
    require(n and struct.unpack_from("<I", raw)[0] == 0xd10003ff + 1024*n,
            "unrecognized batch stack frame")
    return n


def signed(x, width):
    return x - (1 << width) if x >> (width - 1) else x


@dataclass(frozen=True)
class Byte:
    # LD(R)B and the supported W operations leave all upper bits zero.
    expr: str


def word(value):
    require(isinstance(value, str), "expected initialized 64-bit scalar")
    return value


def byte(value):
    require(isinstance(value, Byte), "expected zero-extended byte")
    return value.expr


def record(values):
    return "⟨" + ", ".join(map(word, values)) + "⟩"


class State:
    frame_size = 112
    saved = SAVED
    data = DATA
    live = LIVE
    head = HEAD
    count = 182

    def slot(self, key):
        return self.get(key) if isinstance(key, int) else self.stack[int(key[5:])]

    def __init__(self, entry):
        self.entry = entry
        self.frame = not entry
        self.stack = {} if entry else self.saved.copy()
        self.out = {}
        self.flags = {}
        self.reg = {0: ("totals", 0)}
        if entry:
            self.reg.update({r: ("descriptor", r-1) for r in range(1, 8)})
            self.reg.update({r: ("saved", r) for r in SAVE})
        else:
            self.reg.update({1: "3", 22: "i", 23: "n.kind"})
            locations = list(zip(self.data, (("data", j) for j in range(8))))
            locations.extend(zip(self.live, ("t." + field for field in FIELDS)))
            for slot, value in locations:
                if isinstance(slot, int):
                    self.reg[slot] = value
                else:
                    self.stack[int(slot[5:])] = value

    def fork(self):
        other = type(self).__new__(type(self))
        other.entry, other.frame = self.entry, self.frame
        other.reg, other.stack, other.out = self.reg.copy(), self.stack.copy(), self.out.copy()
        other.flags = self.flags
        return other

    def get(self, r):
        require(r in self.reg, f"read of unknown or reserved x{r}")
        return self.reg[r]

    def put(self, r, value):
        require(r not in (18, 31), f"write to reserved or unsupported x{r}")
        self.reg[r] = value

    def load(self, base, offset):
        if base == 31:
            require(self.frame, "stack read outside frame")
            if offset == self.frame_size:
                return ("descriptor", 7)  # ninth parameter, at incoming SP
            require(offset in self.stack, "uninitialized stack read")
            return self.stack[offset]
        obj = self.get(base)
        if obj == ("totals", 0):
            require(self.entry and offset in INITIAL and not self.out, "stale totals read")
            return INITIAL[offset]
        require(isinstance(obj, tuple) and obj[0] == "descriptor" and offset in (0, 8),
                "read outside slice descriptor")
        return "n." + NAMES[obj[1]] if offset else ("data", obj[1])

    def store(self, base, offset, value):
        if base == 31:
            require(self.frame and 0 <= offset <= self.frame_size - 8, "stack write outside private frame")
            self.stack[offset] = value
        else:
            require(self.get(base) == ("totals", 0) and offset in INITIAL and offset not in self.out,
                    "unexpected or duplicate caller write")
            self.out[offset] = word(value)

    def indexed(self, base, index, narrow):
        obj = self.get(base)
        require(not self.entry and self.get(index) == "i" and
                isinstance(obj, tuple) and obj[0] == "data", "unproved row address")
        j = obj[1]
        require(narrow == (j in (0, 7)), "wrong column width or stride")
        expr = "r." + COLUMNS[j]
        return Byte(expr) if narrow else expr

    def more(self):
        require(self.frame and not self.out and all(self.stack.get(k) == v for k, v in self.saved.items()),
                "frame or totals changed at loop head")
        require(self.get(0) == ("totals", 0) and self.get(1) == "3" and self.get(23) == "n.kind"
                and all(self.slot(r) == ("data", j) for j, r in enumerate(self.data)),
                "loop head pointer, length or status invariant")
        totals = record(self.slot(r) for r in self.live)
        return f"(.more {word(self.get(22))} {totals})"

    def ret(self):
        require(not self.frame and all(self.get(r) == ("saved", r) for r in SAVE),
                "return failed to restore SP, saved registers or LR")
        require(self.out.keys() == INITIAL.keys() or (self.entry and not self.out),
                "partial or missing writeback")
        totals = record(self.out[k] for k in INITIAL) if self.out else "t"
        code = word(self.get(1))
        require(code in tuple(map(str, range(8))), "unknown result code")
        return f"(.ret ⟨{totals}, {word(self.get(0))}, {code}⟩)"


def execute(s, w, pc):
    """Execute a supported word. Return a PC, a (test, yes, no) fork, or None for RET."""
    d, a, b, c = w & 31, (w >> 5) & 31, (w >> 16) & 31, (w >> 10) & 31
    op = w & 0xffc00000
    reg = w & 0xffe0fc00
    off19 = signed((w >> 5) & 0x7ffff, 19)
    if w == 0xd65f03c0:  # RET x30
        return None
    if w in (0xd10003ff + 1024*s.frame_size, 0x910003ff + 1024*s.frame_size):
        allocate = w >> 24 == 0xd1
        require(allocate != s.frame, "unbalanced frame")
        s.stack.clear()
        s.frame = allocate
    elif op in (0xa9000000, 0xa9400000):  # STP, LDP, signed offset, no writeback
        off = 8 * signed((w >> 15) & 127, 7)
        if op == 0xa9000000:
            s.store(a, off, s.get(d))
            s.store(a, off+8, s.get(c))
        else:
            require(d != c, "overlapping LDP destinations")
            first, second = s.load(a, off), s.load(a, off+8)
            s.put(d, first)
            s.put(c, second)
    elif op in (0xf9400000, 0xf9000000):
        off = 8 * ((w >> 10) & 4095)
        if op == 0xf9400000:
            s.put(d, s.load(a, off))
        else:
            s.store(a, off, s.get(d))
    elif reg in (0xf8607800, 0x38606800):  # LDR X [X,X,LSL #3], LDRB W [X,X]
        s.put(d, s.indexed(a, b, reg == 0x38606800))
    elif w & 0xffe0ffe0 == 0xaa0003e0:
        s.put(d, s.get(b))
    elif w & 0xffe0ffe0 == 0xaa2003e0:
        s.put(d, f"(~~~{word(s.get(b))})")
    elif w & 0xffe00000 in (0x52800000, 0xd2800000):  # MOVZ, unshifted
        s.put(d, str((w >> 5) & 65535))
    elif w == 0x92800014:
        s.put(20, "top")  # MOVN x20, #0
    elif w == 0xd350feea:
        s.put(10, f"({word(s.get(23))} >>> 16)")
    elif w in (0x1200068e, 0x12000a8e):
        mask = 3 if w == 0x1200068e else 7
        s.put(14, Byte(f"({byte(s.get(20))} &&& {mask})"))
    elif w in (0x710005df, 0x71000ddf):
        s.flags = {"eq": f"{byte(s.get(14))} = {(w >> 10) & 4095}"}
    elif reg == 0x8b000000:
        s.put(d, f"({word(s.get(a))} + {word(s.get(b))})")
    elif w & 0xfffffc00 == 0x91000400:
        s.put(d, f"({word(s.get(a))} + 1)")
    elif w & 0xffe0fc1f == 0xeb00001f:  # CMP
        x, y = word(s.get(a)), word(s.get(b))
        s.flags = {"eq": f"{x} = {y}", "ls": f"{x} ≤ {y}"}
    elif w & 0xffe0fc1f == 0xab00001f:  # CMN, LO iff no carry
        x, y = word(s.get(a)), word(s.get(b))
        s.flags = {"lo": f"{y}.toNat + {x}.toNat < 2^64"}
    elif w & 0xfffffc1f == 0xb100041f:
        s.flags = {"eq": f"{word(s.get(a))} + 1 = 0"}
    elif w == 0xfa5b91c0:  # CCMP x14, x27, #0, LS. On false, Z is clear.
        s.flags = {"eq": f"{s.flags['ls']} ∧ {word(s.get(14))} = {word(s.get(27))}"}
    elif w & 0xfc000000 == 0x14000000:
        return pc + signed(w & 0x3ffffff, 26)
    elif w & 0xff000010 == 0x54000000:
        cond = w & 15
        flag = {0: "eq", 1: "eq", 3: "lo", 9: "ls"}.get(cond)
        require(flag in s.flags, "unmodelled branch condition or stale flags")
        yes, no = pc + off19, pc + 1
        return (s.flags[flag], no, yes) if cond == 1 else (s.flags[flag], yes, no)
    elif w & 0x7e000000 == 0x34000000:  # CBZ / CBNZ
        value = word(s.get(d)) if w >> 31 else byte(s.get(d))
        yes, no = pc + off19, pc + 1
        if w & (1 << 24):
            yes, no = no, yes
        return f"{value} = 0", yes, no
    elif w & 0xff000000 == 0x36000000:  # TBZ W
        bit = (w >> 19) & 31
        require(bit < 8, "unsupported bit index")
        return f"{byte(s.get(d))} &&& {1 << bit} = 0", pc + signed((w >> 5) & 16383, 14), pc + 1
    else:
        raise ValueError(f"unsupported instruction {w:08x}")
    return pc + 1


def lift(raw, *, layout=State, step=execute):
    require(len(raw) == layout.count * 4, "unsupported batch function extent")
    words = struct.unpack(f"<{layout.count}I", raw)
    reached = set()
    counts = {"entry": 0, "iteration": 0, "instructions": len(words)}
    budget = 20000

    def path(state, pc, visited, depth):
        nonlocal budget
        while True:
            if pc == layout.head and visited:
                result = state.more()
                break
            require(0 <= pc < len(words) and pc not in visited and budget > 0,
                    f"unbounded path or branch outside function at {pc}")
            visited.add(pc)
            reached.add(pc)
            budget -= 1
            try:
                dest = step(state, words[pc], pc)
            except (KeyError, ValueError) as err:
                raise ValueError(f"at instruction {pc}: {err}") from err
            if dest is None:
                result = state.ret()
                break
            if isinstance(dest, tuple):
                test, yes, no = dest
                left = path(state.fork(), yes, visited.copy(), depth + 1)
                right = path(state, no, visited, depth + 1)
                indent = "  " * (depth + 1)
                return f"(if {test} then\n{indent}  {left}\n{indent}else\n{indent}  {right})"
            pc = dest
        counts["entry" if state.entry else "iteration"] += 1
        return result

    entry = path(layout(True), 0, set(), 0)
    iteration = path(layout(False), layout.head, set(), 0)
    require(len(reached) == len(words), "unexamined instructions in batch")
    return entry, iteration, counts


def module(raw):
    entry, iteration, counts = lift(raw)
    template = Path(__file__).with_name("Linked.lean.in").read_text(encoding="utf-8")
    return template.replace("@ENTRY@", entry).replace("@ITERATION@", iteration), counts


def candidate(tree):
    encoded = run_checker("batch_controls", ["tree"], [tree.encode()])
    return encoded.removesuffix(b"\n").decode()


def batch_module(mode, raw, filename, *trees):
    template = Path(__file__).with_name(filename).read_bytes()
    inputs = [raw, template, *(tree.encode() for tree in trees)]
    row, source = run_checker("batch_controls", [mode], inputs).split(b"\n", 1)
    return source.decode(), json.loads(row)
