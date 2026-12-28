"""Object storage and successful library contracts for the direct C execution audit."""

from collections import Counter
from functools import cache
import json
from pathlib import Path
import re

import local_stream
from linked_goals import require

# Keep neighbors and one-past pointers distinct. Instrumentation can never
# consume a program address. Reuse of a freed heap slot is optional.
STEP = 1 << 16
PRIVATE = 1 << 60
OBJECT_TYPES = Path(__file__).with_name("object_layout") / "types.tsv"
OBJECT_CONSTANTS = OBJECT_TYPES.with_name("constants.json")


@cache
def layout(qual):
    """Cache native size, alignment and ordered offsets for the interpreter."""
    data = local_stream.native("object_layout", "layout", OBJECT_TYPES, qual.encode())
    width, alignment, members = json.loads(data)
    return width, alignment, {name: at for name, _, at in members}


def sizeof(qual):
    return layout(qual)[0]


def alignof(qual):
    return layout(qual)[1]


def fields(qual):
    names = tuple(layout(qual)[2])
    require(names, f"expected table record, got {qual!r}")
    return names


def offset(base, field):
    members = layout(base)[2]
    require(field in members, f"unknown table field {base!r}.{field}")
    return members[field]


class HeapPointer(int):
    """A heap pointer carries its allocation identity independently of its bits."""

    def __new__(cls, address, generation):
        p = super().__new__(cls, address)
        p.generation = generation
        return p


class Image(bytes):
    """Whole eight-byte pointer slots copied with an aggregate or a move."""

    def __new__(cls, data, slots):
        if not slots:
            return bytes(data)
        result = super().__new__(cls, data)
        result.slots = slots
        return result


@cache
def scalar(t):
    return "*" in t or t.removeprefix("const ") in (
        "int", "char", "size_t", "unsigned char", "unsigned int", "unsigned long",
        "unsigned long long", "uint8_t", "uint32_t", "uint64_t", "uintptr_t")


def pack(value, t):
    n = sizeof(t)
    if isinstance(value, bytes):
        require(len(value) == n, "aggregate width mismatch")
        return value
    raw = value.to_bytes(n, "little", signed=t in ("int", "char"))
    if isinstance(value, HeapPointer):
        require("*" in t and n == 8, "missing pointer conversion")
        return Image(raw, {0: value.generation})
    return raw


def unpack(data, t):
    if scalar(t):
        result = int.from_bytes(data, "little", signed=t in ("int", "char"))
        if "*" in t and isinstance(data, Image):
            return HeapPointer(result, data.slots[0])
        return result
    return data


class Memory:
    def __init__(self, emit, reuse):
        self.emit = emit
        self.next = [STEP, PRIVATE]
        self.objects = {}
        self.heap = {}
        self.slots = {}
        self.generation = 0
        self.available = []
        self.reuse = reuse
        self.stats = Counter()

    def new(self, name, n, extra, *, heap=False, initial=None):
        require(0 < n < STEP, "unsupported object extent")
        if heap and self.reuse and self.available:
            p = self.available.pop()
            self.stats["reuses"] += 1
        else:
            p = self.next[extra]
            self.next[extra] += STEP
        require(p not in self.objects and (p >= PRIVATE) == extra, "allocation collision")
        if heap:
            require(not extra, "observer allocated program storage")
            self.generation += 1
            self.heap[p] = self.generation
            p = HeapPointer(p, self.generation)
        self.slots[p] = {}
        require(initial is None or len(initial) == n, "wrong initial extent")
        self.objects[p] = (bytearray(n if initial is None else initial),
                           bytearray([initial is not None]) * n)
        self.emit(extra, "begin", name, p, n, initial)
        return p

    def end(self, p, extra, *, heap=False):
        require(p in self.objects and (p >= PRIVATE) == extra and (p in self.heap) == heap,
                "invalid lifetime end")
        if heap:
            self.check_generation(p)
            del self.heap[p]
            self.available.append(int(p))
        del self.objects[p]
        del self.slots[p]
        self.emit(extra, "end", p)

    def check_generation(self, p):
        current = self.heap.get(p - p % STEP)
        if current is not None or isinstance(p, HeapPointer):
            require(current is not None and getattr(p, "generation", None) == current,
                    "stale or missing allocation identity")

    def region(self, p, n, alignment=1):
        self.check_generation(p)
        k = p % STEP
        obj = self.objects.get(p-k)
        require(obj is not None, f"access outside object lifetime at {p}")
        data, defined = obj
        require(0 <= n and k+n <= len(data), f"out of bounds at {p} width {n} of {len(data)}")
        require(p % alignment == 0, "misaligned typed access")
        return data, defined, k

    def plus(self, p, delta):
        _, _, k = self.region(p, 0)
        require(0 <= k+delta < STEP, "pointer escaped object")
        q = p+delta
        if isinstance(p, HeapPointer):
            q = HeapPointer(q, p.generation)
        self.region(q, 0)
        return q

    def read(self, p, n, extra, kind, t=None):
        data, defined, i = self.region(p, n, alignof(t) if t else 1)
        require(defined.find(0, i, i+n) < 0, f"indeterminate read at {p} width {n}")
        require(extra or p < PRIVATE, "program depends on observer memory")
        if extra and p < PRIVATE:
            self.stats["added_reads"] += 1
            self.stats["added_bytes"] += n
        raw = bytes(data[i:i+n])
        if n >= 8 and (slots := self.slots[p-i]):
            raw = Image(raw, {k-i: v for k, v in slots.items() if i <= k and k+8 <= i+n})
        self.emit(extra, kind, p, raw, getattr(raw, "slots", None))
        value = unpack(raw, t) if t else raw
        if t and "*" in t:
            self.check_generation(value)
        return value

    def write(self, p, raw, extra, kind, t=None):
        data, defined, i = self.region(p, len(raw), alignof(t) if t else 1)
        require((p >= PRIVATE) == extra, "write through cross-domain alias")
        data[i:i+len(raw)] = raw
        defined[i:i+len(raw)] = b"\1" * len(raw)
        # A shorter overwrite destroys the tag, even for unchanged bytes.
        # Zero-width moves leave all existing pointer slots intact.
        slots = self.slots[p-i]
        if raw and slots:
            for k in tuple(slots):
                if i < k+8 and k < i+len(raw):
                    del slots[k]
        if isinstance(raw, Image):
            slots.update((i+k, v) for k, v in raw.slots.items())
        self.emit(extra, kind, p, raw, getattr(raw, "slots", None))

    def library(self, op, args, extra):
        require(not extra, "unexpected observer heap operation")
        if op == "calloc":
            n = args[0]*args[1]
            require(0 < n < STEP, "unsupported allocation")
            return self.new("calloc", n, False, heap=True, initial=bytes(n))
        if op == "free":
            self.end(args[0], False, heap=True)
            return None
        a, b, n = args
        if op == "memcmp":
            left = self.read(a, n, False, "compare-left")
            right = self.read(b, n, False, "compare-right")
            # One valid sign choice. This harness only branches on equality.
            result = (left > right) - (left < right)
        else:
            require(op in ("memcpy", "memmove"), f"unknown memory call {op}")
            if not n:
                self.stats["empty_moves"] += 1
                data, _, off = self.region(b, 0)
                self.stats["one_past"] += off == len(data)
            if abs(a-b) < n:
                require(op == "memmove", "overlapping memcpy")
                self.stats["overlaps"] += 1
            before = self.read(b, n, False, "source")
            self.write(a, before, False, "destination")
            result = a
        self.stats[op] += 1
        self.stats[op+"_bytes"] += n
        self.emit(False, op, a, b, n, result)
        return result


class Streams:
    """Logical streams. Physical forwarding, buffering and readback have separate proofs."""

    standard = {"__stdinp": 1, "__stdoutp": 2, "__stderrp": 3}

    def __init__(self, memory, commands):
        self.mem = memory
        self.tokens = iter(commands.split())
        self.open = {2: "stdout", 3: "stderr"}
        self.files = {k: bytearray() for k in self.open.values()}
        self.serial = 3
        self.calls = []

    def string(self, arg, extra):
        if isinstance(arg, bytes):
            require(b"\0" not in arg, "embedded NUL in format argument")
            return arg
        data, _, i = self.mem.region(arg, 1)
        j = data.find(0, i)
        require(j >= 0, "unterminated string")
        return self.mem.read(arg, j-i+1, extra, "string")[:-1]

    def formatted(self, fmt, args, extra):
        kinds = re.findall(rb"%(?:zu|llu|lu|u|d|02x|s|c)", fmt)
        require(fmt.count(b"%") == len(kinds) == len(args), f"unsupported format {fmt}")
        values = tuple(self.string(a, extra) if k == b"%s" else a
                       for k, a in zip(kinds, args, strict=True))
        return re.sub(rb"%(zu|llu|lu|u)", b"%d", fmt) % values

    def call(self, op, args, extra):
        if op == "scanf":
            fmt, p = args
            require(not extra, "observer consumed input")
            token = next(self.tokens, None)
            self.mem.emit(False, op, fmt, p, token)
            if fmt == b" %c":
                require(token is None, "trailing input")
                return -1
            require(fmt == b"%zu" and token is not None and token.isdigit(), "invalid input")
            self.mem.write(p, pack(int(token), "size_t"), False, "input", "size_t")
            return 1
        if op == "ferror":
            require(not extra and args == [1], "unexpected stream status")
            self.mem.emit(False, op, 1, 0)
            return 0
        if op == "output_open":
            name, mode = args
            name = name.decode("ascii")
            require(extra and name in ("lookup.log", "transfer.log", "plain.search")
                    and name not in self.open.values(), "aliased output destination")
            require(mode == b"a" or (mode == b"w" and name not in self.files), "destructive open")
            self.files.setdefault(name, bytearray())
            self.serial += 1
            self.calls.append((mode, name, b""))
            self.open[self.serial] = name
            return self.serial
        if op == "output_close":
            require(extra and args[0] > 3, "closed original stream")
            self.calls.append((b"c", self.open.pop(args[0]), b""))
            return 0
        if op == "output_finish":
            require(extra and set(self.open) == {2, 3}, "unclosed observer stream")
            return None
        op = op.removeprefix("output_")
        if op == "printf":
            op, args = "fprintf", [2, *args]
        if op == "putchar":
            op, args = "fputc", [*args, 2]
        if op == "fprintf":
            fd, fmt, *values = args
            blob = self.formatted(fmt, values, extra)
            result = len(blob)
        elif op == "fputs":
            arg, fd = args
            blob = self.string(arg, extra)
            result = 0
        elif op == "fputc":
            ch, fd = args
            result = ch & 255
            blob = bytes([result])
        else:
            raise ValueError(f"unexpected library call {op}")
        require(extra == (fd > 3), "observer writes original stream")
        code = {"fprintf": b"p", "fputs": b"s", "fputc": b"t"}[op]
        self.calls.append((code, self.open[fd], blob))
        self.files[self.open[fd]].extend(blob)
        self.mem.emit(extra, "output", op, fd, blob, result)
        return result
