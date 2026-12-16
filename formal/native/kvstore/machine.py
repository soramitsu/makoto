"""Concrete interpreter for the ARM64 subset used by this linked demo.

Execution starts at LC_MAIN. Only the linked libSystem imports have
summaries. All generated functions, loads, stores and stubs are stepped.
"""
from __future__ import annotations

import re
from typing import NamedTuple

from linked import require

STACK, HEAP, IMPORTS = 0x700000000, 0x500000000, 0x300000000
STDOUT, RETURN = IMPORTS + 0x1000, IMPORTS + 0x2000
SAVED = tuple(f"x{i}" for i in range(19, 30))


class DropPoint(NamedTuple):
    event: str
    pc: int
    target: int
    pointer: int | None
    sp: int
    link: int
    depth: int
    saved: tuple
    stack: bytes
    initialized: bytes
    heap: dict
    allocations: int
    output: bytes
    flushes: int
    registers: dict
    flags: tuple | None


# Refuse unfamiliar variants such as shifted comparisons rather than
# silently dropping an additional operand from LLVM's listing.
ARITY = {
    op: count for count, group in enumerate((
        "ret",
        "b bl br b.eq b.ne b.hi b.hs b.lo b.ls",
        "cbz cbnz mov adrp movi.2d dup.2d cmp cset mvn",
        "tbz tbnz movk lsl lsr mul udiv",
        "ccmp csel csinc madd msub umaddl",
    )) for op in group.split()
}


def width(reg):
    return {"x": 8, "s": 8, "w": 4, "d": 8, "q": 16, "v": 16}[reg[0]]


def key(reg):
    if reg == "sp":
        return reg
    require(re.fullmatch(r"[wxqdv]\d+", reg), f"unsupported register {reg}")
    general = reg[0] in "xw"
    # Darwin reserves x18. This image needs no callee-saved SIMD registers,
    # so reject them instead of assuming their low halves are preserved.
    reserved = (18,) if general else range(8, 16)
    require(int(reg[1:]) not in reserved, f"unmodeled ABI register {reg}")
    return ("x" if general else "v") + reg[1:]


def shift(by):
    require(by.startswith("lsl #"), "unsupported shift")
    return int(by[5:], 0)


class Machine:
    def __init__(self, image, fail_at):
        self.image, self.fail_at = image, fail_at
        self.pc, self.steps, self.visited = image.entry, 0, set()
        self.calls, self.output, self.flushes = [], bytearray(), 0
        self.show = image.symbols.get("_mk_fn6")
        self.read_events, self.read_guards = [], set()
        self.drop_targets = {image.symbols.get("_mk_drop_mk_s0"), image.symbols.get("_mk_drop_mk_box_mk_s0")}
        self.drop_events, self.drop_returns = [], []
        self.last_branch = None
        self.regs = {reg: 0x12340000 + i for i, reg in enumerate(SAVED, 19)}
        self.regs.update(sp=STACK, x30=RETURN)
        self.frames = [self.frame(RETURN)]
        self.flags = None
        self.heap, self.granted = {}, {}
        self.stack = bytearray(0x4000)
        self.initialized = bytearray(len(self.stack))
        self.readonly = image.constants.copy()
        self.host = {}
        for i, (slot, name) in enumerate(image.imports.items()):
            address = IMPORTS + 16 * i
            self.readonly[slot] = address.to_bytes(8, "little")
            if name == "___stdoutp":
                self.readonly[address] = STDOUT.to_bytes(8, "little")
            else:
                self.host[address] = name

    def frame(self, target):
        return target, self.regs["sp"], tuple(self.regs[reg] for reg in SAVED)

    def returned(self, target):
        # Check every call boundary, including tail calls through stubs.
        require(self.frames and self.frames.pop() == self.frame(target), "return or ABI mismatch")
        return target

    def observe_read(self, target):
        # Record executed edges only. The changed binaries must still run to
        # completion so their actual counterexamples can be inspected.
        if target == self.show:
            self.read_guards.add(self.pc + 4)
            event, reg = "call", "x2"
        elif target in self.read_guards:
            event, reg = "return", "x0"
        elif self.pc in self.read_guards:
            event, reg = "guard", "x19" if self.image.code[self.pc][0] == "eor" else "x0"
        else:
            return
        self.read_events.append((event, self.pc, target, len(self.frames), self.regs.get(reg),
                                 len(self.calls), bytes(self.output), self.flushes))

    def point(self, event, pc, target):
        link, sp, saved = self.frame(self.regs["x30"])
        start = len(self.stack) + sp - STACK
        self.drop_events.append(DropPoint(
            event, pc, target, self.regs.get("x0"), sp, link, len(self.frames), saved,
            bytes(self.stack[start:]), bytes(self.initialized[start:]),
            {p: bytes(buf) for p, buf in self.heap.items()}, len(self.calls), bytes(self.output), self.flushes,
            self.regs.copy(), self.flags))

    def observe_drop(self, op, target):
        # Include recursive entries with identical return PCs. A tail branch
        # through the free stub returns directly to the preceding caller.
        if op in ("b", "bl"):
            self.last_branch = self.pc
        if target == self.image.entry + 0x41c:
            # Incoming edge, before undo loads and clears the old head's link.
            self.point("detach", self.pc, target)
        if target in self.drop_targets:
            self.drop_returns.append(self.regs["x30"])
            self.point("call", self.pc, target)
        elif self.drop_returns and target == self.drop_returns[-1]:
            self.drop_returns.pop()
            self.point("return", self.pc, target)

    def region(self, addr, n, write=False):
        if self.regs["sp"] <= addr and addr + n <= STACK:
            base = STACK - len(self.stack)
            require(base <= addr, "stack overflow")
            start = addr - base
            if write:
                self.initialized[start:start + n] = b"\1" * n
            else:
                require(all(self.initialized[start:start + n]), "uninitialized stack read")
            return memoryview(self.stack)[start:start + n]
        for table in ((self.heap,) if write else (self.heap, self.readonly)):
            for base, buf in table.items():
                if base <= addr and addr + n <= base + len(buf):
                    return memoryview(buf)[addr - base:addr - base + n]
        raise ValueError(f"unmapped {'write' if write else 'read'} at {addr:#x} of {n} bytes")

    def read(self, operand):
        if operand.startswith("#"):
            return int(operand[1:], 0)
        if operand.startswith("0x"):
            return int(operand, 0)
        if operand in ("xzr", "wzr"):
            return 0
        k = key(operand)
        require(k in self.regs, f"undefined register {operand}")
        return self.regs[k] % (1 << (width(operand) * 8))

    def write(self, reg, value):
        if reg == "sp":
            if self.drop_returns:
                self.drop_events.append(("sp", self.pc, value))
            base = STACK - len(self.stack)
            require(base <= value <= STACK and value % 16 == 0, "invalid SP")
            old = self.regs["sp"]
            if value > old:
                self.initialized[old - base:value - base] = bytes(value - old)
        self.regs[key(reg)] = value % (1 << (width(reg) * 8))

    def memory(self, op, args):
        pair = op in ("ldp", "stp")
        count = 2 if pair else 1
        address, *post = args[count:]
        m = re.fullmatch(r"\[(\w+)(?:, (.+))?\](!?)", address)
        require(m and len(post) <= 1 and not (post and m[2]), "unsupported addressing mode")
        addr = self.read(m[1]) + (self.read(m[2]) if m[2] else 0)
        if m[3]:
            self.write(m[1], addr)
        n = {"b": 1, "h": 2}.get(op[-1], width(args[0]))
        buf = self.region(addr, n * count, op.startswith("st"))
        for i, reg in enumerate(args[:count]):
            cell = buf[i * n:(i + 1) * n]
            if op.startswith("ld"):
                self.write(reg, int.from_bytes(cell, "little"))
            else:
                cell[:] = (self.read(reg) % (1 << (8 * n))).to_bytes(n, "little")
        if self.drop_returns and op.startswith("st"):
            self.drop_events.append(("store", self.pc, addr, bytes(buf)))
        if post:
            self.write(m[1], addr + self.read(post[0]))

    def libc(self, name):
        r = self.read
        result = None
        if name == "_calloc":
            n = r("x0") * r("x1")
            require(0 < n <= 4096 and len(self.calls) < 64, "allocation bound")
            self.calls.append((r("x30") - 4, n))
            if len(self.calls) == self.fail_at:
                result = 0
            else:
                result = HEAP + 8192 * len(self.calls)
                self.heap[result] = bytearray(n)
                self.granted[len(self.calls)] = result
        elif name == "_free":
            address = r("x0")
            # The only 72-byte blocks in this demo are node boxes.
            # Their outer owners may issue free after the helper returns.
            record = self.drop_returns or len(self.heap.get(address, b"")) == 72
            if address:
                require(address in self.heap, "invalid free")
                del self.heap[address]
            if record:
                self.point("free", self.last_branch, r("x30"))
        elif name in ("_memcpy", "_memmove"):
            result, src, n = r("x0"), r("x1"), r("x2")
            require(name == "_memmove" or abs(result - src) >= n, "overlapping memcpy")
            if n:
                self.region(result, n, True)[:] = bytes(self.region(src, n))
        elif name == "_fwrite":
            require(r("x3") == STDOUT and r("x1") == 1, "unexpected output stream or unit")
            result = r("x2")
            self.output.extend(self.region(r("x0"), result))
        elif name == "_fflush":
            require(r("x0") == STDOUT, "unexpected flush")
            self.flushes += 1
            result = 0
        else:
            raise ValueError(f"unexpected host operation {name}")
        # Refuse to use caller-saved state after any summarized library call.
        self.flags = None
        for k in list(self.regs):
            if k.startswith("v") or k.startswith("x") and int(k[1:]) < 19:
                del self.regs[k]
        if result is not None:
            self.write("x0", result)
        return r("x30")

    def cond(self, name):
        require(self.flags is not None, "undefined flags")
        zero, carry = self.flags
        return {"eq": zero, "ne": not zero, "lo": not carry, "hs": carry,
                "hi": carry and not zero, "ls": not carry or zero}[name]

    def step(self, op, args):
        following = self.pc + 4
        r, put = self.read, self.write
        if op in ARITY:
            require(len(args) == ARITY[op], "unsupported operands")
        if op == "ret":
            return self.returned(r("x30"))
        dst, *a = args
        if op in ("b", "bl"):
            if op == "bl":
                self.frames.append(self.frame(following))
                put("x30", following)
            return r(dst)
        if op == "br":
            require(r(dst) in self.host, "unknown indirect branch")
            return self.returned(self.libc(self.host[r(dst)]))
        if op.startswith("b."):
            return r(dst) if self.cond(op[2:]) else following
        if op in ("cbz", "cbnz"):
            return r(a[0]) if bool(r(dst)) == (op == "cbnz") else following
        if op in ("tbz", "tbnz"):
            return r(a[1]) if bool(r(dst) & (1 << r(a[0]))) == (op == "tbnz") else following
        if op in ("ldr", "ldrb", "ldur", "ldp", "str", "strb", "stp", "stur", "sturb", "sturh"):
            self.memory(op, args)
        elif op in ("mov", "adrp"):
            src, = a
            put(dst, r(src))
        elif op in ("movi.2d", "dup.2d"):
            put(dst, r(a[0]) * (1 + (1 << 64)))
        elif op == "movk":
            s = shift(a[1])
            put(dst, (r(dst) & ~(0xffff << s)) | (r(a[0]) << s))
        elif op in ("cmp", "ccmp"):
            if op == "cmp" or self.cond(a[2]):
                self.flags = (r(dst) == r(a[0]), r(dst) >= r(a[0]))
            else:
                self.flags = bool(r(a[1]) & 4), bool(r(a[1]) & 2)
        elif op == "cset":
            put(dst, int(self.cond(a[0])))
        elif op in ("csel", "csinc"):
            put(dst, r(a[0]) if self.cond(a[2]) else r(a[1]) + (op == "csinc"))
        elif op in ("add", "adds", "sub", "subs", "and", "eor", "orr"):
            require(len(a) in (2, 3), "unsupported arithmetic operands")
            left = r(a[0])
            right = r(a[1]) << (shift(a[2]) if len(a) == 3 else 0)
            result = {"add": left + right, "sub": left - right, "and": left & right,
                      "eor": left ^ right, "orr": left | right}[op[:3]]
            put(dst, result)
            if op.endswith("s"):
                carry = left >= right if op == "subs" else result >= (1 << (8 * width(dst)))
                self.flags = r(dst) == 0, carry
        elif op in ("lsl", "lsr"):
            put(dst, r(a[0]) << r(a[1]) if op == "lsl" else r(a[0]) >> r(a[1]))
        elif op in ("madd", "msub", "umaddl", "mul"):
            product = r(a[0]) * r(a[1])
            put(dst, product if op == "mul" else r(a[2]) + (-product if op == "msub" else product))
        elif op == "mvn":
            put(dst, ~r(a[0]))
        elif op == "udiv":
            put(dst, r(a[0]) // r(a[1]) if r(a[1]) else 0)
        else:
            raise ValueError(f"unsupported instruction {op}")
        return following

    def run(self):
        while self.pc != RETURN:
            require(self.pc in self.image.code and self.steps < 20000, "execution outside bound")
            self.visited.add(self.pc)
            self.steps += 1
            op, args = self.image.code[self.pc]
            try:
                target = self.step(op, args)
                self.observe_read(target)
                self.observe_drop(op, target)
                self.pc = target
            except (ValueError, KeyError, IndexError) as exc:
                raise ValueError(f"{self.pc:#x} {op} {args}: {exc}") from exc
        require(not self.heap, "allocated blocks remain at exit")
        require(not self.frames, "missing return")
        return dict(fail_at=self.fail_at, allocations=len(self.calls), stdout=list(self.output),
                    stderr=[], status=self.read("w0"))
