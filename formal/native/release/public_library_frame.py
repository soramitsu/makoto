"""Trace the public descriptor ABI and the writes made before a schema refusal."""
from dataclasses import dataclass

from flow import bound_pointer, signed, words
from macho import require
from prepared_frame import MASK, Stack, Word, lit
from release.prevalidated import ReleaseFrame

ENCODE = "_makoto_13norito_string_7strings_encode"


@dataclass(frozen=True)
class Descriptor:
    argument: int
    offset: int = 0


class LibraryFrame(ReleaseFrame):
    alignment_sample = 8
    valid_schema = True

    def __init__(self, image, length, width, padded):
        super().__init__(image, length, width, padded)
        self.reg = {**self.saved, 0: Descriptor(0), 1: Descriptor(1), 2: self.src, 3: self.align}
        self.schema_length = lit(16)
        if not self.valid_schema:
            # The rejected descriptor's data pointer is never dereferenced. In
            # particular an empty schema need not own a disjoint 16-byte region.
            self.domain.remove(self.op(self.schema, "<=", lit(MASK - 16)))
            out_end = self.op(self.out, "+", self.cap)
            schema_end = self.op(self.schema, "+", lit(16))
            self.domain.remove(self.op(self.op(out_end, "<=", self.schema), "||",
                                       self.op(schema_end, "<=", self.out)))
            self.schema_length = Word(self.terms.var("descriptorSchemaLength", 64), 5)
            self.domain.append(self.op(self.schema_length, "!=", lit(16)))
        if padded:
            alignment = self.alignment_sample
            require(alignment in (16, 32, 64), "unrecognized padding partition")
            self.align = Word(self.align.term, alignment)
            self.reg[3] = self.align
            self.start = Word(self.start.term, 48 if alignment == 16 else 64)
            self.used = self.op(self.start, "+", self.payload)
            self.after_prefix = self.op(self.start, "+", lit(width))
            self.body = self.op(self.out, "+", self.after_prefix)
            self.domain.append(self.op(self.align, ">=" if alignment == 64 else "==", lit(alignment)))

    def trace(self, symbol, pc=0):
        return super().trace(ENCODE if symbol == "_makoto_encode_prepared" else symbol, pc)

    def op(self, left, operator, right):
        if isinstance(left, Descriptor):
            require(operator == "+" and right.term.literal is not None, "nonconstant descriptor address")
            return Descriptor(left.argument, left.offset + signed(right.sample, 64))
        return super().op(left, operator, right)

    def access(self, address, size, value=None):
        if isinstance(address, Descriptor):
            require(value is None and size == 8 and address.offset in (0, 8), "invalid descriptor read")
            if address.offset == 8:
                return self.cap if address.argument == 0 else self.schema_length
            return self.out if address.argument == 0 else self.schema
        return super().access(address, size, value)

    def summarize_block(self, symbol, pc, code):
        word = code[pc]
        dest, base, index = word & 31, (word >> 5) & 31, (word >> 16) & 31
        if word & 0xFFC00000 in (0xA9800000, 0xA8C00000):
            # STP pre-index and LDP post-index save and restore opaque caller registers.
            require(base == 31, "unexpected writeback base")
            delta = 8 * signed((word >> 15) & 127, 7)
            second = (word >> 10) & 31
            if word & 0xFFC00000 == 0xA9800000:
                self.sp = Stack(self.sp.offset + delta)
                self.access(self.sp, 8, self.reg[dest])
                self.access(Stack(self.sp.offset + 8), 8, self.reg[second])
            else:
                self.reg[dest] = self.access(self.sp, 8)
                self.reg[second] = self.access(Stack(self.sp.offset + 8), 8)
                self.sp = Stack(self.sp.offset + delta)
        elif word & 0xFFC00000 == 0xA9400000 and isinstance(self.get(base, True), Descriptor):
            offset = 8 * signed((word >> 15) & 127, 7)
            ptr = self.op(self.get(base, True), "+", lit(offset))
            self.reg[dest] = self.access(ptr, 8)
            self.reg[(word >> 10) & 31] = self.access(self.op(ptr, "+", lit(8)), 8)
        elif word & 0xFFE0FC00 == 0xF8606800:
            self.reg[dest] = self.access(self.op(self.get(base), "+", self.get(index)), 8)
        elif word & 0x7FE0FC00 == 0x1AC00800:
            # The Lean goal proves the strict inequality before replacing UDIV with zero.
            left, right = self.get(base), self.get(index)
            if word >> 31 == 0:
                left, right = self.resize(left, 32), self.resize(right, 32)
            require(self.branch(self.op(left, "<", right)), "unproved division path")
            self.reg[dest] = lit(0)
        elif word & 0x7FE08000 == 0x1B008000:
            left, right = self.get(base), self.get(index)
            require(left.term.literal == 0 or right.term.literal == 0, "nonzero MSUB product")
            accumulator = self.get((word >> 10) & 31)
            self.reg[dest] = accumulator if word >> 31 else self.resize(self.resize(accumulator, 32), 64)
        else:
            return super().summarize_block(symbol, pc, code)
        self.caller_instructions += 1
        self.seen.add((symbol, pc))
        return pc + 1

    def call(self, dest):
        if not self.valid_schema:
            stubs = self.image._section("__TEXT", "__stubs")
            if stubs.addr <= dest <= stubs.addr + stubs.size - 12 and (dest - stubs.addr) % 12 == 0:
                adrp, ldr, br = words(self.image.read(dest, 12))
                name = self.image.bind_names[bound_pointer(dest, adrp, ldr)]
                require(br == 0xD61F0200 and self.image.dylibs[0] == "/usr/lib/libSystem.B.dylib",
                        "unexpected runtime import")
                if name == ("_memcpy", 1, 0):
                    out, src, length = (self.reg[i] for i in range(3))
                    self.events.append(("copy", out, src, length))
                    self.clobber()
                    self.reg[0] = out
                    return
        return super().call(dest)

    def finish(self):
        if self.valid_schema:
            return super().finish()
        self.trace(ENCODE)
        require(self.sp == Stack(0) and all(self.reg.get(i) == v for i, v in self.saved.items()),
                "schema refusal changed caller state")
        self.eq(self.reg[0], lit(0))
        events = iter(self.events)
        for i in range(self.width):
            kind, address, width, stored = next(events)
            require(kind == "store" and width == 1, "missing compact prefix")
            self.eq(address, self.op(self.op(self.out, "+", self.start), "+", lit(i)))
            byte = self.op(self.n, ">>>", lit(7 * i))
            if i + 1 < self.width:
                byte = self.op(self.op(byte, "&&&", lit(127)), "|||", lit(128))
            self.eq(self.resize(stored, 8), self.resize(byte, 8))
        if self.nonempty:
            kind, address, src, count = next(events)
            require(kind == "copy", "missing committed text bytes")
            self.eq(address, self.body)
            self.eq(src, self.src)
            self.eq(count, self.n)
        require(next(events, None) is None, "unexpected effect after schema refusal")
        return self.obligation()
