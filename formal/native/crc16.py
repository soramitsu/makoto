"""Validate Norito's ARM64 CRC16 code against CRC-16/IBM-3740.

The instruction interpreter reads little-endian A64 words from the linked
Mach-O. Each data bit is an affine form over GF(2), represented by its exact
coefficient bitmap. Bit zero is the constant term. Equality of forms proves
equality on all possible assignments of the input bits. Table lookup and
PMULL are accepted only when they define affine maps in their input operands.
"""
from dataclasses import dataclass
from core_binding import binding_digest
import json
import struct
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition, text):
    if not condition:
        raise VerificationError(text)


def zext(value, width):
    if isinstance(value, int):
        return tuple((value >> i) & 1 for i in range(width))
    require(isinstance(value, tuple), "expected polynomial bits")
    return (value + (0,) * width)[:width]


def literal(bits):
    require(all(i in (0, 1) for i in bits), "expected constant bits")
    return sum(i << n for n, i in enumerate(bits))


def inputs(start, length):
    return tuple(1 << (1 + start + i) for i in range(length))


def xor(a, b):
    require(len(a) == len(b), "unequal register widths")
    return tuple(x ^ y for x, y in zip(a, b))


def bit_crc(state, wire):
    """Independent MSB-first bit recurrence, taking little-endian bytes."""
    require(len(state) == 16 and len(wire) % 8 == 0, "invalid CRC operand")
    for pos in range(0, len(wire), 8):
        state = xor(state, (0,) * 8 + wire[pos:pos+8])
        for _ in range(8):
            carry = state[15]
            state = tuple((state[i-1] if i else 0) ^ (carry if (0x1021 >> i) & 1 else 0)
                          for i in range(16))
    return state


def byte_reverse(bits):
    return tuple(bit for offset in range(len(bits) - 8, -1, -8) for bit in bits[offset:offset+8])


def pmull(a, b):
    multiplier = literal(b)
    product = [0] * 128
    for j in range(64):
        if (multiplier >> j) & 1:
            for i, x in enumerate(a):
                product[i+j] ^= x
    return tuple(product)


class Table:
    """Authenticate the four read-only maps and lift arbitrary byte indices."""
    def __init__(self, address, data):
        self.address = address
        words = struct.unpack("<1024H", data)
        self.columns = []
        for row in range(4):
            values = words[256*row:256*(row+1)]
            columns = [values[1 << i] for i in range(8)]
            for i, value in enumerate(values):
                reconstructed = 0
                for j, column in enumerate(columns):
                    if i & (1 << j):
                        reconstructed ^= column
                require(value == reconstructed, "nonlinear constant table")
            self.columns.append(columns)

    def load(self, address, index):
        delta = address - self.address
        require(delta in (0, 512, 1024, 1536), "table address outside audited rows")
        require(not any(index[8:]), "unbounded table index")
        answer = [0] * 16
        for k, form in enumerate(index[:8]):
            column = self.columns[delta // 512][k]
            for j in range(16):
                if column & (1 << j):
                    answer[j] ^= form
        return tuple(answer)


@dataclass(frozen=True)
class Offset:
    # Non-wrapping offset from a parameter or pointer, under the ABI bounds.
    name: str
    delta: int = 0


@dataclass(frozen=True)
class Indexed:
    base: int
    index: tuple


def add(value, n):
    if isinstance(value, Offset):
        return Offset(value.name, value.delta + n)
    if isinstance(value, Indexed):
        return Indexed(value.base + n, value.index)
    require(isinstance(value, int), "unproved pointer addition")
    return value + n


def signed(n, width):
    return n - (1 << width) if n >> (width-1) else n


def logic_mask(op):
    width = 64 if op >> 31 else 32
    n = (op >> 22) & 1
    s = (op >> 10) & 63
    r = (op >> 16) & 63
    length = ((n << 6) | (~s & 63)).bit_length() - 1
    require(length >= 1 and (width == 64 or n == 0), "reserved logical immediate")
    size = 1 << length
    end = s & (size-1)
    require(end < size-1, "reserved logical mask")
    run = (1 << (end+1)) - 1
    rotation = r & (size-1)
    elem = ((run >> rotation) | (run << (size-rotation))) & ((1 << size)-1)
    return sum(elem << i for i in range(0, width, size))


class State:
    def __init__(self, table, data=()):
        self.table = table
        self.data = data
        self.x = {}
        self.v = {}
        self.flags = None
        self.jump = None

    def read(self, address, size):
        if address == Offset("desc"):
            require(size == 8, "invalid read of descriptor address")
            return Offset("data")
        if address == Offset("desc", 8):
            require(size == 8, "invalid read of descriptor length")
            return Offset("len")
        if isinstance(address, Indexed):
            require(size == 2, "table read width")
            return self.table.load(address.base, address.index)
        require(isinstance(address, Offset) and address.name == "data", "unclassified memory read")
        start = address.delta * 8
        require(start >= 0 and start + size*8 <= len(self.data), "input read outside current block")
        return self.data[start:start+size*8]

    def address_index(self, base, reg, w):
        require(isinstance(base, int), "indexed load must use the read-only table")
        return Indexed(base, zext(reg, w))

    def step(self, op, pc):
        rd, rn, rm = op & 31, (op >> 5) & 31, (op >> 16) & 31
        # Only the caller-saved scratch registers below and return x0 are used
        # by this routine. The frame prologue/epilogue are checked separately.
        write = lambda value: self.x.__setitem__(rd, value)
        imm = (op >> 10) & 4095
        high = op & 0xffc00000
        if high in (0x91000000, 0xd1000000, 0xf1000000):
            require(rd != 31 or high == 0xf1000000, "unexpected write to SP")
            a = self.x[rn]
            if high == 0xf1000000:
                self.flags = a, imm
            if rd != 31:
                write(add(a, imm if high == 0x91000000 else -imm))
        elif op == 0xeb08003f:  # SUBS XZR, X1, X8
            self.flags = self.x[1], self.x[8]
        elif op & 0xff000010 == 0x54000000:  # B.cond
            cond = op & 15
            require(cond in (1, 3, 8) and self.flags is not None, "unsupported branch condition")
            self.jump = (("ne" if cond == 1 else "lo" if cond == 3 else "hi"), *self.flags,
                         pc + 4 * signed((op >> 5) & 0x7ffff, 19))
        elif op & 0xff000000 == 0xb4000000:
            self.jump = ("eq", self.x[rd], 0, pc + 4*signed((op >> 5) & 0x7ffff, 19))
        elif op & 0xfc000000 == 0x14000000:
            self.jump = ("always", pc + 4*signed(op & 0x3ffffff, 26))
        elif high in (0xf9400000, 0xfd400000, 0x39400000, 0x79400000):
            size = {0xf9400000:8, 0xfd400000:8, 0x39400000:1, 0x79400000:2}[high]
            value = self.read(add(self.x[rn], imm*size), size)
            if high == 0xfd400000:
                self.v[rd] = zext(value, 128)
            else:
                write(value)
        elif op & 0xffe00c00 in (0x38400400, 0x3cc00400):
            width = 1 if (op >> 24) == 0x38 else 16
            address = self.x[rn]
            value = self.read(address, width)
            self.x[rn] = add(address, signed((op >> 12) & 511, 9))
            if width == 1:
                require(rd != rn, "unpredictable writeback overlap")
                write(value)
            else:
                self.v[rd] = value
        elif op & 0xffe0fc00 in (0x78607800, 0x78605800):  # LDRH indexed, scale 1
            width = 64 if op & (1 << 13) else 32
            addr = self.address_index(self.x[rn], self.x[rm], width)
            write(self.read(addr, 2))
        elif op & 0xffe0fc00 in (0x8b204400, 0x8b000400):
            width = 32 if op & (1 << 21) else 64
            write(self.address_index(self.x[rn], self.x[rm], width))
        elif op & 0x9f000000 == 0x90000000:
            offset = signed((((op >> 5) & 0x7ffff) << 2) | ((op >> 29) & 3), 21)
            write((pc & ~4095) + offset * 4096)
        elif op & 0xffe00000 == 0x52800000:  # MOVZ Wd, #imm16
            write((op >> 5) & 65535)
        elif op & 0xff800000 in (0x12000000, 0xd2000000):
            width = 64 if op >> 31 else 32
            value = zext(self.x[rn], width)
            mask = zext(logic_mask(op), width)
            if width == 64:
                write(xor(value, mask))
            else:
                write(tuple(bit if flag else 0 for bit, flag in zip(value, mask)))
        elif op & 0xff200000 == 0x4a000000:  # EOR Wd, Wn, Wm, shift
            shift, count = (op >> 22) & 3, (op >> 10) & 63
            require(shift < 2 and count < 32, "unsupported 32-bit EOR shift")
            value = zext(self.x[rm], 32)
            value = ((0,)*count + value)[:32] if shift == 0 else zext(value[count:], 32)
            write(xor(zext(self.x[rn], 32), value))
        elif op & 0xfffffc00 == 0x4e181c00:  # INS Vd.D[1], Xn
            self.v[rd] = self.v[rd][:64] + zext(self.x[rn], 64)
        elif op & 0xfffffc00 == 0x9e670000:  # FMOV Dd, Xn
            self.v[rd] = zext(zext(self.x[rn], 64), 128)
        elif op & 0xfffffc00 == 0x4e080c00:  # DUP Vd.2D, Xn
            self.v[rd] = zext(self.x[rn], 64) * 2
        elif op & 0xfffffc00 == 0x4e200800:  # REV64 Vd.16B, Vn.16B
            src = self.v[rn]
            self.v[rd] = byte_reverse(src[:64]) + byte_reverse(src[64:])
        elif op & 0xffe08400 == 0x6e000000:  # EXT Vd.16B, Vn.16B, Vm.16B, imm
            offset = ((op >> 11) & 15)*8
            self.v[rd] = (self.v[rn] + self.v[rm])[offset:offset+128]
        elif op & 0xbfe0fc00 == 0x0ee0e000:  # PMULL or PMULL2, 64-bit operands
            start = 64 if op & (1 << 30) else 0
            self.v[rd] = pmull(self.v[rn][start:start+64], self.v[rm][start:start+64])
        elif op & 0xffe0fc00 == 0x6e201c00:  # EOR Vd.16B, Vn.16B, Vm.16B
            self.v[rd] = xor(self.v[rn], self.v[rm])
        elif op & 0xffe0fc00 == 0x0e003c00:  # UMOV Wd, Vn.<T>[idx]
            imm5 = (op >> 16) & 31
            least = (imm5 & -imm5)
            require(least in (1, 2, 4), "invalid UMOV element")
            size = 8*least
            i = (imm5 // (2*least))*size
            write(self.v[rn][i:i+size])
        else:
            raise VerificationError(f"unmodeled AArch64 instruction 0x{op:08x} at 0x{pc:x}")


N = Offset("remaining")
DATA = Offset("data")
LEN = Offset("len")


class Prefix:
    """Cutpoints are offsets into the current compiler's checked function.

    The offsets suggest an invariant. Every instruction between adjacent
    cutpoints must satisfy the transfer, including its NZCV test and actual
    branch address. Unknown instruction schedules fail closed.
    """
    def __init__(self, address, code, table, release=False):
        self.address = address
        self.release = release
        self.accumulator = 10 if release else 11
        self.code = code
        self.table = table
        self.seen = set()

    def run(self, start, end, s, jump=None):
        # The release backend schedules the same polynomial and tail cutpoints
        # after an out-of-contract path. Always decode at the actual linked PC.
        if self.release:
            start, end = start + 0xc4, end + 0xc4
            if jump:
                jump = (*jump[:-1],jump[-1]+0xc4)
        require(end <= len(self.code), "cutpoint outside function")
        for pos in range(start, end, 4):
            require(s.jump is None, "unexpected control transfer")
            op, = struct.unpack_from("<I", self.code, pos)
            try:
                s.step(op, self.address + pos)
            except KeyError as e:
                raise VerificationError(f"unproved live-in at offset 0x{pos:x}") from e
            self.seen.add(pos)
        if jump:
            jump = (*jump[:-1], jump[-1] + self.address)
        require(s.jump == jump, f"incorrect edge at 0x{end-4:x}: {s.jump} vs {jump}")
        s.jump = None
        for r in range(19, 32):
            require(r not in s.x, "unexpected write to preserved, link or stack register")
        require(not any(r in s.v for r in range(8, 16)), "unexpected preserved SIMD clobber")
        return s

    def literal_words(self, pos, words):
        for i, word in enumerate(words):
            off = pos + 4*i
            require(struct.unpack_from("<I", self.code, off)[0] == word, f"ABI instruction at 0x{off:x}")
            self.seen.add(off)

    def chunk(self, start, end, data_reg, rem_reg, table_reg, size, jump):
        # Unconstrained high 16 bits allow the single-byte update to leave
        # arbitrary data in the high half of W11 between iterations.
        state = inputs(0, 32)
        data = inputs(32, size*8)
        s = State(self.table, data)
        s.x = {self.accumulator: state, table_reg: self.table.address, data_reg: DATA, rem_reg: N}
        self.run(start, end, s, jump)
        require(zext(s.x[self.accumulator], 16) == bit_crc(state[:16], data), "wrong table CRC transition")
        require(s.x[data_reg] == add(DATA, size) and s.x[rem_reg] == add(N, -size),
                "incorrect pointer or count advance")
        require(s.x[table_reg] == self.table.address, "clobbered table address")

    def check(self):
        cursor = 11 if self.release else 10
        accumulator = self.accumulator
        tables = 11 if self.release else 10
        # STP X29,X30,[SP,#-16]!; MOV X29,SP. The only stores on a valid
        # execution are these two saved registers in the private stack frame.
        if self.release:
            # LDP pointer,length; CMP n,length; B.LS selects the valid span.
            # The polynomial loop can therefore read the n bytes at X11.
            self.literal_words(0,[0xa940200b,0xeb08003f,0x540006a9])
            self.literal_words(0xdc,[0xf101003f,0x54000ee3])
        else:
            self.literal_words(0, [0xa9bf7bfd, 0x910003fd])
            s = State(self.table)
            s.x = {0: Offset("desc"), 1: N}
            self.run(8, 0x14, s, ("hi", N, LEN, 0x298))
            require(s.x[0] == Offset("desc") and s.x[1] == N, "descriptor or end clobbered")
            self.run(0x14, 0x20, s, ("lo", N, 64, 0x1f8))
            require(s.x[cursor] == DATA and s.x[1] == N, "incorrect entry values")
        # Long case, first 16 bytes. The invariant relates V0 to the CRC
        # after the consumed input: its 16 big-endian bytes have the same
        # remainder from zero. Check the injected initial remainder.
        data = inputs(0, 128)
        s = State(self.table, data)
        s.x = {1: N, cursor: DATA}
        self.run(0x20, 0x4c, s)
        require(bit_crc(zext(0,16), byte_reverse(s.v[0])) == bit_crc(zext(0xffff,16), data),
                "hardware seed or initial wire byte order")
        require(s.x[8] == add(DATA,16) and s.x[9] == add(N,-16), "incorrect initial block advance")
        constants = {i:s.v[i] for i in (1,2)}

        # The loop transfer holds for every accumulator and every subsequent
        # 16-byte block. The preserved coefficients permit arbitrary repetition.
        old = inputs(0, 128)
        data = inputs(128, 128)
        s = State(self.table, data)
        s.x = {8: DATA, 9: N}
        s.v = {0: old, **constants}
        self.run(0x4c, 0x74, s, ("hi", add(N,-16), 15, 0x4c))
        previous = bit_crc(zext(0,16), byte_reverse(old))
        require(bit_crc(zext(0,16), byte_reverse(s.v[0])) == bit_crc(previous, data),
                "PMULL accumulator fails the CRC recurrence")
        require(s.x[8] == add(DATA,16) and s.x[9] == add(N,-16), "incorrect block advance")
        require(all(s.v[r] == val for r,val in constants.items()), "clobbered fold multiplier")

        # Convert all 128 accumulator bits to the scalar remainder. Input data
        # is empty here: the transfer must perform only immutable table reads.
        s = State(self.table)
        s.x = {8: DATA, 9: N}
        s.v = {0: old}
        self.run(0x74, 0x17c, s, ("lo", N, 4, 0x1d4))
        require(zext(s.x[self.accumulator],16) == previous and s.x[tables] == self.table.address,
                "hardware final reduction or table base")
        require(s.x[8] == DATA and s.x[9] == N, "hardware tail cursor clobbered")

        # Short case starts with the scalar seed, including length zero.
        s = State(self.table)
        s.x = {cursor: DATA, 1: N}
        self.run(0x1f8, 0x204, s, ("lo", N, 4, 0x264))
        require(zext(s.x[self.accumulator], 16) == zext(0xffff,16) and s.x[cursor] == DATA and s.x[1] == N,
                "wrong scalar initial state")

        crc = inputs(0,32)
        for start,end in [(0x204,0x20c),(0x268,0x270)]:
            s = State(self.table)
            s.x = {1:N, cursor:DATA, accumulator:crc}
            self.run(start, end, s)
            require(s.x == {1:N, cursor:DATA, accumulator:crc, 8:self.table.address}, "wrong scalar table base")
        for start, end, ptr, rem, table in [(0x17c,0x1d4,8,9,tables),(0x20c,0x264,cursor,1,8)]:
            self.chunk(start, end, ptr, rem, table, 4, ("hi", add(N,-4), 3, start))
        for start, ptr, rem, table in [(0x1d4,8,9,tables),(0x264,cursor,1,8)]:
            s = State(self.table)
            s.x = {ptr: DATA, rem:N, accumulator:crc}
            if start == 0x1d4:
                s.x[table] = self.table.address
            before = dict(s.x)
            self.run(start, start+4, s, ("eq", N, 0, 0x28c))
            require(s.x == before, "zero-length tail changes live state")
        for start,end,ptr,rem,table in [(0x1d8,0x1f4,8,9,tables),(0x270,0x28c,cursor,1,8)]:
            # SUBS uses pre-subtraction operands for the NZCV result.
            self.chunk(start,end,ptr,rem,table,1,("ne", N, 1, start))
        s = State(self.table)
        s.x = {accumulator:crc}
        self.run(0x1f4, 0x1f8, s, ("always",0x28c))
        require(s.x[self.accumulator] == crc, "tail jump clobbers result")
        self.run(0x28c,0x290,s)
        require(zext(s.x[0],64) == zext(crc[:16],64), "incorrect return word")
        # LDP X29,X30,[SP],#16; RET X30.
        if self.release:
            self.literal_words(0x354,[0xd65f03c0])
            reachable = {0,4,8} | set(range(0xdc,0x358,4))
        else:
            self.literal_words(0x290,[0xa8c17bfd,0xd65f03c0])
            reachable = set(range(0,0x298,4))
        require(self.seen == reachable, "uncovered instruction on the success path")
        return len(self.seen)


def checksum_wrapper(address, code, callee):
    """Discharge the small ABI wrapper by decoding its fixed stack operations."""
    # SP -= 32; save caller FP/LR at SP+16. Copy the exact 16-byte slice
    # descriptor (pointer then length) into the first 16 private stack bytes.
    # The call receives (&copy, copy.len). Its frame grows below ours. The
    # final LDP and ADD restore FP/LR and SP and preserve the callee's X0.
    before = [0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0,0xf94007e1,0x910003e0]
    after = [0xa9417bfd,0x910083ff,0xd65f03c0]
    require(len(code) == 44, "unexpected checksum ABI wrapper size")
    words = struct.unpack("<11I", code)
    require(list(words[:7]) == before and list(words[8:]) == after, "unsupported checksum ABI wrapper")
    bl = words[7]
    require(bl >> 26 == 0b100101 and address + 28 + 4*signed(bl & 0x3ffffff,26) == callee,
            "checksum calls an unverified target")
    return len(words)


def run(image, core, *, release=False):
    """Check the two typed functions and their actual table in one image."""
    # Pin the audited source meaning, including the exact in-package recursive
    # Ukehi contract, precondition and both function bodies, independently of
    # filenames in the native symbol table.
    part = {k:[f for f in core[k] if f["name"]["module"] == "literal" and f["name"]["name"] in names]
            for k,names in (("fns",("prefix_crc","checksum")),("spec_fns",("bits","crc")))}
    require(binding_digest(core, part) == "d49a2340878fcee373661d5b7318f11a17528f8cf418b932a60cd1b58a4625c9",
            "review the changed Core CRC functions and generated contract")
    ids = {f["name"]["name"]:i for i,f in enumerate(core["fns"]) if f["name"]["module"] == "literal"}
    entries = image.core_entries(core)
    addr, code = entries[ids["prefix_crc"]]
    location = image.address("_mk_ccitt_table")
    require(any(s.segment == "__TEXT" and s.name == "__const" and s.addr <= location
                and location+2048 <= s.addr+s.size for s in image.sections),
            "the checksum table must be in immutable constant data")
    table = Table(location, image.read(location,2048))
    count = Prefix(addr,code,table,release=release).check()
    wrapper, body = entries[ids["checksum"]]
    if release:
        load, tail = struct.unpack("<II",body)
        require(load == 0xf9400401 and tail >> 26 == 5 and
                wrapper+4+4*signed(tail & 0x3ffffff,26) == addr,"wrong release checksum tail")
        n = 2
    else:
        n = checksum_wrapper(wrapper,body,addr)
    return {"prefix_crc": count, "checksum": n}


if __name__ == "__main__":
    import argparse
    from macho import Image
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    args = p.parse_args()
    counts = run(Image(args.artifact), json.loads(args.core.read_bytes()))
    print("Verified literal::prefix_crc and literal::checksum on their full valid input domain.")
    print(f"{counts['prefix_crc']} reachable ARM64 instructions in prefix_crc, "
          f"{counts['checksum']} in its wrapper, 1024 table entries.")
