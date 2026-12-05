"""Decode and symbolically execute a bounded fragment of little-endian AArch64."""

import struct

from core_expr import Term, Unsupported, boolean, num
from core_memory import DataPointer, ResultPointer, Slice, store_result
from core_source import Object
from core_stack import StackPointer, stack_read, stack_step


def signed(value, bits):
    return value - (1 << bits) if value & (1 << (bits - 1)) else value


def logical_mask(bits, n, r, s):
    length = ((n << 6) | ((~s) & 63)).bit_length() - 1
    if length < 1 or (bits == 32 and n):
        raise Unsupported("reserved logical immediate")
    elem = 1 << length
    levels = elem - 1
    if (s & levels) == levels:
        raise Unsupported("reserved all-ones logical immediate")
    ones = (1 << ((s & levels) + 1)) - 1
    rot = r & levels
    pattern = ((ones >> rot) | (ones << (elem - rot))) & ((1 << elem) - 1)
    return sum(pattern << i for i in range(0, bits, elem))


def run(
    code, inputs, t, domain, result_bits, unit, address, image, option=None, calls=None, observe_unit=False,
    record_return=None, record_slice_store=None,
):
    if len(code) % 4:
        raise Unsupported("unaligned instruction stream")
    words = [w for (w,) in struct.iter_unpack("<I", code)]
    paths, rejected = [], set()

    def execute(pc, regs, flags, frame, guard, counts):
        # Scratch registers, including flags on entry, have arbitrary values.
        def get(r, bits):
            if r == 31:
                return num(0, bits)
            if r >= 18 and not (-3 in regs and 19 <= r < 30):
                raise Unsupported("reserved or callee-saved register")
            if r not in regs:
                regs[r] = t.var(f"scratch{r}", 64)
            if not isinstance(regs[r], Term):
                raise Unsupported("object pointer arithmetic")
            return t.resize(regs[r], bits)

        def put(r, val):
            if 18 <= r < 31 and not (-3 in regs and 19 <= r < 30):
                raise Unsupported("reserved or callee-saved register write")
            if r != 31:
                regs[r] = t.resize(val, 64)

        def load(rn, off, size):
            obj = regs.get(rn)
            if not isinstance(obj, Object) or off not in obj.fields:
                raise Unsupported("unmapped memory read")
            val = obj.fields[off]
            if size != max(8, val.width):
                raise Unsupported("cross-field or partial-field read")
            return t.resize(val, size)

        def compare(a, b, sub):
            out = t.op(a, "-" if sub else "+", b)
            n = t.bind(f"BitVec.msb {out.name}", 0)
            z = t.op(a, "==", b) if sub else t.op(out, "==", num(0, a.width))
            c = t.op(a, ">=", b) if sub else t.op(out, "<", a)
            sa = t.bind(f"BitVec.msb {a.name}", 0)
            sb = t.bind(f"BitVec.msb {b.name}", 0)
            v = t.both(t.op(sa, "!=" if sub else "==", sb), t.op(sa, "!=", n))
            return out, (n, z, c, v)

        def cond(c):
            n, z, carry, v = flags
            p = (
                z,
                carry,
                n,
                v,
                t.both(carry, t.no(z)),
                t.op(n, "==", v),
                t.both(t.no(z), t.op(n, "==", v)),
                boolean(True),
            )[c // 2]
            return t.no(p) if c & 1 and c != 15 else p

        def shift(a, kind, amt):
            if kind not in (0, 1) or amt >= a.width:
                raise Unsupported("unsupported or reserved shifted operand")
            if not amt:
                return a
            return t.op(a, "<<<" if kind == 0 else ">>>", num(amt, a.width))

        def observe_store(offset, count):
            # Report the path before this memory access introduces any in-bounds guard.
            if record_slice_store is not None:
                record_slice_store(address + 4*pc, guard, offset, count, regs[-1].length)

        while True:
            if guard.literal == 0:
                return
            if not 0 <= pc < len(words):
                raise Unsupported("branch or fallthrough outside function")
            counts[pc] = counts.get(pc, 0) + 1
            if counts[pc] > 11:
                raise Unsupported("machine loop bound")
            w = words[pc]
            bits = 64 if w >> 31 else 32
            rd, rn, rm = w & 31, w >> 5 & 31, w >> 16 & 31
            if w == 0xD65F03C0:  # RET X30
                if frame or -3 in regs:
                    raise Unsupported("unrestored frame")
                value = (
                    option.native(t, regs, get) if option else num(0, 1) if unit else get(0, result_bits)
                )
                if observe_unit:
                    byte = regs[-1].read(t, t.var("observe", 64))
                    value = (
                        t.bind(f"{value.name} ++ {byte.name}", value.width + 8)
                        if option is not None
                        else byte
                    )
                if record_return is not None:
                    record_return(guard, counts)
                paths.append((guard, value))
                return
            if frame and w & 0xFFC003FF == 0xD10003FF:
                raise Unsupported("stack frame nested in saved FP/LR pair")
            if calls is not None and hasattr(calls, "step") and calls.step(w, regs, get, put):
                pc += 1
                continue
            if stack_step(w, regs, t, get, put):
                pc += 1
                continue
            if calls is not None and w & 0xFC000000 == 0x94000000:
                destination = address + 4 * (pc + signed(w & 0x3FFFFFF, 26))
                guard = t.both(guard, calls.invoke(destination, regs, get))
                flags = tuple(t.truth(t.var(f"call{calls.invocations}flag{j}", 1)) for j in range(4))
                pc += 1
                continue
            if w == 0x3CC083E0 and -3 in regs:  # LDUR Q0,[SP,#8]
                regs.pop(-4, None)
                regs[-6] = stack_read(t, regs, 8, 128)
                pc += 1
                continue
            if w == 0x0E040D01:  # DUP V1.2S,W8; upper 64 bits are cleared
                lane = get(8, 32)
                pair = t.bind(f"{lane.name} ++ {lane.name}", 64)
                regs[-7] = t.resize(pair, 128)
                pc += 1
                continue
            if w in (0x2F20A421, 0x4F7F5421, 0x4EE0A821) and -7 in regs:
                # USHLL .2D,.2S,#0 / SHL .2D,#63 / CMLT .2D,#0
                bits = 32 if w == 0x2F20A421 else 64
                lanes = []
                for j in (0, 1):
                    v = t.bind(f"BitVec.extractLsb' {bits * j} {bits} {regs[-7].name}", bits)
                    if w == 0x2F20A421:
                        lane = t.resize(v, 64)
                    elif w == 0x4F7F5421:
                        lane = t.op(v, "<<<", num(63, 64))
                    else:
                        lane = t.select(t.bind(f"BitVec.msb {v.name}", 0), num(-1, 64), num(0, 64))
                    lanes.append(lane)
                regs[-7] = t.bind(f"{lanes[1].name} ++ {lanes[0].name}", 128)
                pc += 1
                continue
            if w == 0x4E201C20 and -7 in regs and -6 in regs:  # AND V0.16B,V1.16B,V0.16B
                regs[-6] = t.op(regs[-7], "&&&", regs[-6])
                pc += 1
                continue
            if w == 0x3C808260 and -6 in regs:  # STUR Q0,[X19,#8]
                store_result(t, regs, 19, 8, regs[-6])
                pc += 1
                continue
            if w == 0x6F00E400:  # MOVI V0.2D,#0
                regs.pop(-4, None)
                regs[-6] = num(0, 128)
                pc += 1
                continue
            if w & 0xFFC07FFF == 0xAD000100 and -6 in regs:  # STP Q0,Q0,[X8,#off]
                off = signed(w >> 15 & 127, 7) * 16
                store_result(t, regs, 8, off, regs[-6])
                store_result(t, regs, 8, off + 16, regs[-6])
                pc += 1
                continue
            if w & 0x7F800000 == 0x33000000 and (w >> 22 & 1) == (w >> 31):
                r, s = w >> 16 & 63, w >> 10 & 63
                if max(r, s) >= bits:
                    raise Unsupported("reserved bitfield insertion")
                if r <= s:
                    mask = (1 << (s - r + 1)) - 1
                    a = t.op(shift(get(rn, bits), 1, r), "&&&", num(mask, bits))
                else:
                    lsb = bits - r
                    mask = ((1 << (s + 1)) - 1) << lsb
                    a = t.op(shift(get(rn, bits), 0, lsb), "&&&", num(mask, bits))
                b = t.op(get(rd, bits), "&&&", num(~mask, bits))
                put(rd, t.op(a, "|||", b))
                pc += 1
                continue
            if (w & 0xFFE0FFE0) == 0xAA0003E0 and isinstance(
                regs.get(rm), (Slice, DataPointer, ResultPointer, Object)
            ):
                if rd >= 18:
                    raise Unsupported("pointer move destination")
                regs[rd] = regs[rm]
            elif (w & 0xFF800000) in (0x91000000, 0xD1000000) and isinstance(regs.get(rn), DataPointer):
                if rd >= 18:
                    raise Unsupported("pointer immediate destination")
                disp = ((w >> 10) & 4095) << (12 if w >> 22 & 1 else 0)
                regs[rd] = DataPointer(t.op(regs[rn].offset, "-" if w >> 30 & 1 else "+", num(disp, 64)))
            elif (w & 0xFFE0FC00) == 0x8B000000 and (
                isinstance(regs.get(rm), DataPointer) or isinstance(regs.get(rn), DataPointer)
            ):
                if rd >= 18:
                    raise Unsupported("pointer addition destination")
                ptr, index = (rm, rn) if isinstance(regs.get(rm), DataPointer) else (rn, rm)
                regs[rd] = DataPointer(t.op(get(index, 64), "+", regs[ptr].offset))
            elif w == 0xA9BF7BFD and frame == 0:  # save FP and LR on a private ABI stack
                frame = 1
            elif w == 0x910003FD and frame == 1:  # mov fp,sp
                frame = 2
            elif w == 0xA8C17BFD and frame in (1, 2):
                frame = 0
            elif w & 0x7C000000 == 0x14000000:
                if w >> 31:
                    raise Unsupported("call")
                pc += signed(w & 0x3FFFFFF, 26)
                continue
            elif w & 0xFF000010 == 0x54000000 or w & 0x7E000000 == 0x34000000:
                target = pc + signed((w >> 5) & 0x7FFFF, 19)
                if w & 0xFF000010 == 0x54000000:
                    take = cond(w & 15)
                else:
                    take = t.truth(get(rd, bits))
                    if not (w >> 24 & 1):
                        take = t.no(take)
                walk(target, regs.copy(), flags, frame, t.both(guard, take), counts.copy())
                guard = t.both(guard, t.no(take))
            elif w & 0x7E000000 == 0x36000000:  # TBZ/TBNZ
                bit = ((w >> 31) << 5) | ((w >> 19) & 31)
                take = t.truth(t.op(get(rd, bits), "&&&", num(1 << bit, bits)))
                if not (w >> 24 & 1):
                    take = t.no(take)
                target = pc + signed((w >> 5) & 0x3FFF, 14)
                walk(target, regs.copy(), flags, frame, t.both(guard, take), counts.copy())
                guard = t.both(guard, t.no(take))
            elif w & 0x9F000000 == 0x90000000:
                if rd >= 18:
                    raise Unsupported("ADRP register")
                imm = ((w >> 5 & 0x7FFFF) << 2) | (w >> 29 & 3)
                regs[rd] = ((address + 4 * pc) & ~4095) + signed(imm, 21) * 4096
            elif w & 0xFFC00000 == 0x91000000 and isinstance(regs.get(rn), int):
                if rd >= 18:
                    raise Unsupported("address result register")
                regs[rd] = regs[rn] + (w >> 10 & 4095)
            elif w & 0xFFE0FC00 == 0xF8607800 and isinstance(regs.get(rn), int):
                # Accept only this bounded table window. The return-coverage theorem
                # proves underflow/overflow and inputs indexing beyond it unreachable.
                raw = image.read(regs[rn], 16 * 8)
                idx = get(rm, 64)
                guard = t.both(guard, t.op(idx, "<", num(16, 64)))
                table = [num(word, 64) for (word,) in struct.iter_unpack("<Q", raw)]
                val = table[0]
                for j, item in enumerate(table[1:], 1):
                    val = t.select(t.op(idx, "==", num(j, 64)), item, val)
                put(rd, val)
            elif w & 0x1F800000 == 0x12800000:
                opc, hw = w >> 29 & 3, w >> 21 & 3
                if opc not in (0, 2, 3) or (bits == 32 and hw > 1):
                    raise Unsupported("reserved wide immediate")
                val = ((w >> 5) & 65535) << (hw * 16)
                if opc == 3:
                    old = t.op(get(rd, bits), "&&&", num(~(65535 << (hw * 16)), bits))
                    put(rd, t.op(old, "|||", num(val, bits)))
                else:
                    put(rd, num(~val if opc == 0 else val, bits))
            elif (w & 0xdfe0fc00 == 0xcb000000 and isinstance(regs.get(rn), StackPointer)
                  and isinstance(regs.get(rm), StackPointer) and -3 in regs):
                # Both pointers belong to the same valid nonwrapping private frame.
                # Subtraction cancels the base. The signed overflow flag can still
                # depend on its address if the interval crosses the sign bit.
                left, right = regs[rn].offset, regs[rm].offset
                if not (0 <= left <= len(regs[-3]) and 0 <= right <= len(regs[-3])):
                    raise Unsupported("stack pointer comparison outside private frame")
                result = num(left-right,64)
                if w >> 29 & 1:
                    base = t.var("privateStackBase",64)
                    lhs, rhs = (t.op(base,"+",num(k,64)) for k in (left,right))
                    _, (_, _, _, overflow) = compare(lhs,rhs,True)
                    flags = (boolean(left < right), boolean(left == right), boolean(left >= right), overflow)
                put(rd,result)
            elif w & 0x1F800000 == 0x11000000 or w & 0x1F000000 == 0x0B000000:
                immediate = w & 0x1F800000 == 0x11000000
                sets, sub = bool(w >> 29 & 1), bool(w >> 30 & 1)
                if immediate:
                    if rn == 31 or (rd == 31 and not sets):
                        raise Unsupported("SP arithmetic")
                    b = num(((w >> 10) & 4095) << (12 if w >> 22 & 1 else 0), bits)
                elif w >> 21 & 1:
                    option_code = w >> 13 & 7
                    amount = w >> 10 & 7
                    if (w >> 22) & 3 or rn == 31 or (rd == 31 and not sets) or amount > 4:
                        raise Unsupported("extended operand or SP")
                    narrow = min((8, 16, 32, 64)[option_code & 3], bits)
                    b = shift(t.extend(get(rm, narrow), bits, option_code >= 4), 0, amount)
                else:
                    b = shift(get(rm, bits), w >> 22 & 3, w >> 10 & 63)
                a = get(rn, bits)
                if sets:
                    out, flags = compare(a, b, sub)
                else:
                    out = t.op(a, "-" if sub else "+", b)
                put(rd, out)
            elif w & 0x1F800000 == 0x12000000 or w & 0x1F000000 == 0x0A000000:
                opc = w >> 29 & 3
                if w & 0x1F800000 == 0x12000000:
                    if rd == 31 and opc != 3:
                        raise Unsupported("logical immediate to SP")
                    b = num(logical_mask(bits, w >> 22 & 1, w >> 16 & 63, w >> 10 & 63), bits)
                else:
                    b = shift(get(rm, bits), w >> 22 & 3, w >> 10 & 63)
                    if w >> 21 & 1:
                        b = t.bind(f"~~~{b.name}", bits)
                out = t.op(get(rn, bits), ("&&&", "|||", "^^^", "&&&")[opc], b)
                if opc == 3:
                    flags = (
                        t.bind(f"BitVec.msb {out.name}", 0),
                        t.op(out, "==", num(0, bits)),
                        boolean(False),
                        boolean(False),
                    )
                put(rd, out)
            elif w & 0x3FE00410 == 0x3A400000:
                take = cond(w >> 12 & 15)
                b = num(rm, bits) if w >> 11 & 1 else get(rm, bits)
                _, new = compare(get(rn, bits), b, bool(w >> 30 & 1))
                flags = tuple(t.select(take, f, boolean(w & (1 << j))) for f, j in zip(new, (3, 2, 1, 0)))
            elif w & 0xFFE00C00 == 0x9A800000 and isinstance(regs.get(rn), StackPointer) and isinstance(regs.get(rm), StackPointer):
                take = cond(w >> 12 & 15)
                if take.literal is None or rd in (18, 30, 31) or -3 not in regs:
                    raise Unsupported("conditional private pointer select")
                regs[rd] = regs[rn if take.literal else rm]
            elif w & 0x3FE00800 == 0x1A800000:
                b = get(rm, bits)
                if w >> 30 & 1:
                    b = t.bind(f"~~~{b.name}", bits)
                if w >> 10 & 1:
                    b = t.op(b, "+", num(1, bits))
                put(rd, t.select(cond(w >> 12 & 15), get(rn, bits), b))
            elif w & 0x7FE0FC00 == 0x1AC00800:  # UDIV
                # In clamped indexing Clang sometimes computes the remainder before
                # selecting the in-bounds index. Lift this speculative computation
                # on the domain of BitVec.udiv_eq_zero_iff_eq_zero_or_lt. The
                # return-coverage theorem discharges all skipped nonzero quotients
                # and bounds-fallback blocks on defined inputs.
                selects = False
                for following in words[pc + 1 : pc + 5]:
                    if following & 0x3FE00800 == 0x1A800000:
                        selects = True
                        break
                    if following & 0x1C000000 == 0x14000000:
                        break
                if not selects:
                    raise Unsupported("non-speculative UDIV")
                a, b = get(rn, bits), get(rm, bits)
                guard = t.both(guard, t.either(t.op(a, "<", b), t.op(b, "==", num(0, bits))))
                rejected.add("UDIV with nonzero quotient")
                put(rd, num(0, bits))
            elif w & 0x7FE08000 == 0x1B008000:  # MSUB Rd,Rn,Rm,Ra
                a, b = get(rn, bits), get(rm, bits)
                product = num(0, bits) if a.literal == 0 or b.literal == 0 else t.op(a, "*", b)
                put(rd, t.op(get(w >> 10 & 31, bits), "-", product))
            elif w & 0x7F800000 == 0x13000000 and (w >> 22 & 1) == (w >> 31):
                r, s = w >> 16 & 63, w >> 10 & 63
                if not 0 <= r <= s < bits:
                    raise Unsupported("rotated or reserved signed bitfield")
                field = t.resize(shift(get(rn, bits), 1, r), s - r + 1)
                put(rd, t.extend(field, bits, signed=True))
            elif w & 0x7FE0FC00 in (0x1AC02000, 0x1AC02400, 0x1AC02C00):
                a = get(rn, bits)
                amount = t.op(get(rm, bits), "&&&", num(bits - 1, bits))
                opcode = w >> 10 & 3
                if opcode == 3:
                    # The modulo negation gives the complementary rotation for zero too.
                    other = t.op(t.op(num(0, bits), "-", amount), "&&&", num(bits - 1, bits))
                    out = t.op(t.op(a, ">>>", amount), "|||", t.op(a, "<<<", other))
                else:
                    out = t.op(a, ("<<<", ">>>")[opcode], amount)
                put(rd, out)
            elif w & 0x7F800000 == 0x53000000 and (w >> 22 & 1) == (w >> 31):
                r, s = w >> 16 & 63, w >> 10 & 63
                if max(r, s) >= bits:
                    raise Unsupported("reserved bitfield")
                a = get(rn, bits)
                if r <= s:
                    out = t.op(shift(a, 1, r), "&&&", num((1 << (s - r + 1)) - 1, bits))
                else:
                    out = shift(t.op(a, "&&&", num((1 << (s + 1)) - 1, bits)), 0, bits - r)
                put(rd, out)
            elif w & 0x7FA00000 == 0x13800000 and (w >> 22 & 1) == (w >> 31):
                amt = w >> 10 & 63
                lo = shift(get(rm, bits), 1, amt)
                put(rd, t.op(lo, "|||", shift(get(rn, bits), 0, bits - amt)) if amt else lo)
            elif w & 0xFFC00000 == 0xF9400000 and isinstance(regs.get(rn), Slice):
                off = (w >> 10 & 4095) * 8
                if rd >= 18 or off not in (0, 8):
                    raise Unsupported("slice descriptor load")
                regs[rd] = DataPointer(num(0, 64)) if off == 0 else regs[-1].length
            elif w & 0xFFE0FC00 in (0x38206800, 0x38606800) and isinstance(regs.get(rn), DataPointer):
                off = regs[rn].offset
                ix = get(rm, 64)
                ix = ix if off.literal == 0 else t.op(off, "+", ix)
                if not (w >> 22 & 1):
                    observe_store(ix, 1)
                guard = t.both(guard, t.op(ix, "<", regs[-1].length))
                if w >> 22 & 1:
                    put(rd, regs[-1].read(t, ix))
                else:
                    regs[-1] = regs[-1].write(ix, get(rd, 8))
            elif w & 0xFFE0FC00 in (0xB8206800, 0xF8206800) and isinstance(regs.get(rn), DataPointer):
                index = t.op(regs[rn].offset, "+", get(rm, 64))
                nbytes = 1 << (w >> 30)
                value = get(rd, 8 * nbytes)
                observe_store(index, nbytes)
                for j in range(nbytes):
                    at = t.op(index, "+", num(j, 64))
                    guard = t.both(guard, t.op(at, "<", regs[-1].length))
                    byte = t.bind(f"BitVec.extractLsb' {8 * j} 8 {value.name}", 8)
                    regs[-1] = regs[-1].write(at, byte)
            elif w & 0xFFA00C00 == 0x38000400 and isinstance(regs.get(rn), DataPointer):
                if rn == rd:
                    raise Unsupported("overlapping post-index byte access")
                index = regs[rn].offset
                if not (w >> 22 & 1):
                    observe_store(index, 1)
                guard = t.both(guard, t.op(index, "<", regs[-1].length))
                if w >> 22 & 1:
                    put(rd, regs[-1].read(t, index))
                else:
                    regs[-1] = regs[-1].write(index, get(rd, 8))
                advance = signed(w >> 12 & 511, 9)
                regs[rn] = DataPointer(t.op(index, "+", num(advance, 64)))
            elif w & 0x3FC00000 == 0x39400000 and isinstance(regs.get(rn), ResultPointer):
                n = 1 << (w >> 30)
                off = (w >> 10 & 4095) * n
                if off + n > len(regs[-2]):
                    raise Unsupported("out-of-bounds aggregate load")
                fields = list(reversed(regs[-2][off : off + n]))
                value = fields[0]
                for field in fields[1:]:
                    value = t.bind(f"{value.name} ++ {field.name}", value.width + 8)
                put(rd, value)
            elif w & 0x3FC00000 == 0x39400000 and isinstance(regs.get(rn), DataPointer):
                nbytes = 1 << (w >> 30)
                offset = (w >> 10 & 4095) * nbytes
                ptr = regs[rn]
                bytes_read = []
                for j in range(nbytes):
                    index = t.op(ptr.offset, "+", num(offset + j, 64))
                    guard = t.both(guard, t.op(index, "<", regs[-1].length))
                    bytes_read.append(regs[-1].read(t, index))
                value = bytes_read[-1]
                for byte in reversed(bytes_read[:-1]):
                    value = t.bind(f"{value.name} ++ {byte.name}", value.width + 8)
                put(rd, value)
            elif w & 0x3FC00000 == 0x39000000:  # STR{B,H,W,X} unsigned offset
                nbytes = 1 << (w >> 30)
                off = (w >> 10 & 4095) * nbytes
                value = get(rd, 8 * nbytes)
                if isinstance(regs.get(rn), DataPointer):
                    observe_store(t.op(regs[rn].offset, "+", num(off, 64)), nbytes)
                    for j in range(nbytes):
                        ix = t.op(regs[rn].offset, "+", num(off + j, 64))
                        guard = t.both(guard, t.op(ix, "<", regs[-1].length))
                        byte = t.bind(f"BitVec.extractLsb' {8 * j} 8 {value.name}", 8)
                        regs[-1] = regs[-1].write(ix, byte)
                else:
                    store_result(t, regs, rn, off, value)
            elif w & 0x3FE00C00 == 0x38000000:  # STUR{B,H,W,X}
                nbytes = 1 << (w >> 30)
                store_result(t, regs, rn, signed(w >> 12 & 511, 9), get(rd, 8 * nbytes))
            elif w & 0xFFC00000 == 0xA9000000:  # STP Xt1,Xt2,[Xn,#off]
                off = signed(w >> 15 & 127, 7) * 8
                store_result(t, regs, rn, off, get(rd, 64))
                store_result(t, regs, rn, off + 8, get(w >> 10 & 31, 64))
            elif w & 0xFFC00000 == 0xA9400000 and isinstance(regs.get(rn), Slice):
                rt2 = w >> 10 & 31
                if (w >> 15) & 127 or rd == rt2 or rd >= 18 or rt2 >= 18:
                    raise Unsupported("invalid slice descriptor pair")
                regs[rd] = DataPointer(num(0, 64))
                regs[rt2] = regs[-1].length
            elif w & 0xFFC00000 == 0xA9400000:  # LDP Xt1, Xt2, [Xn, #imm]
                off = signed(w >> 15 & 127, 7) * 8
                rt2 = w >> 10 & 31
                if rd == rt2:
                    raise Unsupported("unpredictable register pair")
                a, b = load(rn, off, 64), load(rn, off + 8, 64)
                put(rd, a)
                put(rt2, b)
            elif w & 0xFFE0FC00 == 0xF8606800:  # LDR Xt,[Xn,Xm,LSL #0]
                off = get(rm, 64)
                if off.literal is None:
                    raise Unsupported("dynamic field pointer")
                put(rd, load(rn, off.literal, 64))
            else:
                raise Unsupported(f"instruction {w:08x}")
            pc += 1

    def walk(pc, regs, flags, frame, guard, counts):
        try:
            execute(pc, regs, flags, frame, guard, counts)
        except Unsupported as e:
            # No normal outcome on this path. Its unreachability on all defined
            # Core inputs is part of the final kernel-checked theorem.
            rejected.add(str(e))

    flags = tuple(t.truth(t.var(f"flag{i}", 1)) for i in range(4))
    walk(0, inputs.copy(), flags, 0, domain, {})
    return paths, sorted(rejected)
