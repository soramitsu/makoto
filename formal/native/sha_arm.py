"""Decode actual ARM64 compression instructions with bounded private word memory."""

from flow import signed, words
from macho import require
from sha_terms import op, rotate, variable


def checkpoints(img, addr, codebytes, bits, seen):
    code = words(codebytes)
    size = bits // 8
    initial = [variable(f"s{i}") for i in range(8)]
    state = initial.copy()
    saved = {i: ("saved", i) for i in range(19, 31)}
    reg = {**saved, 0: ("state", 0), 1: ("block", 0), 31: 0}
    sp = 0
    cells = {}
    pc = 0
    count = 0
    index = 16
    round_no = 0
    first = 0xB4 if bits == 32 else 0x90
    backedges = [
        4 * i for i, w in enumerate(code)
        if w & 0xFF00001F == 0x54000001 and signed(w >> 5 & 0x7FFFF, 19) < 0
    ]
    require(len(backedges) == (2 if bits == 32 else 3), "unexpected compression loop structure")
    schedule_end, round_end = backedges[-2:]

    def plus(a, b):
        require(isinstance(b, int), "symbolic memory index")
        return (a[0], a[1] + b) if isinstance(a, tuple) else a + b

    def get(r, sp_allowed=False):
        return ("stack", sp) if r == 31 and sp_allowed else reg[r]

    def io(p, n, value=None):
        if isinstance(p, int):
            require(value is None and n == size, "invalid constant access")
            return int.from_bytes(img.read(p, n), "little")
        k, i = p
        if k == "state":
            require(i % size == 0 and 0 <= i < 8 * size and n == size, "state access bounds")
            if value is None:
                return state[i // size]
            state[i // size] = value
        elif k == "block":
            require(value is None and 0 <= i and i + n <= bits * 2, "message block access")
            if n == 1:
                return variable(f"b{i}")
            require(n == 4, "unsupported input load")
            return ("le", tuple(variable(f"b{j}") for j in range(i, i + n)))
        else:
            require(k == "stack" and sp <= i and i + n <= 0, "private stack access bounds")
            if value is None:
                v, j = cells[i]
                require(j == 0 and all(cells[i + t] == (v, t) for t in range(n)), "fragmented word load")
                return v
            for t in range(n):
                cells[i + t] = (value, t % size if value == 0 and n > size else t)

    while True:
        require(0 <= pc < len(code) and count < 7000, "compression code did not terminate")
        count += 1
        seen.add(pc)
        if 4 * pc == first:
            yield ("load", 0), [io(("stack", sp + j * size), size) for j in range(16)]
            for j in range(16):
                io(("stack", sp + j * size), size, variable(f"w{j}"))
        if 4 * pc == schedule_end:
            yield ("schedule", index), [io(("stack", sp + index * size), size)]
            io(("stack", sp + index * size), size, variable(f"w{index}"))
            index += 1
        if 4 * pc == round_end:
            yield ("round", round_no), [reg[r] for r in (7, 6, 4, 19, 20, 2, 1, 17)]
            reg[7] = variable(f"a{round_no}")
            reg[20] = variable(f"e{round_no}")
            round_no += 1
        w = code[pc]
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        if w == 0xD65F03C0:
            require(
                sp == 0 and reg[0] == 0 and all(reg[i] == v for i, v in saved.items()),
                "compression ABI changed",
            )
            yield ("result", 0), state
            return
        if w & 0x3A000000 == 0x28000000:
            vec = w >> 26 & 1
            sz = 16 if vec else 8 if w >> 31 else 4
            mode = w >> 23 & 3
            delta = sz * signed(w >> 15 & 127, 7)
            base = get(n, True)
            require(mode in (1, 2, 3) and (mode == 2 or n == 31), "unsupported paired access")
            if mode == 3:
                sp += delta
            start = plus(base, delta if mode != 1 else 0)
            for j, r in enumerate((d, w >> 10 & 31)):
                q = plus(start, j * sz)
                r += 32 if vec else 0
                if w >> 22 & 1:
                    reg[r] = io(q, sz)
                else:
                    io(q, sz, reg[r])
            if mode == 1:
                sp += delta
        elif w & 0xFFC00000 in (0x91000000, 0xD1000000):
            v = plus(get(n, True), (-1 if w >> 30 & 1 else 1) * (w >> 10 & 4095))
            if d == 31:
                require(
                    isinstance(v, tuple) and v[0] == "stack" and v[1] <= 0 and v[1] % 16 == 0,
                    "invalid private SP",
                )
                sp = v[1]
            else:
                reg[d] = v
        elif w == 0x6F00E400:
            reg[32] = 0
        elif w & 0xFF800000 in (0xD2800000, 0x52800000):
            reg[d] = (w >> 5 & 65535) << (16 * (w >> 21 & 3))
        elif w & 0xFFFFFC00 == 0x5AC00800:
            form, bs = get(n)
            require(form == "le" and len(bs) == 4, "REV input changed")
            v = 0
            for j, b in enumerate(bs):
                v = op("or", v, op("shl", b, 8 * (3 - j)))
            reg[d] = v
        elif w & 0xBFE00C00 == 0xB8400000:
            sz = 8 if w >> 30 & 1 else 4
            reg[d] = io(plus(get(n, True), signed(w >> 12 & 511, 9)), sz)
        elif w & 0xBFC00000 in (0xB9400000, 0xB9000000) or w & 0x3FA0FC00 == 0x38206800:
            sz = 1 << (w >> 30 & 3)
            ix = get(m) if w & 0x3FA0FC00 == 0x38206800 else sz * (w >> 10 & 4095)
            p = plus(get(n, True), ix)
            if w >> 22 & 1:
                reg[d] = io(p, sz)
            else:
                io(p, sz, get(d))
        elif w & 0x9F000000 == 0x90000000:
            reg[d] = ((addr + 4 * pc) & ~4095) + 4096 * signed((w >> 5 & 0x7FFFF) << 2 | (w >> 29 & 3), 21)
        elif w == 0x927DF10A:
            require(isinstance(reg[8], int), "symbolic byte index")
            reg[10] = reg[8] & ~7
        elif w & 0xFFE0FFE0 == 0xAA0003E0:
            reg[d] = get(m)
        elif w & 0x7FA00000 == 0x13800000:
            require(n == m and (64 if w >> 31 else 32) == bits, "not a word rotate")
            reg[d] = rotate(get(n), w >> 10 & 63, bits)
        elif w & 0x1F000000 == 0x0A000000:
            require((64 if w >> 31 else 32) == bits, "unexpected Boolean width")
            shift = w >> 22 & 3
            amount = w >> 10 & 63
            a, b = get(n), get(m)
            if amount:
                b = rotate(b, amount, bits) if shift == 3 else op({0: "shl", 1: "shr"}[shift], b, amount)
            if w >> 21 & 1:
                b = op("not", b)
            reg[d] = op({0: "and", 1: "or", 2: "xor"}[w >> 29 & 3], a, b)
        elif w & 0x7FE0FC00 == 0x0B000000:
            a, b = get(n), get(m)
            reg[d] = (
                plus(a, b)
                if isinstance(a, tuple) or isinstance(a, int) and isinstance(b, int)
                else op("add", a, b)
            )
        elif w & 0xFFC0001F == 0xF100001F:
            zero = get(n) == (w >> 10 & 4095)
        elif w & 0xFF00001F == 0x54000001:
            require(isinstance(zero, bool), "symbolic control data")
            if not zero:
                pc += signed(w >> 5 & 0x7FFFF, 19)
                continue
        else:
            raise ValueError(f"unsupported compression word {w:08x} at {4 * pc:#x}")
        pc += 1
