"""Lift optimized, inlined AArch64 Norito prefix and encoder writers on all input classes."""

from core_binding import binding_digest
from itertools import product

from crc16 import signed
from length_write import Trace, Val, arith, lit, prove, width_partition_lemmas
from macho import require
from utf8 import Routine


PAYLOAD = {"put_prefix", "write_length", "write_count", "write_tag"}
ENCODER = {"write_length", "write_count", "write_tag"}


def bind(core):
    names = {
        "payload": PAYLOAD | {"put_le", "fits", "length_size", "varint_width", "prefix_width",
                              "write_word", "scalar_width"},
        "encoder": ENCODER | {"advance"},
    }
    fns = [f for f in core["fns"] if f["name"]["name"] in names.get(f["name"]["module"], set())]
    types = [t for t in core["types"] if any(t.get(k, {}).get("name", {}).get("name") in
             ("Layout", "Option", "Writer") for k in ("Struct", "Enum"))]
    require(binding_digest(core, [fns, types]) == "8d6166c78cac9e1c7938fe04da6275c2fd1217c059cd949720882af96a01e811",
            "release prefix writer Core or ABI changed")


def execute(r, t, name, layout, encoder, failed, marked, embedded=None):
    # Darwin passes the tag as a W register. Its high 32 bits are opaque in the
    # incoming X register until a W instruction has explicitly narrowed it.
    tag = name == "write_tag"
    arg = ("u32", t.value) if tag else t.value
    fields = {(0, 4): lit(layout), (16, 8): t.start, (24, 1): lit(failed), (25, 1): lit(marked)}
    x = {0: "writer", 1: "desc", 2: arg} if encoder else {0: "desc", 1: t.start, 2: lit(layout), 3: arg}
    pc = 0
    if embedded is not None:
        pc, finish_pc, x = embedded
    x[31] = lit(0)
    flags = None

    def narrow(v):
        if isinstance(v, tuple) and v[0] == "u32":
            return v[1]
        require(isinstance(v, Val), "narrow read of non-scalar register")
        t.expect(v, "<", lit(1 << 32))
        return v

    def cond(cc):
        a, b = flags
        if cc in (0, 1):
            return t.compare(a, "=", b) != bool(cc)
        if cc in (2, 3):
            return t.compare(b, "≤", a) != (cc == 3)
        if cc in (8, 9):
            return t.compare(b, "<", a) != (cc == 9)
        raise ValueError(f"unsupported condition {cc}")

    def finish():
        ok = not failed and t.region == "fit"
        cursor = arith(t.start, "+", lit(t.width))
        if encoder:
            t.expect(x[0], "=", lit(0))
            t.expect(fields[16, 8], "=", cursor if ok else t.start)
            t.expect(fields[24, 1], "=", lit(int(not ok)))
            t.expect(fields[25, 1], "=", lit(int(marked or ok and name == "write_length" and layout == 1)))
        else:
            t.expect(x[0], "=", lit(int(ok)))
            t.expect(x[1], "=", cursor if ok else lit(0))
        require(len(t.stores) == (t.width if ok else 0), "incorrect emitted byte count")

    for _ in range(320):
        if embedded is not None and pc == finish_pc:
            t.expect(x[20], "=", arith(t.start, "+", lit(t.width)))
            require(len(t.stores) == t.width, "embedded prefix emitted incorrect byte count")
            return
        w = r.get(pc)
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        next_pc = pc + 4
        if w == 0xd65f03c0:
            require(embedded is None, "early return from an admitted prefix")
            finish()
            return
        if w in (0xa9402809, 0xa9402828):
            require(x[n] == "desc", "wrong output slice")
            x[d], x[w >> 10 & 31] = "data", t.end
        elif w & 0xffc00000 in (0x39400000, 0xb9400000, 0xf9400000, 0x39000000, 0xf9000000):
            size = 1 << (w >> 30)
            field = ((w >> 10 & 4095) * size, size)
            require(encoder and x[n] == "writer" and field in fields, "invalid Writer field access")
            if w >> 22 & 1:
                x[d] = fields[field]
            else:
                require(field != (0, 4) and isinstance(x[d], Val), "invalid Writer mutation")
                if size == 1:
                    t.expect(x[d], "<", lit(256))
                fields[field] = x[d]
        elif w & 0x7e000000 == 0x34000000:
            v = x[d] if w >> 31 else narrow(x[d])
            if t.compare(v, "=", lit(0)) != bool(w >> 24 & 1):
                next_pc = pc + 4 * signed(w >> 5 & 0x7ffff, 19)
        elif w & 0xff000010 == 0x54000000:
            if cond(w & 15):
                next_pc = pc + 4 * signed(w >> 5 & 0x7ffff, 19)
        elif w >> 26 == 5:
            next_pc = pc + 4 * signed(w & 0x3ffffff, 26)
        elif w & 0xffc0fc00 == 0xd340fc00:
            x[d] = t.lsr(x[n], w >> 16 & 63)
        elif w & 0xffe00000 in (0x52800000, 0xd2800000):
            x[d] = lit(w >> 5 & 65535)
        elif w & 0xffe0ffe0 in (0xaa0003e0, 0x2a0003e0):
            x[d] = x[m] if w >> 31 else narrow(x[m])
        elif w & 0xfffffc00 == 0x32190000:
            x[d] = ("continuation", x[n])
        elif w & 0xffc00000 == 0x91000000:
            x[d] = t.word(arith(x[n], "+", lit(w >> 10 & 4095)))
        elif w & 0xffc0001f in (0x7100001f, 0xf100001f):
            flags = (x[n] if w >> 31 else narrow(x[n]), lit(w >> 10 & 4095))
        elif w & 0xffe0fc00 == 0xeb000000:
            flags = (x[n], x[m])
            if d != 31:
                x[d] = t.word(arith(x[n], "-", x[m]))
        elif w & 0xffe0fc1f == 0xfa402800:
            # CCMP Xn, #imm, #0, HS. In the false case C=0, Z=0.
            flags = (x[n], lit(w >> 16 & 31)) if cond(2) else (lit(0), lit(1))
        elif w & 0xffffffe0 in (0x1a9f17e0, 0x1a9f07e0):
            x[d] = lit(int(not cond(w >> 12 & 15)))
        elif w & 0xffffffe0 == 0x9a9f8540:
            # max(len,1) is needed only by the out-of-bounds remainder paths.
            # Keep it opaque: any observable use of its value fails the lift.
            require(x[n] == t.end and flags == (t.end, lit(1)), "unexpected CSINC operands")
            x[d] = "remainder-divisor"
        elif w & 0xffe0fc00 in (0x38206800, 0xb8206800, 0xf8206800):
            require(x[n] == "data", "wrong payload store base")
            size = 1 << (w >> 30)
            src = x[d]
            continued = isinstance(src, tuple) and src[0] == "continuation"
            if continued:
                require(size == 1, "wide store of continuation octet")
                src = src[1]
            if size == 4:
                src = narrow(src)
            t.store(x[m], src, size, continued)
        else:
            raise ValueError(f"unhandled release prefix word {w:08x} at +{pc:x}")
        # X18, callee-saved registers, LR and SP are never written by these leaves.
        if embedded is not None:
            require(x.get(19) == t.value and all(reg <= 20 or reg == 31 for reg in x), "embedded prefix clobber")
        else:
            require(all(reg < 18 or reg == 31 for reg in x), "invalid register write")
        require(x[31] == lit(0) and 18 not in x, "invalid zero or platform register")
        pc = next_pc
    raise ValueError("unbounded release writer trace")


def check(image, core, out):
    """Kernel-check effects and all path conditions. These entries have no native callees."""
    bind(core)
    entries = image.core_entries(core)
    rows = {}
    lemmas = {}
    for i, fn in enumerate(core["fns"]):
        mod, name = fn["name"]["module"], fn["name"]["name"]
        if name not in {"payload": PAYLOAD, "encoder": ENCODER}.get(mod, set()):
            continue
        routine = Routine(*entries[i])
        encoder = mod == "encoder"
        tag = name == "write_tag"
        for layout in range(2 if name == "put_prefix" else 3):
            compact = layout != 0 if name in ("put_prefix", "write_length") else layout == 2
            widths = range(1, (6 if tag else 11) if compact else 2)
            for k, region, failed, marked in product(widths, ("past", "short", "fit"),
                                                     range(2 if encoder else 1), range(2 if encoder else 1)):
                t = Trace(k, region, compact, 4 if tag else 8)
                if tag:
                    t.hi = min(t.hi, 1 << 32)
                execute(routine, t, name, layout, encoder, failed, marked)
                theorem = t.lemma("RELEASE_WRITER_PATH")
                lemmas.setdefault(theorem, f"release_writer_path_{len(lemmas)}")
        rows[mod + "::" + name] = len(routine.seen)
    require(len(rows) == len(PAYLOAD) + len(ENCODER), "missing release writer")
    statements = [s.replace("RELEASE_WRITER_PATH", name) for s, name in lemmas.items()]
    prove(width_partition_lemmas() + statements, out)
    return rows
