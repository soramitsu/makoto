"""Refine release get_prefix, including its inlined eight-byte decoder and compact loop."""

from core_binding import binding_digest

from crc16 import signed
from length_read import DONE, FAIL, MORE, prove
from macho import require
from utf8 import Routine


def fixed_value(r):
    # Entry to this block requires at+8 ≤ end ≤ len. Track data, byte indices,
    # scratch values produced by the otherwise unused division, and bit expressions.
    at = ("at", 0)
    x = {1: at, 9: "data", 10: "len"}
    pc = 0xa0
    flags = None
    while pc < 0x160:
        w = r.get(pc)
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        successor = pc + 4
        if w & 0xffc00000 == 0x91000000:
            require(x[n] == at, "unexpected fixed reader cursor")
            x[d] = ("at", w >> 10 & 4095)
        elif w & 0xffe0fc1f == 0xeb00001f:
            require(x[m] == "len" and x[n][0] == "at" and 0 <= x[n][1] < 8,
                    "unjustified bound comparison")
            flags = "lo"
        elif w & 0xff000010 == 0x54000000:
            require(flags == "lo" and w & 15 in (2, 3), "unjustified fixed-width branch")
            if w & 15 == 3:
                successor = pc + 4 * signed(w >> 5 & 0x7ffff, 19)
        elif w & 0xffe0fc00 == 0x9ac00800 or w & 0xffe08000 == 0x9b008000:
            x[d] = "discarded"  # UDIV and MSUB do not set flags or touch memory.
        elif w & 0xffe00c00 in (0x9a800000, 0x9a800400):
            cc = w >> 12 & 15
            require(flags == "lo" and cc in (2, 3), "unjustified fixed-width selection")
            x[d] = x[n] if cc == 3 else x[m]
            if cc == 2 and w >> 10 & 1:
                require(x[d] == at, "unexpected selected increment")
                x[d] = ("at", 1)
        elif w & 0xffe0fc00 == 0x38606800:
            require(x[n] == "data" and x[m][0] == "at" and 0 <= x[m][1] < 8,
                    "unjustified fixed-width byte load")
            x[d] = f"(b{x[m][1]}.zeroExtend 64)"
        elif w & 0xffc00000 == 0xd3400000:
            shift = 64 - (w >> 16 & 63)
            require(shift == 63 - (w >> 10 & 63), "not a full 64-bit LSL")
            x[d] = f"({x[n]} <<< {shift})"
        elif w & 0xffe00000 == 0xaa000000:
            shift = w >> 10 & 63
            x[d] = f"({x[n]} ||| ({x[m]} <<< {shift}))"
        else:
            raise ValueError(f"unknown fixed read word {w:08x} at {pc:x}")
        require(successor > pc and all(i < 18 for i in x), "invalid fixed read control or register")
        pc = successor
    require(pc == 0x160 and x[13] == ("at", 8), "incorrect fixed reader result cursor")
    r.fixed(pc, [0x5280002c])  # success tag
    # The two overlapping private zero stores make the reloaded padding all zero.
    r.fixed(0x164, [0xb800b3ff, 0xb9000bff, 0x3900010c, 0xb800111f, 0xb840b3e9,
                    0xb9000509, 0xa900b50b, 0x910043ff, 0xd65f03c0])
    source = "(0 : BitVec 64)"
    for j in reversed(range(8)):
        source = f"(({source} <<< 8) ||| (b{j}.zeroExtend 64))"
    params = " ".join(f"b{j}" for j in range(8))
    return f"theorem releaseFixedValue ({params} : BitVec 8) : {x[11]} = {source} := by bv_decide\n"


def decoder(r):
    # Descriptor load and split. The compact guards respectively test end<at,
    # end>len, and end≤at before computing the initial end-at counter.
    r.fixed(0, [0xd10043ff, 0xa9402809, 0x34000323, 0xeb01005f, 0x54000c03,
                0xeb0a005f, 0x54000bc8, 0xeb01004c, 0x54000b89])
    r.fixed(0x24, [0xd280000d, 0xd280000a, 0xaa2103eb, 0x8b010129])
    # Load byte i with post-increment, enforce the final-bit guard and insert
    # group << shift. The following tests and stores consume these registers.
    r.fixed(0x34, [0x3840152e, 0xf100fdbf, 0x54000061, 0x710005df, 0x54000a61,
                   0x924019cf, 0x9acd21f0, 0xaa0a020a, 0x363809ae])
    r.fixed(0x58, [0x11001dad, 0xd100056b, 0xf100058c, 0x54fffe81, 0x1400004a])
    r.fixed(0x188, [0xb400038d, 0x3500036f])
    r.fixed(0x190, [0xa9007d1f, 0xf900091f, 0x910043ff, 0xd65f03c0])
    r.fixed(0x1f8, [0xcb0b03e9, 0xb900051f, 0xb800111f, 0x5280002b,
                    0x3900010b, 0xa900a50a, 0x910043ff, 0xd65f03c0])
    # Fixed-mode failure initializes all fields to zero. The successful arm
    # requires end≤len, at≤end and end-at≥8.
    r.fixed(0x6c, [0xeb0a005f, 0x540000a9, 0x5280000c, 0xd280000b, 0xd280000d,
                   0x14000039, 0xd280000b, 0x5280000c, 0xd280000d, 0xeb01004e,
                   0x54000683, 0xf10021df, 0x54000643])
    props = [fixed_value(r), """
theorem releaseFixedBounds (at_ end_ len j : Nat) (bound : len < 2^64)
    (readable : end_ ≤ len ∧ at_ ≤ end_ ∧ 8 ≤ end_ - at_) (offset : j < 8) :
    at_ + j < len ∧ at_ + 8 ≤ end_ ∧ at_+8 < 2^64 := by omega

-- x11 starts at ~at, decreases on each continuation and is negated on return.
-- x12 is the remaining input count. Its zero test prevents another load.
theorem releaseCounter (at_ i end_ len : Nat) (hi : at_+i < end_)
    (bounded : end_ ≤ len ∧ len < 2^64) :
    (2^64 - (2^64-1-at_-i) = at_+i+1) ∧
    (end_-at_-i-1 ≠ 0 ↔ at_+(i+1) < end_) ∧
    2^64-1-at_-i > 0 ∧ end_-at_-i > 0 ∧ at_+i+1 < 2^64 := by omega
"""]
    rows = []
    for i in range(10):
        row = []
        shift = 7 * i
        for byte in range(256):
            group = byte & 127
            if shift == 63 and byte != 1:
                action = FAIL
            elif byte & 128:
                action = MORE
            else:
                action = DONE if shift == 0 or group != 0 else FAIL
            row.append(action)
        rows.append(row)
        # Combining byte i cannot discard bits: previous < 128^i, every
        # group < 128, and the final admissible group is exactly 1.
        limit = min(1 << (shift+7), 1 << 64)
        bound = "digit = 1" if i == 9 else "digit < 128"
        props.append(f"""theorem releaseValueBound{i} (previous digit : Nat)
    (hp : previous < {1 << shift}) (hd : {bound}) :
    previous + digit * {1 << shift} < {limit} := by omega
""")
        # Earlier accumulated digits lie entirely below shift. Handle u64's
        # top bit separately by requiring the only tenth byte admitted above.
        top = " (top : b = 1)" if i == 9 else ""
        props.append(f"""theorem releaseDigit{i} (acc : BitVec 64) (b : BitVec 8)
    (previous : acc < {1 << shift}){top} :
    (acc ||| (((b.zeroExtend 64) &&& 127) <<< {shift})) =
      acc + (((b.zeroExtend 64) &&& 127) <<< {shift}) := by bv_decide
""")
    return rows, "\n".join(props)


def check(image, core, out):
    """Refine the closed release decoder and tail wrappers against their signed Core."""
    names = {"get_prefix", "read_length", "read_count", "read_word", "get_le", "scalar_width", "fits"}
    fns = [f for f in core["fns"] if f["name"]["module"] == "payload" and f["name"]["name"] in names]
    types = [t for t in core["types"] if any(t.get(k, {}).get("name", {}).get("name") in
             ("Word", "Layout", "Option") for k in ("Struct", "Enum"))]
    require(binding_digest(core, [fns, types]) == "d9750793d291a5e2e1819ea243cf3da74d4db9530fc94851e8df616a44c463a2",
            "release prefix reader Core or data types changed")
    entries = image.core_entries(core)
    routines = {f["name"]["name"]: Routine(*entries[i]) for i, f in enumerate(core["fns"])
                if f in fns}
    r = routines["get_prefix"]
    actions, props = decoder(r)
    result = {"payload::get_prefix": len(r.seen)}
    for name in ("read_length", "read_count"):
        wrap = routines[name]
        checks = [0x7100007f, 0x1a9f07e3] if name == "read_length" else [0x7100087f, 0x1a9f17e3]
        wrap.fixed(0, checks)
        branch = wrap.get(8)
        require(branch >> 26 == 5 and wrap.base + 8 + 4*signed(branch & 0x3ffffff, 26) == r.base,
                "release prefix tail call changed")
        result["payload::" + name] = len(wrap.seen)
    prove(actions, out, props)
    return result
