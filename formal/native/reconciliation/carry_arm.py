"""Propose a normal form for the checked carry version of record_batch."""
if __package__:
    from . import arm
else:
    import arm


class CarryState(arm.State):
    frame_size = 128
    saved = {k + 16: v for k, v in arm.SAVED.items()}
    data = (9, 2, 3, 4, 5, "spill0", 7, 24)
    live = (16, 21, 20, 19, 17, "spill8", "spill16", 8, 13, 12, "spill24", 14)
    head = 64
    count = 179


def execute(s, w, pc):
    d, a, b = w & 31, (w >> 5) & 31, (w >> 16) & 31
    if w == 0xfa5e9360:  # CCMP x27, x30, #0, LS
        s.flags = {"eq": f"{s.flags['ls']} ∧ {arm.word(s.get(a))} = {arm.word(s.get(b))}"}
    elif w in (0x1200078f, 0x12000b8b):
        mask = 3 if w == 0x1200078f else 7
        s.put(d, arm.Byte(f"({arm.byte(s.get(a))} &&& {mask})"))
    elif w in (0x710005ff, 0x71000d7f):
        s.flags = {"eq": f"{arm.byte(s.get(a))} = {(w >> 10) & 4095}"}
    elif w & 0xffe0fc00 == 0xab000000 and d != 31:  # ADDS
        x, y = arm.word(s.get(a)), arm.word(s.get(b))
        s.put(d, f"({x} + {y})")
        s.flags = {"lo": f"{y}.toNat + {x}.toNat < 2^64"}
    elif w & 0xfffffc00 == 0xba1f0000:  # ADCS Xd, Xn, XZR
        hi, fits = arm.word(s.get(a)), s.flags["lo"]
        s.put(d, f"(if {fits} then {hi} else {hi} + 1)")
        s.flags = {"lo": f"{hi}.toNat + (if {fits} then 0 else 1) < 2^64"}
    elif w & 0xffffffe0 == 0x1a9f37e0:  # CSET Wd, HS
        s.put(d, ("carry", s.flags["lo"]))
    elif w & 0xfef80000 == 0x36000000:  # bit 0 of this CSET
        tag, zero = s.get(d)
        arm.require(tag == "carry", "expected the high carry bit")
        target = pc + arm.signed((w >> 5) & 16383, 14)
        return (zero, pc+1, target) if w >> 24 == 0x37 else (zero, target, pc+1)
    else:
        return arm.execute(s, w, pc)
    return pc+1


def lift(raw):
    return arm.lift(raw, layout=CarryState, step=execute)
