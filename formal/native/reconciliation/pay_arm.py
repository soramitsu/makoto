"""Propose decision trees for the payment-specialized reconciliation loop."""
from dataclasses import dataclass

if __package__:
    from . import arm, carry_arm
else:
    import arm
    import carry_arm


@dataclass(frozen=True)
class Status:
    """A conditional selection whose arms are known small status literals."""
    expr: str


def literal(value):
    arm.require(value in tuple(map(str, range(8))), "unknown result code")
    return value


class PayState(arm.State):
    live = (16, 21, 20, 19, 17, 10, 14, 8, 13, 12, "spill0", "spill8")
    head = 53
    count = 187

    def ret(self):
        status = self.get(1)
        if not isinstance(status, Status):
            return super().ret()
        arm.require(not self.frame and all(self.get(r) == ("saved", r) for r in arm.SAVE),
                    "return failed to restore SP, saved registers or LR")
        arm.require(self.out.keys() == arm.INITIAL.keys(), "conditional return without writeback")
        totals = arm.record(self.out[k] for k in arm.INITIAL)
        return f"(.ret ⟨{totals}, {arm.word(self.get(0))}, {status.expr}⟩)"


def execute(s, w, pc):
    d, a, b = w & 31, (w >> 5) & 31, (w >> 16) & 31
    if w == 0x710007df:  # CMP W30, #1
        s.flags = {"eq": f"{arm.byte(s.get(a))} = 1"}
    elif w & 0xff00001f == 0x54000002:  # B.HS on an unsigned addition
        return s.flags["lo"], pc+1, pc + arm.signed((w >> 5) & 0x7ffff, 19)
    elif w in (0x120009fe, 0x12000deb):  # AND Wd, W15, #7 or #15
        mask = 7 if w == 0x120009fe else 15
        s.put(d, arm.Byte(f"({arm.byte(s.get(a))} &&& {mask})"))
    elif w in (0x7a440bc0, 0x7a4b0960):  # CCMP Wa, #b, #0, EQ
        s.flags = {"eq": f"{s.flags['eq']} ∧ {arm.byte(s.get(a))} = {b}"}
    elif w in (0x9a9f05ef, 0x9a9f0521):  # CSINC Xd, Xa, XZR, EQ
        s.put(d, Status(f"(if {s.flags['eq']} then {literal(s.get(a))} else 1)"))
    elif w == 0x7200013f:  # TST W9, #1 after CSET HS
        bit = s.get(a)
        arm.require(isinstance(bit, tuple) and bit[0] == "carry", "missing carry bit")
        s.flags = {"eq": bit[1]}
    elif w == 0x9a8f1161:  # CSEL X1, X11, X15, NE
        no = s.get(b)
        arm.require(isinstance(no, Status), "missing conditional result")
        s.put(d, Status(f"(if {s.flags['eq']} then {no.expr} else {literal(s.get(a))})"))
    elif w == 0x9a891521:  # CINC X1, X9, EQ
        value = literal(s.get(a))
        inc = literal(str(int(value) + 1))
        s.put(d, Status(f"(if {s.flags['eq']} then {inc} else {value})"))
    else:
        return carry_arm.execute(s, w, pc)
    return pc+1


def lift(raw):
    return arm.lift(raw, layout=PayState, step=execute)
