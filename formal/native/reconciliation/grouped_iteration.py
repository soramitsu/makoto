"""Propose decision trees for the two grouped maintenance loops.
Lean checks each proposed tree by reduction of the actual linked words.
"""
from hashlib import sha256
from pathlib import Path
import struct

if __package__:
    from . import arm, carry_arm, execution, pay_arm, room_iteration
else:
    import arm
    import carry_arm
    import execution
    import pay_arm
    import room_iteration


class Fast(pay_arm.PayState):
    frame_size = 128
    saved = carry_arm.CarryState.saved
    data = (1, 21, 22, 23, 24, 5, "spill24", 3)
    live = (9, 13, 2, 15, 7, 12, 6, 10, 11, 16, 20, 4)
    head = 68
    count = 280

    def __init__(self):
        super().__init__(False)
        self.reg.update({8: "i", 19: "n.kind"})
        self.stack[16] = ("data", 7)

    def more(self):
        arm.require(self.frame and not self.out and
                    all(self.stack.get(k) == v for k, v in self.saved.items()), "bad frame")
        arm.require(self.get(0) == ("totals", 0) and self.get(19) == "n.kind"
                    and self.stack[16] == ("data", 7)
                    and all(self.slot(r) == ("data", j) for j, r in enumerate(self.data)),
                    "bad loop head")
        totals = arm.record(self.slot(r) for r in self.live)
        return f"(.more {arm.word(self.get(8))} {totals})"


class Slow(Fast):
    head = 120


def execute(s, w, pc):
    d, a, b = w & 31, (w >> 5) & 31, (w >> 16) & 31
    if w == 0xeb1a0323:  # SUBS X3, X25, X26. LO signals a borrow.
        x, y = arm.word(s.get(a)), arm.word(s.get(b))
        s.flags = {"lo": f"{x} < {y}"}
        s.put(d, f"({x} - {y})")
    elif w in (0x12000a2e, 0x12000e2e):
        mask = 7 if w == 0x12000a2e else 15
        s.put(d, arm.Byte(f"({arm.byte(s.get(a))} &&& {mask})"))
    elif w in (0x7a4409c0, 0x7a4b09c0):
        s.flags = {"eq": f"{s.flags['eq']} ∧ {arm.byte(s.get(a))} = {b}"}
    elif w in (0x9a9f05c1, 0x9a9f0631):
        s.put(d, pay_arm.Status(f"(if {s.flags['eq']} then {pay_arm.literal(s.get(a))} else 1)"))
    elif w == 0x9a8e15c1:
        value = pay_arm.literal(s.get(a))
        inc = pay_arm.literal(str(int(value) + 1))
        s.put(d, pay_arm.Status(f"(if {s.flags['eq']} then {inc} else {value})"))
    elif w == 0x720001df:
        tag, no_carry = s.get(a)
        arm.require(tag == "carry", "missing carry")
        s.flags = {"eq": no_carry}
    elif w == 0x9a911201:
        no = s.get(b)
        arm.require(isinstance(no, pay_arm.Status), "missing conditional status")
        s.put(d, pay_arm.Status(f"(if {s.flags['eq']} then {no.expr} else {pay_arm.literal(s.get(a))})"))
    else:
        return room_iteration.execute(s, w, pc)
    return pc + 1


def lift(raw):
    arm.require(len(raw) == 4 * 280, "expected 280 instructions")
    words = struct.unpack("<280I", raw)
    fast, a, af = room_iteration.walk(words, Fast, execute)
    slow, b, bs = room_iteration.walk(words, Slow, execute)
    return fast, slow, {"fast": af, "slow": bs, "sites": len(a | b), "sha256": sha256(raw).hexdigest()}


def generate(raw):
    fast, slow, report = lift(raw)
    template = Path(__file__).with_name("GroupedIteration.lean.in").read_text()
    for tag, expr in [("FAST", fast), ("SLOW", slow)]:
        template = template.replace("@" + tag + "@", expr)
        template = template.replace("@" + tag + "_RESULT@", execution.candidate(expr))
    checks, report["controls"] = controls(raw)
    return template.replace("@CONTROLS@", checks), report
