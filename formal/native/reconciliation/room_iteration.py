"""Propose both row decision trees for reduction against the linked ARM64 words.

The Python walk is untrusted. RoomIteration.lean executes the independent
Lean decoder over RoomEntry.image and checks the proposed trees by reduction.
"""
from hashlib import sha256
from pathlib import Path
import struct

if __package__:
    from . import arm, execution, pay_arm
else:
    import arm
    import execution
    import pay_arm


class Fast(pay_arm.PayState):
    data = (20, 21, 22, 23, 5, 6, 7, 24)
    live = (9, 13, 14, 15, 16, 2, 3, 10, 11, 12, 4, "spill8")
    head = 68

    def __init__(self):
        super().__init__(False)
        self.reg.update({8: "i", 19: "n.kind"})

    def more(self):
        arm.require(self.frame and not self.out and
                    all(self.stack.get(k) == v for k, v in self.saved.items()), "bad frame")
        arm.require(self.get(0) == ("totals", 0) and self.get(1) == "3" and
                    self.get(19) == "n.kind" and
                    all(self.slot(r) == ("data", j) for j, r in enumerate(self.data)),
                    "bad loop head")
        totals = arm.record(self.slot(r) for r in self.live)
        return f"(.more {arm.word(self.get(8))} {totals})"


class Slow(Fast):
    live = (9, 13, 12, 15, 16, 2, 3, 10, 11, "spill0", 4, "spill8")
    head = 130


def execute(s, w, pc):
    d, a, b = w & 31, (w >> 5) & 31, (w >> 16) & 31
    if w == 0x9a803400 + 65536*a + 32*a + d:  # CINC HS
        high = arm.word(s.get(a))
        s.put(d, f"(if {s.flags['lo']} then {high} else {high} + 1)")
    elif w in (0x12000a3e, 0x12000e31, 0x12000e30):
        mask = 7 if w == 0x12000a3e else 15
        s.put(d, arm.Byte(f"({arm.byte(s.get(a))} &&& {mask})"))
    elif w in (0x7a4b0a20, 0x7a4b0a00):  # CCMP Wn, #11, #0, EQ
        s.flags = {"eq": f"{s.flags['eq']} ∧ {arm.byte(s.get(a))} = {b}"}
    elif w in (0x9a9f04a5, 0x9a9f0621, 0x9a9f0421, 0x9a9f0601):
        s.put(d, pay_arm.Status(f"(if {s.flags['eq']} then {pay_arm.literal(s.get(a))} else 1)"))
    elif w in (0x7200023f, 0x7200021f):
        tag, no_carry = s.get(a)
        arm.require(tag == "carry", "TST expects a CSET HS result")
        s.flags = {"eq": no_carry}
    elif w in (0x9a851021, 0x9a811221):
        no = s.get(b)
        arm.require(isinstance(no, pay_arm.Status), "CSEL expects a CSINC status")
        s.put(d, pay_arm.Status(f"(if {s.flags['eq']} then {no.expr} else {pay_arm.literal(s.get(a))})"))
    elif w in (0x9a911621, 0x9a901601):
        code = pay_arm.literal(s.get(a))
        inc = pay_arm.literal(str(int(code) + 1))
        s.put(d, pay_arm.Status(f"(if {s.flags['eq']} then {inc} else {code})"))
    else:
        return pay_arm.execute(s, w, pc)
    return pc + 1


def walk(words, layout, step=execute):
    reached = set()
    lengths = []

    def path(state, pc, visited, depth):
        while pc != layout.head or not visited:
            arm.require(pc not in visited and 0 <= pc < len(words) and
                        len(visited) < 100 and len(lengths) < 128, "bad path or runaway fork")
            visited.add(pc)
            reached.add(pc)
            try:
                dest = step(state, words[pc], pc)
            except (ValueError, KeyError) as exc:
                raise ValueError(f"at instruction {pc}: {exc}") from exc
            if dest is None:
                lengths.append(len(visited))
                return state.ret()
            if isinstance(dest, tuple):
                test, yes, no = dest
                left = path(state.fork(), yes, visited.copy(), depth + 1)
                right = path(state, no, visited, depth + 1)
                pad = "  " * (depth + 1)
                return f"(if {test} then\n{pad}  {left}\n{pad}else\n{pad}  {right})"
            pc = dest
        lengths.append(len(visited))
        return state.more()

    tree = path(layout(), layout.head, set(), 0)
    return tree, reached, {"head": layout.head, "paths": len(lengths),
                           "longest": max(lengths), "sites": len(reached)}


def lift(raw):
    arm.require(len(raw) == 4 * 290, "expected 290 ARM64 instructions")
    words = struct.unpack("<290I", raw)
    fast, a, af = walk(words, Fast)
    slow, b, bs = walk(words, Slow)
    return fast, slow, {"fast": af, "slow": bs, "sites": len(a | b),
                        "sha256": sha256(raw).hexdigest()}


def generate(raw):
    fast, slow, report = lift(raw)
    template = Path(__file__).with_name("RoomIteration.lean.in").read_text(encoding="utf-8")
    for tag, expr in [("FAST", fast), ("SLOW", slow)]:
        template = template.replace("@" + tag + "@", expr)
        template = template.replace("@" + tag + "_RESULT@", execution.candidate(expr))
    checks, report["controls"] = controls(raw)
    return template.replace("@CONTROLS@", checks), report


def controls(raw):
    words = struct.unpack("<290I", raw)
    faults = [
        ("unsetCarry", 68, words[87], "true one 0 zero maint"),
        ("uninitializedSpill", 111, words[111] ^ (1 << 10), "true one 0 zero pay"),
        ("wrongLoop", 117, 0x54000001 + 32 * (130 - 117), "true two 0 zero pay"),
        ("badLinkSlot", 280, words[280] ^ (1 << 15), "false one 0 slow pay"),
    ]
    changes = [
        ("lostCarry", 87, 0xaa0d03ed, "true two 0 { zero with sl := top } maint",
         ".more 1 { zero with m := 1, sh := 1, wl := 1 }",
         ".more 1 { zero with m := 1, wl := 1 }"),
        ("assessmentRead", 105, words[105] ^ (1 << 5), "true one 0 zero { pay with af := 2 }",
         ".ret ⟨zero, 0, 3⟩", ".ret ⟨{ zero with p := 1, ql := 1, pl := 1 }, 1, 0⟩"),
        ("waiverPriority", 219, 0x52800061, "true one 0 zero { pay with w := top, s := 0 }",
         ".ret ⟨zero, 0, 1⟩", ".ret ⟨zero, 0, 3⟩"),
        ("acceptedOverflow", 194, words[194] ^ (1 << 24), "false one 0 full pay",
         ".ret ⟨full, 0, 5⟩", ".ret ⟨{ zero with p := 1, ql := 1 }, 1, 0⟩"),
        ("partialRollback", 271, words[271] ^ (1 << 10), "false one 0 full pay",
         ".ret ⟨full, 0, 5⟩", ".ret ⟨{ full with ql := top }, 0, 5⟩"),
        ("swappedSpills", 196, 0xa9006bf1, "false two 0 slow { pay with s := 2, c := 2, af := 2 }",
         ".more 1 { slow with p := 1, ql := 1, pl := 2 }",
         ".more 1 { slow with p := 1, ql := 2, pl := 1 }"),
    ]

    return control_examples(words, faults, changes)


def control_examples(words, faults, changes):
    def altered(pc, word):
        arm.require(word != words[pc], "unchanged iteration control")
        return f"(image.set {pc} {word:#x})"

    tests = []
    for name, pc, word, args in faults:
        tests.append(f"""theorem {name} :
    iterateWords {altered(pc, word)} {args} = none := by rfl""")
    for name, pc, word, args, real, mutant in changes:
        arm.require(real != mutant, "identical semantic observations")
        tests.append(f"""theorem {name} :
    iterateWords image {args} = some ({real}) ∧
    iterateWords {altered(pc, word)} {args} = some ({mutant}) := by
  constructor <;> rfl""")
    return "\n\n".join(tests), {"faults": [m[0] for m in faults],
                               "semantic": [m[0] for m in changes]}
