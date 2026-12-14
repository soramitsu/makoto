"""Require explicit returning counterexamples and separate faults for altered payment code."""
from pathlib import Path
import struct

if __package__:
    from . import arm
else:
    import arm


def module(raw):
    words = struct.unpack("<187I", raw)
    template = Path(__file__).with_name("PayControls.lean.in").read_text(encoding="utf-8")
    code = []
    faults = [
        ("largeFrame", 0, 0xd10203ff, "good zero"),
        ("unsetCarry", 53, 0x1a9f37ef, "good 0 zero pay"),
        ("lengthAsIndex", 53, words[53] ^ (1 << 16), "good 0 zero maint"),
        ("wrongLinkSlot", 171, words[171] ^ (1 << 15), "good 0 zero pay"),
    ]
    # Check both status values and the unchanged record. A decoder rejection,
    # any other status or any accumulator change fails these controls.
    priority = [
        ("waivedStatus", 149, 0x528000cf, "{ pay with c := 0, w := 1 }", 3, 6),
        ("unknownOverflow", 152, 0x528000c1, "{ pay with k := 2, s := 0, w := top }", 1, 6),
        ("waivedOverflow", 152, 0x52800061, "{ pay with s := 0, w := top }", 1, 3),
        ("maintenanceMismatch", 156, 0x52800041, "{ maint with s := 0 }", 1, 2),
        ("paymentMismatch", 160, 0x52800061, "{ pay with s := 0 }", 1, 3),
    ]
    semantic = [
        ("acceptCarry", 63, words[63] ^ 1, "good 0 zero { maint with s := 0, c := 1, w := top }"),
        ("rejectUpperFlag", 64, 0x12000dfe, "good 0 zero { maint with f := 12 }"),
        ("dropPaymentFlag", 96, 0x120009eb, "good 0 zero pay"),
        ("wrongAssessment", 104, 0xf876784b, "good 0 zero { pay with af := 2 }"),
        ("dropLowCarry", 72, words[72] ^ (1 << 29), "good 0 { zero with sl := top } maint"),
        ("acceptWaiverOverflow", 83, words[83] ^ (1 << 24),
         "good 0 { zero with wh := top, wl := top } maint"),
        ("acceptPaymentOverflow", 117, words[117] ^ (1 << 24),
         "good 0 { zero with ph := top, pl := top } pay"),
        ("corruptRollback", 185, 0xaa1903ef, "good 0 { zero with ph := top, pl := top } pay"),
    ]

    def altered(pc, word):
        arm.require(word != words[pc], "unchanged payment control")
        return f"(payImage.set {pc} {word:#x})"

    for name, pc, word, args in faults:
        run = "payEntryRun" if pc == 0 else "payIterationRun"
        code.append(f"theorem {name} : {run} {altered(pc, word)} {args} = none := by rfl")
    for name, pc, word, row, expected, wrong in priority:
        arm.require(expected != wrong, "unchanged diagnostic")
        code.append(f"""theorem {name} :
    payIterationRun payImage good 0 zero {row} = some (.ret ⟨zero, 0, {expected}⟩) ∧
    payIterationRun {altered(pc, word)} good 0 zero {row} = some (.ret ⟨zero, 0, {wrong}⟩) := by
  constructor <;> rfl""")
    for name, pc, word, args in semantic:
        code.append(f"""theorem {name} :
    disagrees (payIterationRun {altered(pc, word)} {args})
      (referenceIteration step {args}) = true := by decide +kernel""")
    return (template.replace("@TESTS@", "\n\n".join(code)),
            {"faults": [x[0] for x in faults], "semantic": [x[0] for x in priority + semantic]})
