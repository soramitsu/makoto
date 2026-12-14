"""Kernel-reduced counterexamples for altered carry words and faulting ABI inputs."""
from pathlib import Path
import struct

if __package__:
    from . import arm
else:
    import arm


def module(raw):
    words = struct.unpack("<179I", raw)
    header = Path(__file__).with_name("CarryControls.lean.in").read_text(encoding="utf-8")
    code = []
    # For the semantic edits, require a real, nonfaulting wrong result.
    # For the others, require the interpreter to stop instead of returning.
    edits = [
        ("shortFrame", 0, 0xd101c3ff, "good zero", True),
        ("noLowFlags", 84, words[84] ^ (1 << 29), "good 0 { zero with sl := top } maint", False),
        ("wrongHighRegister", 85, words[85] ^ (1 << 5),
         "good 0 { zero with sl := top } maint", False),
        ("refuseOnSuccess", 87, words[87] ^ (1 << 24), "good 0 zero maint", False),
        ("ignoreWaivedOverflow", 97, words[97] ^ (1 << 24),
         "good 0 { zero with wh := top, wl := top } maint", False),
        ("commitFailedPayment", 132, words[132] ^ (1 << 24),
         "good 0 { zero with ph := top, pl := top } pay", False),
        ("indexAsPointer", 112, 0xaa1603ea, "good 0 zero pay", True),
        ("staleFlags", 124, words[124] ^ (1 << 29), "good 0 { zero with ql := top } pay", False),
        ("wrongReturnAddress", 165, words[165] ^ (1 << 15), "good 0 zero pay", True),
    ]
    for name, pc, word, args, fault in edits:
        arm.require(word != words[pc], "unchanged carry control")
        run = "carryEntryRun" if pc == 0 else "carryIterationRun"
        actual = f"{run} (carryImage.set {pc} {word:#x}) {args}"
        if fault:
            code.append(f"theorem {name} : {actual} = none := by rfl")
        else:
            code.append(f"""theorem {name} :
    disagrees ({actual}) (referenceIteration step {args}) = true := by decide +kernel""")
    return (header.replace("@TESTS@", "\n".join(code)),
            {"faults": [x[0] for x in edits if x[-1]], "semantic": [x[0] for x in edits if not x[-1]]})
