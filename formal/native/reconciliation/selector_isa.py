"""Pass the linked residual kernel's sample words to the Lean decoder unchanged.

The caller identifies the complete image. No register, mask, address, tree
or threshold is decoded here. Word 749 is the first scalar count compare.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
START, END = 171, 749
PRINTS = {
    "SelectorISACode": ("Selector.ISA", ""),
    "SelectorISA": ("Selector.ISA", "samePrefix"),
    "SelectorISAProof": ("Selector.ISA", "result count agreement"),
}

CONTROLS = {
    "SelectorISAControls": ("Selector.ISA.Controls",
                            "baseline mask high unknown extract overrun width spill uninitialized"),
}


def _validate(words):
    if len(words) < END or any(type(w) is not int or not 0 <= w < 2**32 for w in words):
        raise ValueError("expected an ARM64 instruction stream through the selector")


def modules(words):
    _validate(words)
    lines = ["import AdaptiveSelectorRelease", "namespace NiuePay.Selector.ISA",
             "def code : List Nat := ["]
    lines.append(",\n".join("  " + ", ".join(hex(w) for w in words[i:min(i+8, END)])
                            for i in range(START, END, 8)))
    lines += ["]", "end NiuePay.Selector.ISA"]
    return {name: ("\n".join(lines) + "\n").encode() if name == "SelectorISACode" else
            (HERE / (name + ".lean")).read_bytes() for name in PRINTS}


def controls(words):
    """Make the kernel edit the linked words, bypassing the image hash gate.

    MOVZ W8,#0 and the incorrect high-half widening both lose the first
    transition. The remaining edits change the pointer destination, EXT
    immediate, input offset (242 + 16 > 257), lane width, spill offset or
    direction of a pair transfer before either slot has been initialized.
    """
    _validate(words)
    src = f"""import SelectorISAProof
namespace NiuePay.Selector.ISA.Controls
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

def edited (pc mask : Nat) : List Nat :=
  code.modify (pc - {START}) fun word => word ^^^ mask

-- Exactly one transition, in the first low byte. The two valid edits
-- independently lose that transition at the final scalar result.
def pulse : Bytes := fun i => if i = 0 then 11 else 7

theorem baseline : run code pulse = some 1 := by
  rw [result]
  rfl

theorem mask : run (edited 182 0x20) pulse = some 0 := by rfl
theorem high : run (edited 185 0x40000000) pulse = some 0 := by rfl

theorem unknown (k : Bytes) : run (edited 171 1) k = none := by rfl
theorem extract (k : Bytes) : run (edited 174 0x800) k = none := by rfl
theorem overrun (k : Bytes) : run (edited 175 0xe3000) k = none := by rfl
theorem width (k : Bytes) : run (edited 179 0x180000) k = none := by rfl
theorem spill (k : Bytes) : run (edited 201 0x40000) k = none := by rfl
theorem uninitialized (k : Bytes) : run (edited 201 0x400000) k = none := by rfl

"""
    names = CONTROLS["SelectorISAControls"][1].split()
    src += "".join(f"#print axioms {name}\n" for name in names)
    return {"SelectorISAControls": (src + "end NiuePay.Selector.ISA.Controls\n").encode()}
