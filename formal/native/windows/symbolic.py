"""Expose the loaded PE fields to symbolic proofs after a kernel equality check."""

import pe


def parsed(arch: str, image: pe.Image) -> str:
    """Emit the image and its equality to the existing raw-file definition program."""
    def pointer(value):
        if isinstance(value, int):
            return f".image {value}"
        return f".api .{value[0].lower()}{value[1:]}"

    arm = {"x86_64": "false", "aarch64": "true"}[arch]
    base, code = image.code
    sections = ", ".join(f"({va}, {len(data)}, 0x{data[::-1].hex()})" for va, data in image.data)
    slots = ", ".join(f"({va}, {pointer(value)})" for va, value in image.pointers.items())
    return f"""
def parsed : Image where
  arm := {arm}
  entry := {image.entry}
  base := {base}
  code := fetch {arm} {base} {len(code)} 0x{code[::-1].hex()}
  sections := [{sections}]
  pointers := [{slots}]

-- Give the kernel Eq.refl (some parsed). It must reduce the PE loader on
-- the original file and check that the result is definitionally equal.
theorem parsed_eq : program = some parsed := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← goal.getType).eq? | failure
    goal.assign (← Lean.Meta.mkEqRefl rhs)
"""
