import Lean
@0@
namespace NativeUnitAdapter
open Norito.Release.Progress
def raw : List Nat := @1@
def run (code : List Nat) (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) := do
  let [.movz d v, .ret] ← decodeAll code | none
  let after := write regs d v
  return (after 30, after, sp, mem)
theorem unitAdapter (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) :
    run raw regs sp mem = some (regs 30, write regs 0 0, sp, mem) := by rfl
theorem changedResult (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) :
    run @2@ regs sp mem = some (regs 30, write regs 0 1, sp, mem) := by rfl
end NativeUnitAdapter
open Lean in
run_cmd do
  for nm in [``NativeUnitAdapter.unitAdapter,``NativeUnitAdapter.changedResult] do
    for ax in ← collectAxioms nm do
      unless #[`propext,`Quot.sound,`Classical.choice].contains ax do throwError "unexpected axiom {ax}"
#print axioms NativeUnitAdapter.unitAdapter
