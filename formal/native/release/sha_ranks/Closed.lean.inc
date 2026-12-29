import ShaClosedModel
open Norito.Native.Flow Norito.Release.ShaEntry Norito.Release.ClosedSHA
open Norito.Native.ShaStream Norito.Native.StreamBounds
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ClosedFixture@0@
@1@@2@
def raw : Array Nat := #[@3@]
@4@@5@def atPC (p : Nat) : Option Norito.Release.ShaEntry.Event := do
  guard (@0@ ≤ p && p < @6@ && (p-@0@)%4 == 0)
@7@  return .op (← Norito.Release.Bounds.decode env false @0@ @6@ p (← raw[(p-@0@)/4]?))
def Child (p d k : Nat) : Prop := match p with
@8@  | _ => False
def Phase (p k : Nat) : Prop := match p with
@9@  | _ => False
abbrev Done := Completes atPC Child Phase
@10@theorem entryReturns : Done @0@ @11@ ∧ writes@12@.all (Norito.Native.PrivateWrites.valid (-@13@)) = true := ⟨p@0@, valid@12@⟩
open Lean in
run_cmd do
  for a in ← collectAxioms ``entryReturns do
    unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"
#print axioms entryReturns
end ClosedFixture@0@
