import WriteFrame
import Lean
namespace ClosedFrame@0@
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedVariables false
@1@
def raw : Array Nat := #@2@
def entry := @3@
def domains : Norito.Native.Flow.Env := ⟨#@4@,#@5@,#@6@,#[]⟩
def actual @7@ : List (Nat × Bool) :=
@8@
def fixed : List (Nat × Bool) := @9@
def calls : List (Nat × Nat) := @10@
theorem guarded @7@ : actual @11@ = fixed := by
  unfold actual fixed; simp +zetaDelta
theorem fixedRun : WriteFrame.trace domains entry raw @12@ entry fixed = some calls := by decide +kernel
@13@def child (sp : BitVec 64) : Nat × Nat → Prop
@14@  | _ => False
def children (sp : BitVec 64) : List (Nat × Nat) → Prop
  | [] => True
  | site::rest => child sp site ∧ children sp rest
theorem nativeReturns @7@ (sp : BitVec 64) (room : @15@ < sp) :
    WriteFrame.trace domains entry raw @12@ entry (actual @11@) = some calls ∧
    children sp calls ∧ WriteFrame.propositionOf (closed@0@ @11@) := by
  rw [guarded]
  refine ⟨fixedRun, ?_, closed@0@ @11@⟩
  exact @16@
end ClosedFrame@0@
open Lean in
run_cmd do
  let allowed := (← collectAxioms ``WriteFrame.nativeReturns) ++ #[`propext,`Quot.sound,`Classical.choice]
  for ax in ← collectAxioms ``ClosedFrame@0@.nativeReturns do
    unless allowed.contains ax do throwError "unexpected axiom {ax}"
#print axioms ClosedFrame@0@.nativeReturns
