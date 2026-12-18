import ResidualPhysicalAddresses
import ResidualPhysicalEntry
import ResidualPhysicalFast
import ResidualPhysicalChecked

/-!
Compose the common addressed machine without assuming arbitrary shapes
already have equal column lengths. Entry rejects mismatches before a
row can consume the physical count in X19. On every reached head that
count is the kind count and the same eight base identities are live.
-/
namespace NiuePay.A64.Residual.Physical
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def addressed : Paths where
  enter := enter
  row
    | .regular => fun n s d i r => at761 (fast n s i r) (resume .regular d)
    | .mixed => fun n s d i r => at805 (fast n s i r) (resume .mixed d)
    | .checked => fun n s d i r => at84 ⟨.checked,n,s,i,r,0⟩ (resume .checked d)

theorem equations (n : Lengths) (valid : n.valid) (h : Head) (s d : Totals)
    (i : Word) (r : Row) :
    addressed.row h n s d i r = Residual.machine.row h n s d i r := by
  have shape : ({n with kind := n.flags} : Lengths) = n :=
    congrArg (fun v => {n with kind := v}) valid.2.2.2.2.2.2.2
  cases h
  · exact (checked n s d i r).trans (congrArg (fun m => Checked.checked m s d i r) shape)
  · exact (regular n s d i r).trans (congrArg (fun m => Regular.regular m s d i r) shape)
  · exact (mixed n s d i r).trans (congrArg (fun m => run m s d i r) shape)

private theorem walkEq (n : Lengths) (s : Totals) (read : Nat → Option Row)
    (valid : n.valid) (fuel : Nat) (cut : Option Stop) :
    walk addressed n s read fuel cut = walk Residual.machine n s read fuel cut := by
  induction fuel generalizing cut with
  | zero => cases cut with
    | none => simp only [walk]
    | some cut => cases cut <;> simp only [walk]
  | succ fuel ih =>
    cases cut with
    | none => simp only [walk]
    | some cut =>
      cases cut with
      | done => simp only [walk]
      | loop h i d =>
        rw [walk, walk]
        cases read i.toNat with
        | none => rfl
        | some r =>
          simp only [equations n valid h s d i r]
          exact ih _

theorem agreement (n : Lengths) (s : Totals) (read : Nat → Option Row) (changes : Word) :
    Adaptive.walk addressed n s read n.kind.toNat (addressed.enter n s changes) =
      Adaptive.walk Residual.machine n s read n.kind.toNat (Residual.machine.enter n s changes) := by
  have start : addressed.enter n s changes = Residual.machine.enter n s changes := entry n s changes
  rw [start]
  by_cases valid : n.valid
  · exact walkEq n s read valid _ _
  · rw [Residual.equations.entry]
    simp only [Deferred.entrySpec, valid, if_false, tag]
    cases n.kind.toNat <;> simp only [walk]

#print axioms equations
#print axioms agreement
end NiuePay.A64.Residual.Physical
