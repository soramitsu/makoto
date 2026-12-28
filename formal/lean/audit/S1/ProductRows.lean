import DataCertSteps

/-!
The two signs of each negated equality. The outer invariant reduces to
the inner loop's exit test. The inner invariant uses the old product
column, the old invariant and both increment assignments. Only rows with
nonzero weight are listed here. The receipt replay must prove the full
matrix and witness produce these exact host arguments.
-/
namespace Makoto.S1.Raw.Full.Goal.Cert.Product
open NativeProof
open NativeProof.EvidenceReplay (Matrix Weights)
set_option autoImplicit false
set_option maxRecDepth 65536

def unitWeights (m : Matrix) : Weights := List.replicate m.length 1

def Ok (m : Matrix) : Prop := MixedReceipt.invoke Steps.checker 16384 m (unitWeights m) = true

theorem refute {m : Matrix} (ok : Ok m) (xs : List Int)
    (width : ∀ r ∈ m, r.length = xs.length + 1) :
    ¬ (∀ r ∈ m, 0 ≤ NativeProof.value (HostMatrix.sourceRow r) xs) := by
  unfold Ok MixedReceipt.invoke at ok
  cases called : HostMatrixSource.build m (unitWeights m) with
  | reject | limit => rw [called] at ok; contradiction
  | invoke data chosen cols =>
    rw [called] at ok
    have rect := (HostMatrix.dispatch _ _ called).2.2.2.1
    have colsEq : xs.length + 1 = cols := by
      cases m with
      | nil => cases called
      | cons r _ => exact (width r (by simp)).symm.trans (rect r (by simp))
    let k := Steps.checker
    exact HostMatrix.signed k.program k.entryId k.addId k.productId k.compareId 16384
      k.entry k.adder k.product k.cmp _ _ _ _ _ called xs colsEq (of_decide_eq_true ok)

def outer0 : Matrix :=
  [[-1,0,0,-1,1,0,0,0,0,0,0,0,0],
   [0,0,0,1,-1,0,0,0,0,0,0,0,0]]

def outer1 : Matrix :=
  [[-1,0,0,1,-1,0,0,0,0,0,0,0,0],
   [0,0,0,-1,1,0,0,0,0,0,0,0,0]]

def inner0 : Matrix :=
  [[-1,0,-1,0,-1,1,0,0,0,0,0,0,0,0,0],
   [0,0,1,0,0,0,0,0,0,0,0,-1,1,0,0],
   [1,0,0,0,0,0,0,0,0,0,0,1,0,-1,0],
   [0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0],
   [-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,1],
   [0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1]]

def inner1 : Matrix :=
  [[-1,0,1,0,1,-1,0,0,0,0,0,0,0,0,0],
   [0,0,-1,0,0,0,0,0,0,0,0,1,-1,0,0],
   [-1,0,0,0,0,0,0,0,0,0,0,-1,0,1,0],
   [0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0],
   [1,0,0,0,0,0,0,0,0,0,0,0,1,0,-1],
   [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1]]

end Makoto.S1.Raw.Full.Goal.Cert.Product
