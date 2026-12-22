import audit.NativeProof.VectorSlice
import audit.NativeProof.IntervalVerdict
import audit.NativeProof.BoundsReceipt
import audit.NativeProof.EvidencePreparation
import audit.NativeProof.EvidenceRead

/-!
Bounds provenance at main::fan#s5.precondition.2. The independent
derivation uses only three of the original premises. It neither assumes
the requested inequalities nor reads them from the matrix or witness.
-/
namespace NativeProof.VectorSlice.Bounds
open IntervalArithmetic EvidenceReplay Makoto.Seq Makoto.V2

-- Slots 1 through 3 are the lower endpoint, upper endpoint and
-- original element count. Slots 0, 4, 5 and 6 represent literals.
private def literal : Nat → Int
  | 4 => 2
  | 5 => 4
  | 6 => 6
  | _ => 0

def initial : Store := fun i =>
  if i = 1 ∨ i = 2 ∨ i = 3 then unknown else IntervalArithmetic.exact (literal i)

def assignment (v : Vec Int) (lo hi : Int) (i : Nat) : Int :=
  if i = 1 then lo else if i = 2 then hi else if i = 3 then len v.elems else literal i

private theorem consistent (v : Vec Int) (lo hi : Int) :
    Consistent (assignment v lo hi) initial := by
  intro i
  simp only [initial]
  split
  · exact unknown_contains _
  · apply (exact_iff _ _).mpr
    simp only [assignment]
    grind

def Valid (fs : List Comparison) (v : Vec Int) (lo hi : Int) :=
  ∀ f ∈ fs, f.1.holds (assignment v lo hi f.2.1) (assignment v lo hi f.2.2)

/-- H3 fixes the element count, H10 and H12 fix the checked endpoint
    temporaries. The list preserves the original hypothesis order. -/
def facts : List Comparison := [(.equal,3,6),(.equal,1,4),(.equal,2,5)]

theorem fromPremises (v : Vec Int) (lo hi : Int)
    (h3 : len v.elems = 6) (h10 : lo = 2) (h12 : hi = 4) : Valid facts v lo hi := by
  intro c member
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact h3
  · exact h10
  · exact h12

def check (fs : List Comparison) (p : Proposition) : Bool :=
  proveRange (fun _ => false) (learnRound fs initial) 4 p

def infer (fs : List Comparison) : Bool :=
  check fs (.cmp .le 0 1) && check fs (.cmp .lt 1 2) && check fs (.cmp .le 2 3)

theorem inferred (fs : List Comparison) (v : Vec Int) (lo hi : Int)
    (premises : Valid fs v lo hi) (accepted : infer fs = true) :
    0 ≤ lo ∧ lo < hi ∧ hi ≤ len v.elems := by
  have ok : Consistent (assignment v lo hi) (learnRound fs initial) :=
    scan_sound _ _ (consistent v lo hi) _ fun f h => premises f (List.mem_reverse.mp h)
  have sound (p : Proposition) (proof : check fs p = true) :=
    proves_sound (fun _ => false) (fun _ => False) _ _ ok (by simp) 4 p proof
  simp only [infer,Bool.and_eq_true] at accepted
  exact ⟨sound _ accepted.1.1,sound _ accepted.1.2,sound _ accepted.2⟩

theorem lower : check facts (.cmp .le 0 1) = true := by decide +kernel
theorem strict : check facts (.cmp .lt 1 2) = true := by decide +kernel
theorem upper : check facts (.cmp .le 2 3) = true := by decide +kernel

theorem sufficient : infer facts = true := by rw [infer,lower,strict,upper]; rfl

/-- In the three-premise projection, dropping any equality leaves a
    bound unproved. Changing the upper endpoint to two makes it empty. -/
theorem missing_or_empty :
    infer [(.equal,1,4),(.equal,2,5)] = false ∧
    infer [(.equal,3,6),(.equal,2,5)] = false ∧
    infer [(.equal,3,6),(.equal,1,4)] = false ∧
    infer [(.equal,3,6),(.equal,1,4),(.equal,2,4)] = false := by decide +kernel

def prepared (bytes : Bytes) : Option Cert := do
  let c ← EvidenceRead.read bytes
  guard (EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared = some .vector_slice)
  return c

def replay (fs : List Comparison) (kernel : DirectAffineGoal.Kernel) (expected : Expected)
    (bytes : Bytes) : Option Unit :=
  accept prepared EvidenceWire.canonical BoundsReceipt.route (MixedReceipt.invoke kernel 2048)
    expected (infer fs) bytes

theorem checked (fs : List Comparison) (kernel : DirectAffineGoal.Kernel)
    (expected : Expected) (bytes : Bytes) (ok : replay fs kernel expected bytes = some ())
    (v : Vec Int) (lo hi : Int) (premises : Valid fs v lo hi) :
    production v lo hi ∧ len (list_slice v.elems lo hi) > 0 := by
  obtain ⟨c,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  have established := (BoundsReceipt.selected _ c ms success.regenerated).2
  have verified := inferred fs v lo hi premises established
  exact ⟨verified,nonempty v lo hi verified⟩

end NativeProof.VectorSlice.Bounds
