import LoanLoopsReceiptEarlier

/-! Alignment separates programs with the right annotations from
programs with the right annotations at the issued statement sites. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Sequence.Certificates.Link.Combined

theorem mismatch {label : String} {x : Stream} {doc tree : J} {r : Report}
    {m : Identity.Manifest} {p : Schema.Program} {plan : Plan} {i : Nat} {n : Need}
    (head : ledger doc = some m) (known : Schema.decode tree = some p)
    (code : compile p r.shape = some plan)
    (demand : plan.rows[i]? = some n) (bad : (names m)[i]? ≠ some n.id) :
    inspect label x doc tree ≠ some r := by
  intro ok
  obtain ⟨other,q,table,auth,_,decoded,parsed,claims⟩ := inspect_iff.mp ok
  cases Option.some.inj (head.symm.trans (authenticate_iff.mp auth).2.1)
  cases Option.some.inj (known.symm.trans decoded)
  cases Option.some.inj (code.symm.trans parsed)
  apply bad
  rw [claims.1,List.getElem?_map,demand]
  rfl

def shifted := alter program fun s => {s with site := 91}

def changedInfo : Report := ⟨LoopCheck.first,(LoopCheck.inspect shifted LoopCheck.first).getD []⟩

theorem annotation_only : verify shifted = some changedInfo := by
  apply verify_iff.mpr
  refine ⟨?_,?_⟩
  · apply (Recognize.recognize_iff _ _).mpr
    exact ⟨Recognize.first,(Recognize.connected_iff _).mp (by core_refl),
      by core_refl,by core_refl⟩
  · core_refl

def changedPlan : Plan := (compile shifted LoopCheck.first).getD ⟨[],0,0,0,0,0⟩

theorem moved {label : String} {x : Stream} {tree : J} (source : Schema.decode tree = some shifted) :
    inspect label x Second.tree tree ≠ some changedInfo := by
  apply mismatch (plan := changedPlan) (i := 16) (n := one 91 "invariant_entry")
    Recognize.Issuance.header source
  · core_refl
  · core_refl
  · intro same
    have real : (names Second.manifest)[16]? = some (one 3 "invariant_entry").id := by core_refl
    rw [real] at same
    have diff : (one 3 "invariant_entry").id ≠ (one 91 "invariant_entry").id := by decide +kernel
    exact diff (Option.some.inj same)

#print axioms mismatch
#print axioms annotation_only
#print axioms moved
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
