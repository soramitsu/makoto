import Combined
import CombinedCase0
import CombinedCase1
import CombinedCase2
import CombinedCase3
import CombinedTags

/-! The complete observed release for Pass, including the mixed call in Forward. Only decoded arithmetic evidence is used. -/
namespace Makoto.S1.CoreVC.Native.Combined.Sample
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
open NativeProof Windows
open OpenLoans (series Ledger)

def selectedPlans := [Case0.plan,Case1.plan,Case2.plan,Case3.plan]
theorem inferred : Combined.plans observed.goals receipts = some selectedPlans := by
  change Combined.plans [Goal0.goal,Goal1.goal,Goal2.goal,Goal3.goal] [proof0,proof1,proof2,proof3] = _
  simp only [Combined.plans,Mixed.plans,Case0.inferred,Case1.inferred,Case2.inferred,Case3.inferred]
  rfl

theorem replay : series Example.kernel header.base observed.goals receipts selectedPlans = true := by
  change series Example.kernel base [Goal0.goal,Goal1.goal,Goal2.goal,Goal3.goal]
    [proof0,proof1,proof2,proof3] [Case0.plan,Case1.plan,Case2.plan,Case3.plan] = true
  simp only [series,Case0.accepted.1,Case1.accepted.1,Case2.accepted.1,Case3.accepted.1,Bool.and_self]

theorem accepted : check Example.kernel preludeBytes pkg = true := by
  have pass : inspect Example.kernel preludeBytes pkg = some true := by
    simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    have encoded' : CoreBytes.encode 256 json = some (Verify.packBytes octets) := by rw [packed,encoded]
    have inventory : Mixed.inventory observed.goals = observed := by
      unfold Mixed.inventory
      rw [lines_aligned]
      rfl
    exact ⟨doc,manifest_read,header,header_read,refs,labels_read,json,parsed,prog,decoded,
      table,interpreted,observed.goals,generated,receipts,assigned,selectedPlans,inferred,
      ⟨⟨⟨⟨manifest_encoded,encoded',exact_names,identities⟩,named⟩,by rw [inventory];exact wellFormed⟩,
      by rw [inventory];exact formatted_ok⟩,replay⟩
  rw [check,pass]
  rfl

theorem verified : Ledger Example.kernel preludeBytes pkg (table.map Linear.erase) ∧
    Linear.Combined.Verified prog table := (Combined.checked accepted projected interpreted)

def selected : Option Linear.Routine := do
  let .routine r ← table[6]? | none
  return r
def forward := selected.get (by core_refl)

theorem position : table[6]? = some (.routine forward) ∧ forward.start = [0,1] := by
  constructor <;> core_refl


theorem everyWord (x y dst src n : Int) (hx : wf x) (hy : wf y)
    (hd : wf dst) (hs : wf src) (hn : wf n) :
    Linear.Combined.Result table 6 forward (initial [x,y,dst,src,n]) := by
  have adm : pre forward.fn.base (initial [x,y,dst,src,n]) :=
    ⟨[x,y,dst,src,n],rfl,(show forward.fn.base.arity = 5 by core_refl).symm,
      by simp [hx,hy,hd,hs,hn],by
      rw [show forward.fn.base.requires = [] by core_refl]
      simp [Bridge.clauses]⟩
  exact verified.2.procedures _ _ _ position.1 adm

theorem cleanup (x y dst src n : Int) (hx : wf x) (hy : wf y)
    (hd : wf dst) (hs : wf src) (hn : wf n) :
    ∃ out v g owners, Linear.Combined.CompleteTrace table 6 forward
      (initial [x,y,dst,src,n]) out v g owners ∧ g ∧
      Mutable.post forward.fn (initial [x,y,dst,src,n]) out v ∧ ∀ i, owners i = none := by
  have all := everyWord x y dst src n hx hy hd hs hn
  obtain ⟨out,v,g,t,j⟩ := all.existsReturn
  obtain ⟨proof,post,_,empty⟩ := all.post out v g t j
  exact ⟨_,_,_,_,j,proof,post,empty⟩

#print axioms inferred
#print axioms replay
#print axioms accepted
#print axioms verified
#print axioms position
#print axioms everyWord
#print axioms cleanup
end Makoto.S1.CoreVC.Native.Combined.Sample
