import OpenBoxes
import OpenBoxesCase0
import OpenBoxesCase1
import OpenBoxesTags

/-! The complete observed release for Split, with cleanup
on both branches. Only decoded arithmetic evidence is used. -/
namespace Makoto.S1.CoreVC.Native.OpenBoxes.Sample
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
open NativeProof Windows
open OpenLoans (series Ledger)

def plans := [Case0.plan,Case1.plan]
theorem inferred : Mixed.plans observed.goals receipts = some plans := by
  change Mixed.plans [Goal0.goal,Goal1.goal] [proof0,proof1] = _
  simp only [Mixed.plans,Case0.inferred,Case1.inferred]
  rfl

theorem replay : series Example.kernel header.base observed.goals receipts plans = true := by
  change series Example.kernel base [Goal0.goal,Goal1.goal]
    [proof0,proof1] [Case0.plan,Case1.plan] = true
  simp only [series,Case0.accepted.1,Case1.accepted.1,Bool.and_self]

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
      table,interpreted,(),by simp [guard,eligible],observed.goals,generated,receipts,assigned,plans,inferred,
      ⟨⟨⟨⟨manifest_encoded,encoded',exact_names,identities⟩,named⟩,by rw [inventory];exact wellFormed⟩,
      by rw [inventory];exact formatted_ok⟩,replay⟩
  rw [check,pass]
  rfl

theorem verified : Ledger Example.kernel preludeBytes pkg (table.map Linear.erase) ∧
    Linear.OpenBoxes.Verified prog table := checked accepted projected interpreted

def selected : Option Linear.Routine := do
  let .routine r ← table[7]? | none
  return r
def branch := selected.get (by core_refl)

theorem position : table[7]? = some (.routine branch) ∧ branch.start = [0,1] := by
  constructor <;> core_refl

theorem everyWord (x y n : Int) (hx : wf x) (hy : wf y) (hn : wf n) :
    Linear.OpenBoxes.Result table 7 branch (initial [x,y,n]) := by
  have adm : pre branch.fn.base (initial [x,y,n]) :=
    ⟨[x,y,n],rfl,(show branch.fn.base.arity = 3 by core_refl).symm,by simp [hx,hy,hn],by
      rw [show branch.fn.base.requires = [] by core_refl]; simp [Bridge.clauses]⟩
  exact verified.2.procedures _ _ _ position.1 adm

theorem cleanup (x y n : Int) (hx : wf x) (hy : wf y) (hn : wf n) :
    ∃ out v g owners, Linear.OpenBoxes.Joint (Linear.OpenBoxes.program table)
      (Mutable.block 7 branch.fn) branch.plan (initial [x,y,n]) out (.ret v) g
      (Linear.project [0,1] (initial [x,y,n])) owners ∧
      g ∧ Mutable.post branch.fn (initial [x,y,n]) out v ∧ ∀ i, owners i = none := by
  have all := everyWord x y n hx hy hn
  obtain ⟨out,v,g,t,j⟩ := all.existsReturn
  obtain ⟨proof,post,_,empty⟩ := all.returns out v g t j
  rw [← position.2]
  exact ⟨_,_,_,_,j,proof,post,empty⟩

#print axioms inferred
#print axioms replay
#print axioms accepted
#print axioms verified
#print axioms position
#print axioms everyWord
#print axioms cleanup
end Makoto.S1.CoreVC.Native.OpenBoxes.Sample
