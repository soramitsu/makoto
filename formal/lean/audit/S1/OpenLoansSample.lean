import OpenLoans
import OpenLoansCase0
import OpenLoansCase1
import OpenLoansCase2
import OpenLoansTags

/-! The complete observed release with three procedures, beginning
at a nonempty unit entry. Only decoded arithmetic evidence is used. -/
namespace Makoto.S1.CoreVC.Native.OpenLoans.Sample
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
open NativeProof Windows

def plans := [Case0.plan,Case1.plan,Case2.plan]
theorem inferred : Mixed.plans observed.goals receipts = some plans := by
  change Mixed.plans [Goal0.goal,Goal1.goal,Goal2.goal] [proof0,proof1,proof2] = _
  simp only [Mixed.plans,Case0.inferred,Case1.inferred,Case2.inferred]
  rfl

theorem replay : series Example.kernel header.base observed.goals receipts plans = true := by
  change series Example.kernel base [Goal0.goal,Goal1.goal,Goal2.goal]
    [proof0,proof1,proof2] [Case0.plan,Case1.plan,Case2.plan] = true
  simp only [series,Case0.accepted.1,Case1.accepted.1,Case2.accepted.1,Bool.and_self]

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
      table,interpreted,observed.goals,generated,receipts,assigned,plans,inferred,
      ⟨⟨⟨⟨manifest_encoded,encoded',exact_names,identities⟩,named⟩,by rw [inventory];exact wellFormed⟩,
      by rw [inventory];exact formatted_ok⟩,replay⟩
  rw [check,pass]
  rfl

theorem verified : Ledger Example.kernel preludeBytes pkg table ∧
    Mutable.OpenLoans.Verified prog table := checked accepted projected interpreted

def readFn (i : Nat) : Option Mutable.Fn := do
  let .proc f ← table[i]? | none
  return f

def put := (readFn 5).get (by core_refl)
def update := (readFn 6).get (by core_refl)
def mainFn := (readFn 7).get (by core_refl)

theorem positions : table[5]? = some (.proc put) ∧ table[6]? = some (.proc update) ∧
    table[7]? = some (.proc mainFn) ∧ prog.entry = some 7 :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl⟩

theorem everyWord (x y : Int) (hx : wf x) (hy : wf y) :
    (∃ t h v, Makoto.S1.Run (Mutable.program table) (Mutable.block 6 update) (initial [x,y]) t (.ret v) h ∧
      h ∧ t 0 = some y ∧ t 1 = some y) ∧
    ∀ t h v, Makoto.S1.Run (Mutable.program table) (Mutable.block 6 update) (initial [x,y]) t (.ret v) h →
      h ∧ t 0 = some y ∧ t 1 = some y := by
  have adm : pre update.base (initial [x,y]) :=
    ⟨[x,y],rfl,(show update.base.arity = 2 by core_refl).symm,by simp [hx,hy],by
      rw [show update.base.requires = [] by core_refl]; simp [Bridge.clauses]⟩
  obtain ⟨_,⟨u,w,g,completed,_⟩,all⟩ := verified.2.procedure positions.2.1 adm
  suffices safety : ∀ t h v, Makoto.S1.Run (Mutable.program table) (Mutable.block 6 update)
      (initial [x,y]) t (.ret v) h → h ∧ t 0 = some y ∧ t 1 = some y from
    ⟨⟨u,g,w,completed,safety _ _ _ completed⟩,safety⟩
  intro t h v ran
  obtain ⟨truth,ok⟩ := all t _ h ran
  obtain ⟨_,eq,frame,_,post⟩ := ok.resolve_left (by simp)
  cases eq
  have frozen : t 1 = some y := frame.frozen 1 (by decide +kernel) (by decide +kernel)
  have alive : (t 0).isSome = true := frame.live 0 (by decide +kernel)
  have clause := post (.binary .eq (.reg 0) (.reg 3)) (by
    rw [show update.base.ensures = [.binary .eq (.reg 0) (.reg 3)] by core_refl]
    exact List.mem_cons_self)
  obtain ⟨z,hit⟩ := Option.isSome_iff_exists.mp alive
  have same := clause.2
  change (if (t 0).getD 0 = y then (1 : Int) else 0) = 1 at same
  simp [hit] at same
  exact ⟨truth,by rw [hit,same],frozen⟩

#print axioms inferred
#print axioms replay
#print axioms accepted
#print axioms verified
#print axioms positions
#print axioms everyWord
end Makoto.S1.CoreVC.Native.OpenLoans.Sample
