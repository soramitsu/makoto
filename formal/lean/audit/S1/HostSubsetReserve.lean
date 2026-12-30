import HostSubsetLimit
import HostSourceReserve
import DataSubsetProof

/-! Lift any verified ordinary selection to the allocation machine on the
    original program. Keep both the budget-limited and terminating clauses
    of the package contract, with just the function index fixed. -/
namespace Makoto.S1.HostReserve.VC.Package
open Schema Raw.Full Raw.Full.Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable [Meaning] {p : Schema.Program} {keep : Nat → Bool} {next i : Nat}

def slot (test : TestEntry) (p : Schema.Program) (next i : Nat) : Prop :=
  ∀ (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ (b : Raw.Budget), 0 < b.depth → ∀ obs w,
        test p ⟨i,args,b,0,next,w,input⟩ obs true (promises args)) ∧
      (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
        0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs w,
        test p ⟨i,args,b,0,next,w,input⟩ obs false (promises args))

theorem everySlot (test : TestEntry) : covers test p next ↔ ∀ i, slot test p next i := Iff.rfl

theorem slotIff : slot goals p next i ↔ slot Bound.verified p next i := by
  have same : goals = Bound.verified := by
    funext p a obs limit post
    exact propext Bound.exactCheck
  rw [same]

/-- The allocation transfer depends only on package correctness for
    the projected program. Its bodies may use different proof rules. -/
theorem projectedSlot (layout : wide p = wide (Subset.program p keep))
    (correct : Raw.Full.Goal.Package.Correct (Subset.program p keep))
    (hosts : Machine.VC.NoHostBodies p = true) (heap : Bridge.declarations p = true)
    (selected : keep i = true) : slot goals p next i := by
  intro f code fn body args good pre input
  have req := (Requires.withLayout (p := p) (q := Subset.program p keep) rfl layout f args).mp pre
  have proof := correct i f code args input (Subset.kept fn selected) body (Subset.admissible good) req
  have ext := Subset.extension p keep
  constructor
  · intro b depth obs w
    apply StaticFlow.SourceReserve.transfer heap
    apply Machine.VC.functionIff.mp
    apply Machine.VC.liftEntry hosts depth fn
    rcases proof.1 b (Bound.threshold b) with ⟨out,ran,post,_⟩|⟨site,ticks,limit⟩
    · rw [Calls.Extend.enter ext ran]
      exact (Promises.withLayout (p := p) (q := Subset.program p keep) rfl layout f args _ _).mpr post
    · rw [Calls.Extend.enterLimit ext limit]
      exact ⟨rfl,rfl⟩
  · intro finite
    obtain ⟨d,t,all⟩ := proof.2 finite
    refine ⟨d,t,fun b pos room enough obs w => ?_⟩
    apply StaticFlow.SourceReserve.transfer heap
    apply Machine.VC.functionIff.mp
    apply Machine.VC.liftEntry hosts pos fn
    obtain ⟨out,ran,post,_⟩ := all b room enough (Bound.threshold b) (by
      simp [Raw.rank,Raw.charge,Raw.bill,Raw.cost,Raw.start,Bound.threshold] <;> omega)
    rw [Calls.Extend.enter ext ran]
    exact (Promises.withLayout (p := p) (q := Subset.program p keep) rfl layout f args _ _).mpr post

theorem subsetSlot (checked : Subset.check p keep = true) (proofs : Subset.AllGoals p keep)
    (hosts : Machine.VC.NoHostBodies p = true) (heap : Bridge.declarations p = true)
    (selected : keep i = true) : slot goals p next i := by
  have settled := Subset.settled checked proofs
  simp only [Subset.check,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨layout,accepted⟩,levels⟩,_⟩ := checked
  exact projectedSlot layout (Raw.Full.Goal.Package.correctOfSettled accepted levels settled)
    hosts heap selected

end Makoto.S1.HostReserve.VC.Package
