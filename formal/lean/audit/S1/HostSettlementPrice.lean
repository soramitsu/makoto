import HostPayloadSettled
import HostTaskCoverageDeclared

/-! Totality at the exact mixed execution budget. The length of the
    interpreted prelude comes from the ordinary machine. No proposed
    upper bound on the number of prelude steps enters the goal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {bs : List UInt8} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {c : Raw.Config Raw.Window} {t : Store}
    {a : HostBox.Request obs} {o : Heap.Oracle} {rs : Machine.Tape obs} {q : Node obs}
    {rest : Driver obs} {rates : Nat → Nat} {limit : Bool} {n : Nat}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value} {heap : SharedHeap.State}
    {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}

theorem finishes (start : Opening p a q f c t)
    (done : Tasks.Bound.finishes (machine p a.budget a.oracle rest)
      (fun v => test v = true) n (Tasks.initial a.fid q)) :
    ∃ k, k ≤ a.fuel ∧ Bounded.Finishes p f a rest test (k+n) (origin a f c t) := by
  obtain ⟨k,paid⟩ := Bounded.counted (a := a) (exactSearch.mpr start.arrived)
  refine ⟨k,(Bounded.found paid).2.1,?_⟩
  rw [origin,Bounded.cut paid]
  exact ⟨Nat.le_add_right _ _,by simpa using done⟩

theorem allowance (start : Opening p a q f c t) (n : Nat) :
    n ≤ price a.budget (fun _ => n) q := by
  have pos : 1 ≤ a.budget.steps - q.ctrl.ticks := Nat.sub_pos_of_lt start.arrived.1.time
  have cost := Nat.mul_le_mul_right (n+1) pos
  simp only [Nat.one_mul] at cost
  exact Nat.le_trans (Nat.le_succ n) (Nat.le_trans cost (Nat.le_succ _))

variable [Meaning]

theorem complete (start : Opening p a q f c t)
    (postcondition : Bounded.SoundResult p f a test)
    (done : Tasks.Bound.finishes (machine p a.budget a.oracle rest)
      (fun v => test v = true) n (Tasks.initial a.fid q))
    (fits : n ≤ price a.budget rates q) :
    Complete p a f rest rates (.handoff q) := by
  obtain ⟨k,paid,all⟩ := finishes start done
  refine ⟨c,t,start,start.owners,?_⟩
  intro j y path
  obtain ⟨bound,safe,m,v,le,go,ok⟩ := Bounded.paths all postcondition path
  exact ⟨by omega,safe,m,v,by omega,go,ok⟩

theorem settled (start : Opening p a q f c t)
    (postcondition : Bounded.SoundResult p f a test)
    (cover : Exact (machine p a.budget a.oracle rest) answers)
    (good : SharedHeap.Good heap)
    (ran : Sweep.check (machine p a.budget a.oracle rest) answers policy
      a.oracle test n (Tasks.initial a.fid q) heap = true)
    (fits : n ≤ price a.budget rates q) :
    Result p a f rest limit (.handoff q) ∧
      Sweep.Safe (machine p a.budget a.oracle rest) policy a.oracle test n a.fid q heap := by
  have safe := Sweep.sound cover good ran
  exact ⟨completed (complete start postcondition safe.ends fits),safe⟩

#print axioms finishes
#print axioms allowance
#print axioms complete
#print axioms settled
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
