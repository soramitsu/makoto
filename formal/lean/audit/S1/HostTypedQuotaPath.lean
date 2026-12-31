import HostTypedQuotaBound
import HostTaskCoverageChecks

/-! Extract the return predicate, progress and the full task
    path bound for arbitrary arguments. A complete Core run may
    include many ordinary steps before it hands off to tasks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Deadline
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {a : HostBox.Request obs} {limit : Bool}
    {rest : Driver obs} {x : Node obs} {bs : List UInt8} {n i : Nat}
    {rates : Nat → Nat} {o : Heap.Oracle} {tape : Machine.Tape obs}
    {answers : Bounded.Responses obs} {accept : Raw.Full.Value → Bool} {cut : Pool obs → Bool}

open Mutex.Accept.Joined (Path)
variable [Meaning]

def returns (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (v : Raw.Full.Value) := ∀ s, Promises p f a.args s v

theorem legal (ok : Service.Correct p a f rest (.handoff x)) :
    Tasks.Duration.Safe (machine p a.budget a.oracle rest) (returns p f a) (Tasks.initial a.fid x) := by
  obtain ⟨c,t,opening,_,_,post⟩ := ok
  intro y path
  have h := post _ (opening.exactTasks.mpr path)
  cases y with
  | fault why => exact (h.2.1 why rfl).elim
  | exit v => exact h.2.2.2 v rfl
  | running r =>
    apply Classical.byContradiction
    intro no
    have stuck : ∀ z, ¬ Entry.Step p f a rest (.jobs (.running r)) z := by
      intro z go
      cases go with
      | jobs step => exact no ⟨_,step⟩
    obtain ⟨v,bad⟩ := h.2.2.1.mp stuck
    cases bad

omit [Meaning] in
theorem append {y : Phase obs} {s t : PoolState obs} {j : Nat}
    (prior : Path (Entry.Step p f a rest) y j (.jobs s))
    (run : Tasks.Duration.Path (machine p a.budget a.oracle rest) n s t) :
    Path (Entry.Step p f a rest) y (j+n) (.jobs t) := by
  induction run generalizing j with
  | refl => exact prior
  | next go _ ih =>
    have longer := ih (j := j+1) (.more prior (.jobs go))
    rwa [Nat.add_right_comm] at longer

theorem paid (ok : Rules.Complete p a f rest rates (.handoff x)) :
    Tasks.Bound.finishes (machine p a.budget a.oracle rest) (returns p f a)
      (a.fuel + price a.budget rates x) (Tasks.initial a.fid x) := by
  apply Tasks.Duration.cutoff (legal (ContractMode.preserves ok))
  obtain ⟨c,t,opening,_,cost⟩ := ok
  obtain ⟨k,prior⟩ := ContractMode.counted
    (opening.exactTasks (rest := rest) |>.mpr (Tasks.Reachable.refl))
  intro n y path
  exact Nat.le_trans (Nat.le_add_left n k) (cost _ _ (append prior path)).1

#print axioms legal
#print axioms append
#print axioms paid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Deadline
