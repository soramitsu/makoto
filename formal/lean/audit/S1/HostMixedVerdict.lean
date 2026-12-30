import HostMixedDelivery
import HostTaskClockJobs

/-! Discharge the progress clause for the checked clock driver.
    At every paid launch, the only open runtime duty is absence of
    explicit dispatch faults on the scheduler suffix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8192


namespace Startup.Guard
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Rounds
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}
    {m base : Mutex.Machine} {r t : Mutex.Table} {b worker : Raw.Budget}
    {a : HostBox.Request emptyObs} {o : Heap.Oracle} {q : Mutex.Start} {act : Mutex.Act}

variable {s : Clock.Setup}

def Verdict (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Clock.Setup)
    (n : Nat) (worker : Raw.Budget) : Prop :=
  n ≤ 28 ∨ 57 ≤ n ∧
    ∀ why, ¬ Reported (Clock.checkedMachine p (recap a n) worker) (launch s) why

theorem pending (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true)
    (n : Nat) (worker : Raw.Budget) :
    Clock.remaining p a s n worker ↔ Verdict p a s n worker := by
  unfold Clock.remaining Verdict
  split
  · rename_i short
    exact ⟨fun _ => Or.inl short,fun _ => trivial⟩
  · rename_i awake
    split
    · rename_i small
      exact ⟨False.elim,fun alt => by rcases alt with early | ⟨long,_⟩ <;> omega⟩
    · rename_i paid
      exact ⟨fun safe => Or.inr ⟨Nat.le_of_not_lt paid,(reported h ready n worker).mp safe⟩,
        fun alt => (reported h ready n worker).mpr (alt.resolve_left awake).2⟩

theorem service [Meaning] (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (n : Nat) (worker : Raw.Budget) :
    Coverage.Result p (recap a n) f (Clock.checkedTail p (recap a n) worker) true
      (Dispatch.read bs (recap a n)) ↔ Verdict p a s n worker :=
  (h.result slot out n worker).trans (pending h ready n worker)

theorem runtime (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true)
    (n : Nat) (worker : Raw.Budget) :
    Runtime p (recap a n) (Clock.checkedTail p (recap a n) worker)
      (Dispatch.read bs (recap a n)) ↔ Verdict p a s n worker := by
  rw [← pending h ready]
  unfold Clock.remaining
  split
  · rename_i short
    obtain ⟨j,ticks,stop⟩ := h.early short
    rw [stop]
    exact ⟨fun _ => trivial,fun _ => rfl⟩
  · rename_i large
    have room := Nat.lt_of_not_le large
    rw [h.opened room]
    have fid : (recap a n).fid = 10 := h.entry
    have forced := h.forced room worker
    unfold Runtime
    rw [fid]
    have forward := shift (good := JobSafe (Clock.checkedMachine p (recap a n) worker))
      forced (fun r z step => ⟨by simp,fun _ same => by cases same;exact ⟨z,step⟩⟩)
    refine forward.trans ?_
    rw [Clock.through]
    split
    · exact ⟨fun safe => (safe _ .refl).1 _ rfl,False.elim⟩
    · exact Iff.rfl

#print axioms pending
#print axioms service
#print axioms runtime
end Startup.Guard
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
