import HostTaskVariableStable
import HostTaskPositiveTrace

/-! Handle the main task's positive connection limit before the
    first accept. Keep the ordinary waiter choice for a zero limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

variable {worker : Raw.Budget} {minimum slice depth : Nat}

def openAt (p : Schema.Program) (depth : Nat) (q : Start) : Option Start := do
  guard (decide (38 ≤ q.ctrl.ticks) && q.ctrl.live.fid == 10 &&
      (Constructor.current q).isNone)
  Positive.setup p depth q

def install (p : Schema.Program) (depth minimum slice : Nat) (worker : Raw.Budget)
    (base : Mutex.Machine) : Mutex.Machine :=
  let old := service p depth minimum slice worker base
  {old with dispatch := fun q =>
    match openAt p depth q with
    | some u =>
      if u.ctrl.ticks ≤ allowance minimum slice q then .next u else .fault .limit
    | none => old.dispatch q}

theorem setup (ok : openAt p depth q = some u) :
    38 ≤ q.ctrl.ticks ∧ Constructor.current q = none ∧ Positive.Entry p depth q u := by
  simp only [openAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,⟨⟨late,_⟩,no⟩,hit⟩ := ok
  exact ⟨late,no,Positive.checked hit⟩

theorem dispatch (ok : openAt p depth q = some u) :
    (Constructor.machine p b o (install p depth minimum slice worker m)).dispatch q =
      if q.ctrl.ticks+7 ≤ allowance minimum slice q then .next u else .fault .limit := by
  obtain ⟨_,off,h⟩ := setup ok
  rw [transparent off]
  simp [install,ok,h.time]

theorem ordinary (miss : openAt p depth q = none) :
    (install p depth minimum slice worker m).dispatch q =
      (service p depth minimum slice worker m).dispatch q := by
  simp [install,miss]

theorem initial (h : q.ctrl.ticks < 38) :
    (install p depth minimum slice worker m).dispatch q = m.dispatch q :=
  (ordinary (by simp [openAt,Nat.not_le.mpr h,guard])).trans (early h)

theorem workerAt (other : q.ctrl.live.fid ≠ 10) :
    (install p depth minimum slice worker m).dispatch q = m.dispatch q :=
  (ordinary (by simp [openAt,other,guard])).trans (unchanged other)

theorem active (ok : openAt p depth q = some u) :
    u.ctrl.ticks = q.ctrl.ticks+7 ∧ loopTop u = true ∧
    u.data.next = q.data.next ∧ u.data.host.tape = q.data.host.tape ∧
    u.data.host.world = q.data.host.world ∧ u.aux = q.aux := by
  have h := (setup ok).2.2
  obtain ⟨l,w,stack,site,pc,_⟩ := h.loop
  exact ⟨h.time,by simp [loopTop,stack,site,pc],h.kept.cursor,h.kept.tape,h.kept.world,h.kept.rights⟩


#print axioms setup
#print axioms dispatch
#print axioms ordinary
#print axioms initial
#print axioms workerAt
#print axioms active
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
