import HostTaskRetryReader
import HostTaskCycleLaunch

/-! Handle the first launch after any positive number of failed
    accepts. In particular, one retry puts the first copy at 67,
    between the fixed launch and the later-round cases. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


open Constructor.Entry.Dispatch.Rules.Levels
open Mutex.Accept.Choices (Solo Forced Unique)
variable {minimum slice k : Nat} {base : Mutex.Machine} {w z c : Start} {r : Mutex.Table}

def offer (p : Schema.Program) (depth minimum slice : Nat) (base : Mutex.Machine) :
    Mutex.Machine :=
  {base with dispatch := fun q =>
    if 57 < q.ctrl.ticks && sharedCopy q then
      match Cycle.launch p ⟨q.ctrl.ticks+5,depth⟩ q with
      | some (⟨0,0,_⟩,z,child) =>
        if z.ctrl.ticks ≤ allowance minimum slice q then .spawn 14 child (Mutex.Accept.back z)
        else .fault .limit
      | _ => base.dispatch q
    else base.dispatch q}

def listener (p : Schema.Program) (depth minimum slice : Nat) (base : Mutex.Machine) :=
  serve (sample p depth) minimum slice (offer p depth minimum slice base)

theorem unchanged (early : q.ctrl.ticks < 38) :
    (listener p n minimum slice base).dispatch q = base.dispatch q := by
  rw [listener,original q (.inl early)]
  simp [offer,show ¬57 < q.ctrl.ticks by omega]

theorem offerAt (tick : w.ctrl.ticks = 57 + 10*k) (miss : 0 < k) (copy : sharedCopy w = true)
    (ok : Cycle.launch p ⟨w.ctrl.ticks+5,n⟩ w = some (⟨0,0,k⟩,z,c))
    (minimum slice : Nat) (base : Mutex.Machine) :
    (listener p n minimum slice base).dispatch w =
      if 62 + 10*k ≤ allowance minimum slice w then .spawn 14 c (Mutex.Accept.back z)
      else .fault .limit := by
  have away : first w = false := by simp [first,tick];omega
  have late : 57 < w.ctrl.ticks := by omega
  have cost := (Cycle.launched ok).cost
  rw [listener,original w (.inr (skipped away copy))]
  simp only [offer,late,decide_true,copy,Bool.and_self,ite_true,ok]
  rw [show z.ctrl.ticks = 62 + 10*k by omega]

theorem fork (tick : w.ctrl.ticks = 57 + 10*k) (miss : 0 < k) (copy : sharedCopy w = true)
    (ok : Cycle.launch p ⟨w.ctrl.ticks+5,n⟩ w = some (⟨0,0,k⟩,z,c))
    (paid : 62 + 10*k ≤ allowance minimum slice w) (alone : Solo r w) (base : Mutex.Machine) :
    let m := listener p n minimum slice base
    (∃ trace, Fork p ⟨allowance minimum slice w,n⟩ w c (Mutex.Accept.back z) trace) ∧
    z.ctrl.ticks = 62 + 10*k ∧
    ∀ t, Tasks.Step m (.running r) t ↔
      t = .running (resultPool r z c false) ∨ t = .running (resultPool r z c true) := by
  have taken := offerAt tick miss copy ok minimum slice base
  rw [if_pos paid] at taken
  have h := Cycle.launched ok
  exact ⟨h.fork ⟨by change w.ctrl.ticks+5 ≤ allowance minimum slice w;omega,Nat.le_refl _⟩,
    by rw [h.cost,tick];omega,fun _ => Choices.forkStep (alone.row taken)⟩


#print axioms unchanged
#print axioms offerAt
#print axioms fork
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
