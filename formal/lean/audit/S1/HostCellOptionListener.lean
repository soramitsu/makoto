import HostCellOptionBudget
import HostTaskRetryFork

/-! The listener service compares clocks before inspecting the
    continuation. Even at the first accept's tick the next statement
    at either option switch cannot start an accept or shared copy. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget}
    {u : Node obs} {k : Tasks.Kind} {code : Raw.Block} {pc n : Nat}
    {a d r loc last : Span}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {v : Mutex.Start} {minimum slice depth : Nat} {base : Mutex.Machine}

theorem away (ctrl : v.ctrl = frame code pc n) (check : scan k code pc = true) :
    place Raw.machine v.ctrl.live.stack = chooseAt k ∧ sharedCopy v = false := by
  obtain ⟨_,_,_,_,_,sites⟩ := scanned check
  simp only [place,sharedCopy,ctrl,frame,Raw.machine,Raw.advance,sites.test,Option.map_some]
  cases k <;> exact ⟨rfl,rfl⟩

theorem notAccept (ctrl : v.ctrl = frame code pc n) (check : scan k code pc = true) :
    Listener.sample p depth v = none := by
  cases read : Listener.sample p depth v with
  | none => rfl
  | some result =>
    obtain ⟨again,w,x⟩ := result
    obtain ⟨_,⟨f,_,ran⟩,_⟩ := Listener.sampled read
    have atPC := (away ctrl check).1
    unfold Listener.path at ran
    split at ran <;> cases k <;>
      simp [setupSites,List.cons_append,runPathAt,atPC,chooseAt,Option.bind_eq_some_iff,Calls.guarded] at ran

theorem bypass (ctrl : v.ctrl = frame code pc n) (check : scan k code pc = true) :
    (Listener.listener p depth minimum slice base).dispatch v = base.dispatch v := by
  rw [Listener.listener,Listener.original v (.inr (notAccept ctrl check))]
  simp [Listener.offer,(away ctrl check).2]

#print axioms away
#print axioms notAccept
#print axioms bypass
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
