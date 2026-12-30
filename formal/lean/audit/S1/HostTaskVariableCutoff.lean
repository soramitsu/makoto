import HostTaskVariableWitness
import HostTaskVariableService

/-! At equal stack depth the last clock reading is the
    exact cutoff. A short clock cannot select an earlier
    success. A fresh 48-tick budget therefore detects every
    read that could succeed with any larger budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

theorem cutoff (hit : receive p b q = some (flag,v,x)) (depth : u.depth = b.depth) :
    receive p u q = if v.ctrl.ticks ≤ u.steps then some (flag,v,x) else none := by
  have ok := witness.mp hit
  split
  next paid => exact witness.mpr (ok.paid depth paid)
  next short =>
    cases different : receive p u q with
    | none => rfl
    | some triple =>
      obtain ⟨another,w,y⟩ := triple
      have other := witness.mp different
      have earlier := other.time.2
      have later := ok.time.2
      have back := witness.mpr (other.paid depth.symm (by omega : w.ctrl.ticks ≤ b.steps))
      rw [hit] at back
      cases back
      contradiction

def full (depth : Nat) (q : Start) : Raw.Budget := ⟨q.ctrl.ticks+48,depth⟩

theorem canonical (p : Schema.Program) (q : Start) (b : Raw.Budget) :
    receive p b q = match receive p (full b.depth q) q with
      | none => none
      | some (flag,v,x) => if v.ctrl.ticks ≤ b.steps then some (flag,v,x) else none := by
  cases scan : receive p (full b.depth q) q with
  | some triple =>
    obtain ⟨flag,v,x⟩ := triple
    exact cutoff scan rfl
  | none =>
    cases actual : receive p b q with
    | none => rfl
    | some triple =>
      obtain ⟨flag,v,x⟩ := triple
      have ok := witness.mp actual
      have hit : receive p (full b.depth q) q = some (flag,v,x) :=
        witness.mpr (ok.paid rfl ok.bound)
      rw [scan] at hit
      contradiction

theorem renewed (p : Schema.Program) (q : Start) (depth minimum slice : Nat)
    (wide : 48 ≤ slice) :
    receive p (time depth minimum slice q) q = receive p (full depth q) q := by
  rw [canonical p q (time depth minimum slice q)]
  have eq : (time depth minimum slice q).depth = depth := rfl
  rw [eq]
  cases result : receive p (full depth q) q with
  | none => rfl
  | some triple =>
    obtain ⟨flag,v,x⟩ := triple
    have paid : v.ctrl.ticks ≤ (time depth minimum slice q).steps :=
      Nat.le_trans (witness.mp result).bound (Nat.le_trans (Nat.add_le_add_left wide _)
        (Nat.le_max_right _ _))
    exact if_pos paid

theorem missed (p : Schema.Program) (q : Start) (depth minimum slice : Nat)
    (wide : 48 ≤ slice) :
    receive p (time depth minimum slice q) q = none ↔
      ∀ steps, receive p ⟨steps,depth⟩ q = none := by
  constructor
  · rw [renewed p q depth minimum slice wide]
    intro miss steps
    rw [canonical p q ⟨steps,depth⟩]
    simp only [miss]
  intro all
  exact all _

#print axioms cutoff
#print axioms canonical
#print axioms renewed
#print axioms missed
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
