import HostTaskVariableLaunch

/-! Use the caller's actual depth and the worker's own budget. A
    missing trace is handled by the existing continuation. -/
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

def time (depth minimum slice : Nat) (q : Start) : Raw.Budget :=
  ⟨allowance minimum slice q,depth⟩

def service (p : Schema.Program) (depth minimum slice : Nat) (worker : Raw.Budget)
    (base : Mutex.Machine) : Mutex.Machine :=
  { base with dispatch := fun q =>
    if q.ctrl.ticks < 38 then base.dispatch q else
    let b := time depth minimum slice q
    match receive p b q with
    | some (_,v,_) => .next v
    | none =>
      match send p b worker q with
      | some (v,child) => .spawn 14 child (Mutex.Accept.back v)
      | none => base.dispatch q }

theorem early (h : q.ctrl.ticks < 38) :
    (service p depth minimum slice worker m).dispatch q = m.dispatch q :=
  if_pos h

theorem copied (live : sharedCopy q = true) : receive p b q = none := by
  cases chk : receive p b q with
  | none => rfl
  | some triple =>
    obtain ⟨flag,v,y⟩ := triple
    have good := (received chk).atSite
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at good
    unfold sharedCopy at live
    split at live <;> try contradiction
    rename_i w rest stack
    rcases good.2 with at25|top
    · simp only [Raw.Full.place,stack] at at25
      cases fetch : Raw.machine.fetch w with
      | none => simp [fetch] at live
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [fetch] at live at25
        simp only [Option.any_some,EchoShared.instruction] at live
        split at live <;> try contradiction
        all_goals simp_all [Option.bind_eq_some_iff]
    simp [loopTop,stack] at top

theorem next (late : 38 ≤ q.ctrl.ticks)
    (hit : receive p (time depth minimum slice q) q = some (again,u,x)) :
    (Constructor.machine p b o (service p depth minimum slice worker m)).dispatch q = .next u := by
  have ok := (received hit).atSite
  simp only [eligible,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  rw [transparent ok.1.2]
  simp [service,Nat.not_lt.mpr late,hit]

theorem offers (late : 38 ≤ q.ctrl.ticks)
    (hit : send p (time depth minimum slice q) worker q = some (u,c)) :
    (Constructor.machine p b o (service p depth minimum slice worker m)).dispatch q =
      .spawn 14 c (Mutex.Accept.back u) := by
  have cp := (sent hit).copy
  rw [transparent (copyClear cp)]
  simp [service,Nat.not_lt.mpr late,copied cp,hit]


#print axioms early
#print axioms copied
#print axioms next
#print axioms offers
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
