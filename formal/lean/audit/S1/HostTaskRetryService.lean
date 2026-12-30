import HostTaskRetrySeries
import HostCellChoicesSetup

/-! One ordinary segment per scheduling turn, checked against
    the available clock. If a segment is outside the supported
    listener case, preserve the underlying driver's action. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


open Mutex.Accept.Choices (Solo Forced Unique)

abbrev Reader := Start → Option (Bool × Start × Int)

def Valid (p : Schema.Program) (depth : Nat) (read : Reader) : Prop :=
  ∀ {q again u x}, read q = some (again,u,x) → Entry p depth q again u x

def allowance (minimum slice : Nat) (q : Start) := max minimum (q.ctrl.ticks + slice)

def serve (read : Reader) (minimum slice : Nat) (base : Mutex.Machine) : Mutex.Machine :=
  {base with dispatch := fun q =>
    if q.ctrl.ticks < 38 then base.dispatch q else
    match read q with
    | none => base.dispatch q
    | some (_,v,_) =>
      if v.ctrl.ticks ≤ allowance minimum slice q then .next v else .fault .limit}

variable {read : Reader} {base : Mutex.Machine} {minimum slice : Nat}

theorem Entry.begins (h : Entry p n q again u x) : 38 ≤ q.ctrl.ticks := by
  have ok := h.start
  simp only [ready,first,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  omega

theorem Entry.paid (h : Entry p n q again u x) (initial : 57 ≤ minimum) (renewed : 13 ≤ slice) :
    u.ctrl.ticks ≤ allowance minimum slice q := by
  have ticks := h.tick
  unfold allowance
  simp only [price,first,beq_iff_eq] at ticks
  split at ticks <;> split at ticks <;> omega

theorem choose (valid : Valid p n read) (ok : read q = some (again,u,x))
    (minimum slice : Nat) (base : Mutex.Machine) :
    (serve read minimum slice base).dispatch q =
      if u.ctrl.ticks ≤ allowance minimum slice q then .next u else .fault .limit := by
  simp [serve,ok,Nat.not_lt.mpr (valid ok).begins]

theorem original (q : Start) (unsupported : q.ctrl.ticks < 38 ∨ read q = none) :
    (serve read minimum slice base).dispatch q = base.dispatch q := by
  rcases unsupported with early|miss
  · simp [serve,early]
  simp [serve,miss]

theorem turn (valid : Valid p n read) (ok : read q = some (again,u,x))
    (r : Mutex.Table) (alone : Solo r q) (initial : 57 ≤ minimum) (renewed : 13 ≤ slice)
    (base : Mutex.Machine) :
    Unique (serve read minimum slice base) r (.running (r.resume 1 10 u)) :=
  alone.go ((choose valid ok minimum slice base).trans (if_pos ((valid ok).paid initial renewed)))


#print axioms Entry.begins
#print axioms Entry.paid
#print axioms choose
#print axioms original
#print axioms turn
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
