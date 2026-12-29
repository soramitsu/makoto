import HostWorkerJointSource
import HostWorkerReserveLaunch

/-! Survey the short cooperative tree before proposing more time.
    A zero price means no shortfall. A positive price encodes the
    requested worker ceiling plus one. A verified listener action
    alone needs no extra worker ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

def listen (p : Schema.Program) (high : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  zero p high m s || (sleep p high s 0).isSome || (resume p high s).isSome

def worker (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (i : Nat) (w : Start) : Option Nat :=
  let amount := w.ctrl.ticks + 8
  if b.steps < amount && (notify p (atStep b amount) m s i).isSome then some amount
  else do
    let n ← Refill.Automatic.charge p b m s.pool i
    guard (b.steps < n)
    return n

def price (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (i : Nat) : Option Nat :=
  match s.pool.tasks.read i with
  | some (.live _ w) =>
    if answered p b d m s i w then some 0
    else if i == 1 then
      if d.steps < high.steps && listen p high m s then some (b.steps+1) else none
    else (worker p b m s i w).map Nat.succ
  | _ => some 0

def survey (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine) :
    Nat → Joint → Option Nat
  | 0,_ => none
  | n+1,s => do
    let here ← largest ((List.range s.pool.tasks.next).map (price p b d high m s))
    let next := moves p b d m s
    guard (0 < here || zero p d m s || !next.isEmpty)
    let later ← largest (next.map (survey p b d high m n))
    return max here later

theorem listenerCost (hit : listen p high m s = true) :
    Pending p high s ∨ zero p high m s = true := by
  simp only [listen,Bool.or_eq_true,Option.isSome_iff_exists] at hit
  rcases hit with (done|⟨u,sleptAt⟩)|⟨t,awake⟩
  · exact .inr done
  · exact .inl (.inr (.inl ⟨u,sleptAt,slept sleptAt⟩))
  obtain ⟨q,u,x,live,got,ran,_⟩ := resumed awake
  exact .inl (.inr (.inr ⟨t,awake,q,u,x,live,got,ran⟩))

#print axioms listenerCost
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
