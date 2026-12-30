import HostTaskVariableReturn
import HostTaskPositiveExit
import HostTaskPositiveSleep
import HostTaskPositiveSignal

/-! When a positive connection limit is met, check the break and
    listener close, then the atomic load, comparison and final return.
    No progress is inferred from a pending park. -/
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

variable {act : Mutex.Act}

def shutdown (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Mutex.Act :=
  match Again.atPC q with
  | 32 => (Positive.close p b q).map .next
  | 68 => Positive.load p b q
  | 69 => (Positive.compareAt p b q).map fun r => .next r.2
  | 71 => Positive.finish p b q
  | _ => none

inductive Shutdown (p : Schema.Program) (b : Raw.Budget) (q : Start) : Mutex.Act → Prop where
  | close {v a} (h : Positive.Closed p b q v a) : Shutdown p b q (.next v)
  | poll {a} (h : Positive.Request p b q a) : Shutdown p b q a
  | test {done v} (h : Positive.Comparison p b q done v) : Shutdown p b q (.next v)
  | ret {t s} (h : Positive.Ended p b q t s) : Shutdown p b q (.ret (number 0 .U8))

theorem stopping (hit : shutdown p b q = some act) : Shutdown p b q act := by
  unfold shutdown at hit
  split at hit <;> try contradiction
  · obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨a,h⟩ := Positive.closed read
    exact .close h
  · exact .poll (Positive.loaded hit)
  · obtain ⟨⟨done,v⟩,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .test (Positive.compared read)
  · obtain ⟨⟨t,s,h⟩,rfl⟩ := Positive.finished hit
    exact .ret h

theorem pending (site : Again.atPC q = 72) :
    shutdown p b q = none ∧ restore p b q = none := by
  simp [shutdown,restore,site]

theorem quiet (hit : shutdown p b q = some act ∨ restore p b q = some act) :
    Rounds.NoForkOrJoin act := by
  rcases hit with h|h
  · cases stopping h with
    | poll read => rw [read.result];trivial
    | _ => trivial
  cases restored h <;> trivial


#print axioms stopping
#print axioms pending
#print axioms quiet
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
