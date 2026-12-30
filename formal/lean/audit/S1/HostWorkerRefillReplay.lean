import HostWorkerRefillQuote

/-! Select a proposed budget only from a real refused selection.
    Re-decode the same bytes and use the same tape, parent choices,
    depth and caller for a fresh run under one immutable allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (Contains)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener
open Listener.Configured (activeAt)
open Listener.Segments (room tables)
variable {bs : List UInt8} {a : HostBox.Request emptyObs} {ds : List (Nat × Bool)}
    {minimum slice extra : Nat} {base : Mutex.Machine} {r t : Table} {q : Start}

def estimate (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine) (r : Table) :=
  (tables p b base (room b r) r).findSome? fun t =>
    (List.range' 2 (t.tasks.next-2)).findSome? (quote p b base t)

theorem estimated (hit : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (ok : estimate p b (activeAt p a minimum slice b) r = some k) :
    let driver := activeAt p a minimum slice b
    b.steps < k ∧ Tasks.Reachable driver (Tasks.initial 10 q) (.fault .invalid) ∧
      ∃ t i, Tasks.Reachable driver (Tasks.initial 10 q) (.running t) ∧
        2 ≤ i ∧ i < t.tasks.next ∧ Shortfall p b driver t i k := by
  obtain ⟨t,seen,found⟩ := List.exists_of_findSome?_eq_some ok
  obtain ⟨i,mem,read⟩ := List.exists_of_findSome?_eq_some found
  have span := List.mem_range'_1.mp mem
  have before := (Segments.afterReplay hit seen).1
  have cost := quoted read
  exact ⟨cost.trigger.1,.step before cost.trigger.2,t,i,before,by omega,by omega,cost⟩

def serviced (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine) (r : Table) : Bool :=
  (List.range' 2 (r.tasks.next-2)).all fun i =>
    match r.tasks.read i with
    | some (.live 14 w) => (Signal.select p b base r i 14 w false).isSome
    | some (.done 14 x) => x == Raw.Full.unit
    | _ => false

def retry (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b : Raw.Budget) (ds : List (Nat × Bool)) (extra : Nat) :
    Option (Schema.Program × Start × Raw.Budget × Table) := do
  let (p,_,r) ← Configured.replay bs a minimum slice b ds
  let k ← estimate p b (activeAt p a minimum slice b) r
  let big := atStep b (k + extra)
  let (p,q,t) ← Configured.replay bs a minimum slice big ds
  let base := activeAt p a minimum slice big
  guard ((tables p big base (room big t) t).all fun u =>
    Segments.progress p big base u && serviced p big base u)
  return (p,q,big,t)

#print axioms estimated
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
