import HostWorkerReserveExplain

/-! Inspect the entire original interval. Use the largest measured
    demand as a lower bound for the next attempt. No accepted
    proposal can hide a different fault in this interval. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open Listener
open Tasks.Selection.Terminal
variable {base : Mutex.Machine} {r t v : Table} {i tag : Nat}

open Segments (tables room)

def survey (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine) (r : Table) :
    Option Nat := do
  let k ← largest ((tables p b base (room b r) r).flatMap fun t =>
    (List.range' 1 (t.tasks.next-1)).map (charge p b base t))
  guard (b.steps < k)
  return k

theorem observed (ok : survey p b base r = some k) :
    b.steps < k ∧ ∃ t ∈ tables p b base (room b r) r, ∃ i, Cut p b base t i k := by
  simp only [survey,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨k,hit,_,high,rfl⟩ := ok
  have pos : 0 < k := by omega
  rcases (bounded hit).2 with empty | mem
  · omega
  obtain ⟨t,seen,route⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,_,charge⟩ := List.mem_map.mp route
  exact ⟨high,t,seen,i,positive charge pos⟩

theorem transparent {why : Raw.Full.Fault} (origin : Signal.Origins p b base)
    (ok : survey p b base r = some k) (seen : t ∈ tables p b base (room b r) r)
    (issued : 1 ≤ i ∧ i < t.tasks.next) (live : t.tasks.read i = some (.live tag w))
    (failure : Tasks.Fire base t i tag (base.dispatch w) (.fault why)) :
    why = .invalid ∧ ∃ n, n ≤ k ∧ Cut p b base t i n := by
  simp only [survey,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,hit,_,_,rfl⟩ := ok
  obtain ⟨n,fee,le⟩ := (bounded hit).1 (charge p b base t i)
    (List.mem_flatMap.mpr ⟨t,seen,List.mem_map.mpr ⟨i,List.mem_range'_1.mpr (by omega),rfl⟩⟩)
  have explained := explained origin live fee failure
  exact ⟨explained.1,n,le,explained.2⟩

#print axioms observed
#print axioms transparent
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
