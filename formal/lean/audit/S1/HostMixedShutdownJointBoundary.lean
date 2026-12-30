import HostMixedShutdownJointRecover

/-! At an ordinary prefix, no cooperative metadata has changed.
    The remaining source duties are exactly absence of worker
    notification and safety from an enabled parent park in the
    original task machine. The joint semantics keep both actions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Projection
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

def Boundary (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ u, Plain p worker m j u →
    (∀ i, Signal.notify p worker m u i = none) ∧
    (∀ t, Signal.sleep p (clock level minimum slice u) u 0 = some t →
      Offset.Alone.Safe m (.running u.pool))

theorem Plain.park (path : Plain p worker m j u) (origin : Signal.Origins p worker m)
    (active : Cooperative.Active j.main)
    (pending : Signal.Tree.Pending p b u) :
    ∃ t, Signal.sleep p b u 0 = some t := by
  have state := (path.raw origin).2
  rcases pending with off | ⟨t,sleep,_⟩ | ⟨_,_,_,_,_,_,got,_⟩
  · have wait := (Signal.Tree.dormant (p := p) (m := m) (b := worker) (d := b) off).2.1
    rw [state,active.1] at wait
    contradiction
  · exact ⟨t,sleep⟩
  rw [state,active.2.1] at got
  contradiction

theorem classify (origin : Signal.Origins p worker m) (active : Cooperative.Active j.main)
    (all : AllReady p level minimum slice worker m j)
    (boundary : Boundary p level minimum slice worker m j)
    (path : Tasks.Reachable m (.running j.pool) z) :
    Offset.Alone.Safe m z ∨ ∃ u, z = .running u.pool ∧ Plain p worker m j u ∧
      Ordinary p worker (clock level minimum slice u) m u := by
  have atPool {u} (prior : Plain p worker m j u) :
      Offset.Alone.Safe m (.running u.pool) ∨
      Ordinary p worker (clock level minimum slice u) m u := by
    obtain ⟨quiet,kept⟩ := boundary u prior
    by_cases wait : Signal.Tree.Pending p (clock level minimum slice u) u
    · obtain ⟨t,sleep⟩ := prior.park origin active wait
      exact .inl (kept t sleep)
    exact .inr ⟨prior.ready origin all,wait,quiet⟩
  induction path with
  | refl =>
    exact (atPool .start).imp_right (fun current => ⟨j,rfl,.start,current⟩)
  | @step before after _ move ih =>
    rcases ih with safe | ⟨u,rfl,prior,here⟩
    · exact .inl (later (.step .refl move) safe)
    cases after with
    | fault => exact False.elim (here.noFault origin move)
    | exit => exact .inl Offset.Alone.exitSafe
    | running pool =>
      obtain ⟨i,yes,hit⟩ := here.running origin move
      have next := prior.next hit
      exact (atPool next).imp_right (fun current => ⟨_,rfl,next,current⟩)

theorem exactSafety (origin : Signal.Origins p worker m) (active : Cooperative.Active j.main)
    (all : AllReady p level minimum slice worker m j) :
    Offset.Alone.Safe m (.running j.pool) ↔ Boundary p level minimum slice worker m j := by
  constructor
  · intro safe u prior
    exact ⟨prior.excludes origin safe,fun _ _ => later (prior.raw origin).1 safe⟩
  intro boundary z path
  rcases classify origin active all boundary path with safe | ⟨u,rfl,_,here⟩
  · exact safe _ .refl
  exact ⟨by simp,fun _ _ => here.moves origin⟩

#print axioms Plain.park
#print axioms classify
#print axioms exactSafety
end Projection
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
