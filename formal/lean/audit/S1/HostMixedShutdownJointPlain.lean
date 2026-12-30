import HostMixedShutdownJointContinuation

/-! Ordinary joint selections are shared by the source task machine.
    A prefix with only these selections preserves the cooperative
    metadata. A successful notification instead requires an invalid
    dispatch of the ordinary worker and cannot erase a source fault. -/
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

inductive Plain (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (j : Signal.Joint) : Signal.Joint → Prop where
  | start : Plain p worker m j j
  | next {s t : Signal.Joint} {i : Nat} {grant : Bool} (prior : Plain p worker m j s)
      (turn : Signal.turn p worker m s i grant = some t) : Plain p worker m j t

theorem rawStep (origin : Signal.Origins p worker m)
    (turn : Signal.turn p worker m j i yes = some u) :
    Tasks.Step m (.running j.pool) (.running u.pool) := by
  obtain ⟨_,_,_,slot,_,fire⟩ := Signal.ordinary origin turn
  exact .schedule slot fire

theorem Plain.raw (path : Plain p worker m j u) (origin : Signal.Origins p worker m) :
    Tasks.Reachable m (.running j.pool) (.running u.pool) ∧ u.main = j.main := by
  induction path with
  | start => exact ⟨.refl,rfl⟩
  | next _ turn ih =>
    exact ⟨.step ih.1 (rawStep origin turn),(Signal.ordinary origin turn).1.trans ih.2⟩

theorem Plain.replayed (path : Plain p worker m j u) (origin : Signal.Origins p worker m)
    (level minimum slice : Nat) :
    ∃ ks added, replay p level minimum slice worker m j ks = some (u,added) := by
  induction path with
  | start => exact ⟨[],0,rfl⟩
  | @next s t i grant _ turn ih =>
    obtain ⟨ks,added,hit⟩ := ih
    let k := Signal.Choice.select i grant
    have old : Signal.step p worker (clock level minimum slice s) m s k = some t := turn
    have take : step p level minimum slice worker m s 0 k = some t := by
      rw [step,routeSame origin old]
      exact old
    have last : replay p level minimum slice worker m s [(0,k)] =
        some (t,increments m s (route s 0 k)+0) := by
      simp only [replay,take,Option.bind_eq_bind,Option.bind_some]
      rfl
    exact ⟨_,_,replayJoined hit last⟩

theorem Plain.ready (path : Plain p worker m j u) (origin : Signal.Origins p worker m)
    (all : AllReady p level minimum slice worker m j) :
    Signal.Tree.Ready p worker (clock level minimum slice u) m u := by
  obtain ⟨ks,added,hit⟩ := path.replayed origin level minimum slice
  exact all ks u added hit

theorem noticeFault (hit : Signal.notify p worker m j i = some u) :
    Tasks.Step m (.running j.pool) (.fault .invalid) := by
  obtain ⟨v,_,_,_,slot,_⟩ := (Signal.signalled hit).issued
  simp only [Signal.notify,slot,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    bne_iff_ne] at hit
  obtain ⟨_,_,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i fail
  exact .schedule slot (by rw [fail];exact .fault)

theorem Plain.excludes (path : Plain p worker m j u) (origin : Signal.Origins p worker m)
    (safe : Offset.Alone.Safe m (.running j.pool)) (i : Nat) :
    Signal.notify p worker m u i = none := by
  cases hit : Signal.notify p worker m u i with
  | none => rfl
  | some t =>
    have raw := (path.raw origin).1
    exact False.elim ((safe _ (.step raw (noticeFault hit))).1 _ rfl)

#print axioms rawStep
#print axioms Plain.raw
#print axioms Plain.replayed
#print axioms Plain.ready
#print axioms noticeFault
#print axioms Plain.excludes
end Projection
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
