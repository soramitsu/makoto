import HostWorkerReserveAccept

/-! The original and extended analyses both cover every worker log
    up to the next listener selection. No scheduling order or number
    of worker turns is supplied to the proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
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
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Log freshPool)
open Duration (ListenerRules Single)
variable {v : Table} {ys : Duration.Events}
variable {cap fee : Nat}

theorem listed (start : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (run : Log (activeAt p a minimum slice b) r ys v)
    (quiet : (ys.map Prod.fst).count 1 = 0) :
    ys.length ≤ room b r ∧ v.tasks.next = r.tasks.next ∧
    v ∈ tables p b (activeAt p a minimum slice b) (room b r) r ∧
    Constructor.Entry.Dispatch.Rules.Levels.Rounds.Roster v := by
  obtain ⟨dec,_,_,_,_,_,prior,_⟩ := Configured.replayed start
  have code : Duration.layout p = true ∧ Duration.clearEntry p = true := by
    simp only [Configured.replay,EchoLock.decodeExact,dec,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at start
    exact ⟨start.choose_spec.1.1.2,start.choose_spec.1.2⟩
  have law : ListenerRules p b (activeAt p a minimum slice b) := Configured.combinedRules code.1 code.2
  have one := Single.start q
  have bound : ys.length ≤ room b r :=
    Nat.le_trans (Nat.le_add_right _ _) (law.gap one prior run quiet)
  exact ⟨bound,law.noGrowth one prior run quiet,
    Segments.listedAll Signal.boundOrigin law one prior ⟨ys,run,quiet,bound⟩,
    (law.track one (prior.thenRun run)).rows⟩

theorem Reserved.accounted {i tag : Nat} {why : Raw.Full.Fault}
    (ok : Reserved bs a minimum slice b ds cap p q big t)
    (old : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (run : Log (activeAt p a minimum slice b) r ys v)
    (quiet : (ys.map Prod.fst).count 1 = 0)
    (live : v.tasks.read i = some (.live tag w))
    (fault : let base := activeAt p a minimum slice b
      Tasks.Fire base v i tag (base.dispatch w) (.fault why)) :
    why = .invalid ∧ 2 ≤ i ∧ tag = 14 ∧
      ∃ k, b.steps < k ∧ k ≤ big.steps ∧ Need p b w k := by
  obtain ⟨_,fee,hit,found,_,lo,_⟩ := ok.charged
  rw [old] at hit
  cases hit
  obtain ⟨_,_,seen,rows⟩ := listed old run quiet
  obtain ⟨low,high,_⟩ := rows.active live
  obtain ⟨rfl,k,le,_,above,same,_,_,_,need⟩ :=
    transparent Signal.boundOrigin found seen ⟨low,high⟩ live fault
  rw [live] at same
  cases same
  exact ⟨rfl,above,rfl,k,need.short,Nat.le_trans le lo,need⟩

theorem Reserved.coverage (ok : Reserved bs a minimum slice b ds cap p q big t)
    (run : Log (activeAt p a minimum slice big) t ys v)
    (quiet : (ys.map Prod.fst).count 1 = 0) :
    let model := activeAt p a minimum slice big
    ys.length ≤ room big t ∧ v.tasks.next = t.tasks.next ∧
      (∃ z, Tasks.Step model (.running v) z) ∧
      (∀ why, ¬ Tasks.Step model (.running v) (.fault why)) ∧ Total model v := by
  obtain ⟨bound,same,seen,rows⟩ := listed ok.renewed run quiet
  obtain ⟨valid,workers⟩ := ok.checks v seen
  obtain ⟨go,safe⟩ := (Segments.progress_iff Signal.boundOrigin rows).mp valid
  exact ⟨bound,same,go,safe,everyWorker Signal.boundOrigin workers⟩

#print axioms listed
#print axioms Reserved.accounted
#print axioms Reserved.coverage
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
