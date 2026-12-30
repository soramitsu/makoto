import HostWorkerRefillCertificate

/-! All worker orders after the replayed launch, with no depth
    hypothesis on their logs. Each live worker has its own step and
    each completed worker has a checked unit result. -/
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
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Log freshPool)
open Duration (ListenerRules Single)
variable {v : Table} {ys : Duration.Events}

def Total (base : Mutex.Machine) (v : Table) :=
  ∀ i, 2 ≤ i → i < v.tasks.next →
    v.tasks.read i = some (.done 14 Raw.Full.unit) ∨
    ∃ w t, v.tasks.read i = some (.live 14 w) ∧
      Tasks.Fire base v i 14 (base.dispatch w) (.running t)

theorem everyWorker (origin : Signal.Origins p b base)
    (ok : serviced p b base v = true) : Total base v := by
  intro i lo hi
  have seen := List.all_eq_true.mp ok i (List.mem_range'_1.mpr (by omega))
  split at seen
  · rename_i w live
    obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp seen
    exact .inr ⟨w,t,live,Signal.selected origin hit⟩
  · rename_i x done
    rw [beq_iff_eq.mp seen] at done
    exact .inl done
  contradiction

theorem Retried.coverage (ok : Retried bs a minimum slice b ds extra p q big t)
    (run : Log (activeAt p a minimum slice big) t ys v)
    (quiet : (ys.map Prod.fst).count 1 = 0) :
    let model := activeAt p a minimum slice big
    ys.length ≤ room big t ∧ v.tasks.next = t.tasks.next ∧
      (∃ z, Tasks.Step model (.running v) z) ∧
      (∀ why, ¬ Tasks.Step model (.running v) (.fault why)) ∧ Total model v := by
  intro model
  obtain ⟨dec,_,_,_,_,_,prior,_⟩ := Configured.replayed ok.renewed
  have code : Duration.layout p = true ∧ Duration.clearEntry p = true := by
    have hit := ok.renewed
    simp only [Configured.replay,EchoLock.decodeExact,dec,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at hit
    exact ⟨hit.choose_spec.1.1.2,hit.choose_spec.1.2⟩
  have law : ListenerRules p big model := Configured.combinedRules code.1 code.2
  have one := Single.start q
  have limit := law.gap one prior run quiet
  have bound : ys.length ≤ room big t := Nat.le_trans (Nat.le_add_right _ _) limit
  have origin : Signal.Origins p big model := Signal.boundOrigin
  have seen := Segments.listedAll origin law one prior ⟨ys,run,quiet,bound⟩
  obtain ⟨valid,workers⟩ := ok.checks v seen
  have rows := (law.track one (prior.thenRun run)).rows
  obtain ⟨go,safe⟩ := (Segments.progress_iff origin rows).mp valid
  exact ⟨bound,law.noGrowth one prior run quiet,go,safe,everyWorker origin workers⟩

#print axioms everyWorker
#print axioms Retried.coverage
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
