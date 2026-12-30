import HostWorkerRefillCoverage

/-! Every maximal worker-only interval completes the issued workers.
    Every prefix can also be extended to such a completion. The main
    task may still act earlier, so this does not presume fairness. -/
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

def Finished (v : Table) :=
  ∀ i, 2 ≤ i → i < v.tasks.next → v.tasks.read i = some (.done 14 Raw.Full.unit)

theorem Retried.maximal (ok : Retried bs a minimum slice b ds extra p q big t)
    (run : Log (activeAt p a minimum slice big) t ys v)
    (quiet : (ys.map Prod.fst).count 1 = 0)
    (last : ¬ ∃ u, Segments.Worker (activeAt p a minimum slice big) v u) : Finished v := by
  intro i lo hi
  rcases (ok.coverage run quiet).2.2.2.2 i lo hi with done | ⟨w,u,live,fire⟩
  · exact done
  exact False.elim (last ⟨u,i,14,w,by omega,live,fire⟩)

theorem Retried.complete (ok : Retried bs a minimum slice b ds extra p q big t)
    (run : Log (activeAt p a minimum slice big) t ys v)
    (quiet : (ys.map Prod.fst).count 1 = 0) :
    ∃ zs u, Log (activeAt p a minimum slice big) v zs u ∧
      (zs.map Prod.fst).count 1 = 0 ∧ ys.length + zs.length ≤ room big t ∧
      u.tasks.next = t.tasks.next ∧ Finished u := by
  let model := activeAt p a minimum slice big
  generalize spare : room big t - ys.length = budget
  induction budget using Nat.strongRecOn generalizing v ys with
  | ind budget ih =>
    by_cases yes : ∃ u, Segments.Worker model v u
    · obtain ⟨u,i,tag,w,other,live,fire⟩ := yes
      have step : Log model v [(i,model.dispatch w)] u := .record .start live fire
      have path := run.thenRun step
      have still : ((ys ++ [(i,model.dispatch w)]).map Prod.fst).count 1 = 0 := by
        simp [quiet,other]
      have bound := (ok.coverage path still).1
      simp only [List.length_append,List.length_singleton] at bound
      obtain ⟨zs,z,tail,absent,limit,same,done⟩ :=
        ih (room big t - (ys.length+1)) (by omega) path still (by simp)
      refine ⟨_,z,step.thenRun tail,?_,?_,same,done⟩
      · simp [absent,other]
      simp only [List.length_append,List.length_singleton] at limit ⊢
      omega
    obtain ⟨bound,same,_⟩ := ok.coverage run quiet
    exact ⟨[],v,.start,rfl,bound,same,ok.maximal run quiet yes⟩

#print axioms Retried.maximal
#print axioms Retried.complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
