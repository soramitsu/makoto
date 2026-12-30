import HostWorkerReserveCoverage

/-! Report the physical cause of the original refusal. Separate
    ordinary clock exhaustion from a callback reservation and the
    two checked quiet returns. No positive waiter may use the last
    case. A maximal interval in the new run has only completed jobs. -/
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

theorem Need.physical (need : Need p b w k) (up : Extension b big) (funds : k ≤ big.steps) :
    (∃ c m f n, c.ticks = b.steps ∧
      (Raw.step Raw.machine p b {} c).status = .abort .steps ∧
      spent Raw.machine big c = false ∧ p.fns[7]? = some f ∧
      Live Raw.machine eng p f big n w.ctrl w.data.host c m) ∨
    (∃ n d, Demand p b w k n d ∧ inspect p big n w = some d ∧
      Rounds.action p big w = .withLock d.request.id 2 (call p big d)) ∨
    ((store w).locals[3]? = some (number 0 .U64) ∧ k = w.ctrl.ticks + 7 ∧
      ∃ z, endAt p (atStep b k) w = some z ∧ z.ticks = k) := by
  cases need with
  | exhausted stop =>
    obtain ⟨fresh,f,n,slot,path⟩ := stop.larger (big := big) funds (Nat.le_of_eq up.depth.symm)
    exact .inl ⟨_,_,f,n,stop.exactTime,stop.actual.2.1,fresh,slot,path⟩
  | reserve cut =>
    exact .inr (.inl ⟨_,_,cut,by rw [cut.threshold up,if_pos funds],
      by rw [cut.action up,if_pos funds]⟩)
  | retirement _ _ ok =>
    obtain ⟨_,quiet,clock,_⟩ := returned ok
    exact .inr (.inr ⟨quiet,rfl,_,ok,clock⟩)

theorem Reserved.maximal (ok : Reserved bs a minimum slice b ds cap p q big t)
    (run : Log (activeAt p a minimum slice big) t ys v)
    (quiet : (ys.map Prod.fst).count 1 = 0)
    (last : ¬ ∃ u, Segments.Worker (activeAt p a minimum slice big) v u) : Finished v := by
  intro i lo hi
  rcases (ok.coverage run quiet).2.2.2.2 i lo hi with done | ⟨w,u,live,fire⟩
  · exact done
  exact False.elim (last ⟨u,i,14,w,by omega,live,fire⟩)

#print axioms Need.physical
#print axioms Reserved.maximal
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
