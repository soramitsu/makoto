import HostMixedShutdownJointReplay
import HostWorkerJointSearch

/-! Recompute the listener budget at each joint state. Acceptance
    requires a live response and a return or successor at every
    visited node, including nodes with a ready parent and a live
    worker. Running out of search depth fails. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}

variable {n : Nat} {xs : List Nat} {ks : List Turn}

def complete (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) : Nat → Signal.Joint → Bool
  | 0,_ => false
  | n+1,j =>
    let d := clock level minimum slice j
    let next := Signal.Tree.moves p worker d m j
    Signal.Tree.allLive p worker d m j && (Signal.zero p d m j || !next.isEmpty) &&
      next.all (complete p level minimum slice worker m n)

theorem descend (origin : Signal.Origins p worker m) (rows : Rounds.Roster j.pool)
    (ok : complete p level minimum slice worker m (n+1) j = true) :
    Signal.Tree.Ready p worker (clock level minimum slice j) m j ∧
      ∀ now k u, step p level minimum slice worker m j now k = some u →
        complete p level minimum slice worker m n u = true := by
  simp only [complete,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨live,next⟩,children⟩ := ok
  refine ⟨⟨(Signal.Tree.live_iff rows).mp live,?_⟩,
    fun _ _ _ hit => children _ (Signal.Tree.enumerated origin rows hit)⟩
  rcases next with endAt|more
  · exact .inl endAt
  cases h : Signal.Tree.moves p worker (clock level minimum slice j) m j with
  | nil => simp [h] at more
  | cons u us =>
    obtain ⟨k,run,_⟩ := Signal.Tree.picked origin
      (show u ∈ Signal.Tree.moves p worker (clock level minimum slice j) m j by simp [h])
    exact .inr ⟨k,u,run⟩

theorem covers {added : Nat} (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (ok : complete p level minimum slice worker m n j = true)
    (hit : replay p level minimum slice worker m j ks = some (u,added)) :
    ks.length < n ∧ Signal.Tree.Ready p worker (clock level minimum slice u) m u := by
  induction ks generalizing j xs n added with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases hit
      exact ⟨Nat.zero_lt_succ _,(descend origin paid.rows ok).1⟩
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨v,take,_,a,rest,rfl,rfl⟩ := hit
      have paid' := ((moved take origin).paid law paid).1
      obtain ⟨len,last⟩ := ih paid' ((descend origin paid.rows ok).2 now k v take) rest
      exact ⟨Nat.succ_lt_succ len,last⟩

#print axioms descend
#print axioms covers
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
