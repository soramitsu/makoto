import HostMixedShutdownJointExact
import HostWorkerJointReturn

/-! A closed search has a reachable maximal continuation.
    Every such continuation has a checked parent return with
    value zero. No assumption about fairness is needed. -/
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

variable {n added : Nat} {xs : List Nat} {ks : List Turn}

def Maximal (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (u : Signal.Joint) :=
  ∀ now k, step p level minimum slice worker m u now k = none

theorem finalState (origin : Signal.Origins p worker m)
    (ready : Signal.Tree.Ready p worker (clock level minimum slice u) m u)
    (last : Maximal p level minimum slice worker m u) :
    Signal.Tree.Ends p (clock level minimum slice u) m u := by
  apply Signal.Tree.maximal ready
  intro k
  cases hit : Signal.step p worker (clock level minimum slice u) m u k with
  | none => rfl
  | some t =>
    have fail := last 0 k
    rw [step,routeSame origin hit,hit] at fail
    contradiction

theorem maximalReturn (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (ok : complete p level minimum slice worker m n j = true)
    (hit : replay p level minimum slice worker m j ks = some (u,added))
    (last : Maximal p level minimum slice worker m u) :
    ks.length < n ∧ Signal.Tree.Ends p (clock level minimum slice u) m u := by
  obtain ⟨bound,ready⟩ := covers origin law paid ok hit
  exact ⟨bound,finalState origin ready last⟩

theorem hasEnd (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (ok : complete p level minimum slice worker m n j = true) :
    ∃ ks u added, replay p level minimum slice worker m j ks = some (u,added) ∧
      Maximal p level minimum slice worker m u ∧
      Signal.Tree.Ends p (clock level minimum slice u) m u := by
  induction n generalizing j xs with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨ready,children⟩ := descend origin paid.rows ok
    by_cases done : Maximal p level minimum slice worker m j
    · exact ⟨[],j,0,rfl,done,finalState origin ready done⟩
    unfold Maximal at done
    obtain ⟨now,fail⟩ := Classical.not_forall.mp done
    obtain ⟨k,go⟩ := Classical.not_forall.mp fail
    obtain ⟨v,take⟩ := Option.ne_none_iff_exists'.mp go
    have paid' := ((moved take origin).paid law paid).1
    obtain ⟨ks,u,a,rest,last,ends⟩ := ih paid' (children now k v take)
    refine ⟨(now,k)::ks,u,increments m j (route j now k) + a,?_,last,ends⟩
    simp only [replay,take,rest,Option.bind_eq_bind,Option.bind_some]
    rfl

#print axioms finalState
#print axioms maximalReturn
#print axioms hasEnd
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
