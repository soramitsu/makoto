import HostMixedShutdownJointDepth
import HostMixedShutdownJointAfter
import HostMixedShutdownJointDelivery

/-! A parked listener has bounded response time measured in successful
    turns. Check readiness on finite prefixes only. No global termination
    bound, infinite-path exclusion or scheduler fairness is needed. -/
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


variable {xs : List Nat} {ks : List Turn} {n added : Nat}

theorem advanceTo (n : Nat) (j : Signal.Joint) :
    ∃ ks u added, replay p level minimum slice worker m j ks = some (u,added) ∧
      ks.length ≤ n ∧ (ks.length = n ∨ Maximal p level minimum slice worker m u) := by
  induction n generalizing j with
  | zero => exact ⟨[],j,0,rfl,Nat.le_refl _,.inl rfl⟩
  | succ n ih =>
    by_cases done : Maximal p level minimum slice worker m j
    · exact ⟨[],j,0,rfl,Nat.zero_le _,.inr done⟩
    unfold Maximal at done
    obtain ⟨now,fail⟩ := Classical.not_forall.mp done
    obtain ⟨k,go⟩ := Classical.not_forall.mp fail
    obtain ⟨v,take⟩ := Option.ne_none_iff_exists'.mp go
    obtain ⟨ks,u,a,rest,len,last⟩ := ih v
    refine ⟨(now,k)::ks,u,increments m j (route j now k) + a,?_,Nat.succ_le_succ len,
      last.imp_left (congrArg Nat.succ)⟩
    simp only [replay,take,rest,Option.bind_eq_bind,Option.bind_some]
    rfl

def remaining (worker : Raw.Budget) (j : Signal.Joint) (xs : List Nat) : Nat :=
  (j.pool.tasks.next-2)*worker.steps - (xs.length - xs.count 1)

theorem respond (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (prior : Signal.Paid p worker j.pool xs)
    (all : AllReady p level minimum slice worker m j)
    (wait : j.main.wait = .park none) (openAt : j.main.result = none)
    (hit : replay p level minimum slice worker m j ks = some (u,added))
    (endAt : remaining worker j xs < ks.length ∨ Maximal p level minimum slice worker m u) :
    Delivery p level minimum slice worker m j xs ks u added := by
  apply delivery origin law prior hit wait openAt
  exact endAt.imp_right (fun last => (finalState origin (all _ _ _ hit) last).1)

theorem progress (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (prior : Signal.Paid p worker j.pool xs)
    (all : AllReady p level minimum slice worker m j)
    (wait : j.main.wait = .park none) (openAt : j.main.result = none) :
    ∃ ks u added, replay p level minimum slice worker m j ks = some (u,added) ∧
      ks.length ≤ remaining worker j xs + 1 ∧
      Delivery p level minimum slice worker m j xs ks u added := by
  obtain ⟨ks,u,a,hit,len,last⟩ := advanceTo (p := p) (level := level) (minimum := minimum)
    (slice := slice) (worker := worker) (m := m) (remaining worker j xs + 1) j
  exact ⟨ks,u,a,hit,len,respond origin law prior all wait openAt hit
    (last.imp_left (fun h => by rw [h]; exact Nat.lt_succ_self _))⟩

theorem along {states : Nat → Signal.Joint}
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (prior : Signal.Paid p worker (states 0).pool xs)
    (wait : (states 0).main.wait = .park none) (openAt : (states 0).main.result = none)
    (path : ∀ i, ∃ now k, step p level minimum slice worker m (states i) now k =
      some (states (i+1))) :
    let n := remaining worker (states 0) xs + 1
    ∃ ks a, ks.length = n ∧ replay p level minimum slice worker m (states 0) ks =
      some (states n,a) ∧ Delivery p level minimum slice worker m (states 0) xs ks (states n) a := by
  intro n
  obtain ⟨ks,a,len,hit⟩ := initialSegment path n
  exact ⟨ks,a,len,hit,delivery origin law prior hit wait openAt
    (.inl (by rw [len]; exact Nat.lt_succ_self _))⟩

#print axioms advanceTo
#print axioms respond
#print axioms progress
#print axioms along
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
