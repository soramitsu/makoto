import HostMixedShutdownJointComplete

/-! Accepted schedules include all ordinary worker turns and
    every enabled park and wake. A successful choice of the
    fixed-clock machine is never lost by routing at PC 72. -/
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

theorem routeSame (origin : Signal.Origins p worker m)
    (hit : Signal.step p worker b m j k = some u) (now : Nat) :
    route j now k = k := by
  cases k with
  | select i yes =>
    obtain ⟨_,tag,v,live,free,_⟩ := Signal.ordinary origin hit
    by_cases parent : i = 1
    · subst i
      have away : Again.atPC v ≠ 72 := (free rfl).2
      rw [route,live]
      by_cases main : tag = 10
      · subst tag
        simp [away]
      split <;> simp_all
    unfold route
    split <;> simp_all
  | _ => rfl

def Through (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (n : Nat) : Prop :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    ks.length < n ∧ Signal.Tree.Ready p worker (clock level minimum slice u) m u

theorem exactBound (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    complete p level minimum slice worker m n j = true ↔
      Through p level minimum slice worker m j n := by
  constructor
  · exact fun ok _ _ _ hit => covers origin law paid ok hit
  induction n generalizing j xs with
  | zero =>
    intro all
    exact False.elim (Nat.not_lt_zero _ (all [] j 0 rfl).1)
  | succ n ih =>
    intro all
    have ready := (all [] j 0 rfl).2
    rw [complete,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true]
    refine ⟨⟨(Signal.Tree.live_iff paid.rows).mpr ready.1,?_⟩,?_⟩
    · rcases ready.2 with endAt | ⟨k,t,hit⟩
      · simp [endAt]
      have mem := Signal.Tree.enumerated origin paid.rows hit
      cases h : Signal.Tree.moves p worker (clock level minimum slice j) m j with
      | nil => simp [h] at mem
      | cons => simp
    intro t mem
    obtain ⟨k,hit,ev⟩ := Signal.Tree.picked origin mem
    apply ih (ev.paid law paid).1
    intro ks u added rest
    have first : step p level minimum slice worker m j 0 k = some t := by
      rw [step,routeSame origin hit]
      exact hit
    have run : replay p level minimum slice worker m j ((0,k)::ks) =
        some (u,increments m j (route j 0 k) + added) := by
      simp only [replay,first,rest,Option.bind_eq_bind,Option.bind_some]
      rfl
    obtain ⟨bound,last⟩ := all _ _ _ run
    exact ⟨Nat.lt_of_succ_lt_succ bound,last⟩

#print axioms routeSame
#print axioms exactBound
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
